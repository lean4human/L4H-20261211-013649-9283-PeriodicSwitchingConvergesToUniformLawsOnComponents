import Mathlib

open Equiv

/-- Elementary map number `r` of the `s`-twisted SSEP on the sites `0, …, L-1`
(note, §1; sites are 0-indexed here, the source uses `1, …, L`).
For `r.val + 1 < L` it exchanges the adjacent sites `r, r+1`; for `r.val = L-1`
it is the boundary involution (eq:boundary)
`(x_1, …, x_L) ↦ (s⁻¹ x_L, x_2, …, x_{L-1}, s x_1)`. -/
def ssepElemMap {N L : ℕ} (s : Perm (Fin N)) (r : Fin L) (x : Fin L → Fin N) :
    Fin L → Fin N :=
  if r.val + 1 < L then
    x ∘ Equiv.swap r ⟨(r.val + 1) % L, Nat.mod_lt _ r.pos⟩
  else
    Function.update
      (Function.update x ⟨0, r.pos⟩ (s⁻¹ (x ⟨L - 1, Nat.sub_lt r.pos one_pos⟩)))
      ⟨L - 1, Nat.sub_lt r.pos one_pos⟩ (s (x ⟨0, r.pos⟩))

/-- `y` is obtained from `x` by one elementary move of the `s`-model. -/
def ssepMove {N L : ℕ} (s : Perm (Fin N)) (x y : Fin L → Fin N) : Prop :=
  ∃ r : Fin L, y = ssepElemMap s r x

/-- Same `s`-sector. -/
def SectorRel {N L : ℕ} (s : Perm (Fin N)) (x y : Fin L → Fin N) : Prop :=
  Relation.ReflTransGen (ssepMove s) x y

/-- Same component of the union graph of the moves of all twists in the list. -/
def UnionRel {N L p : ℕ} (ℓ : Fin (p + 1) → Perm (Fin N)) (x y : Fin L → Fin N) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ i, ssepMove (ℓ i) u v) x y

open Classical in
/-- Equilibration stage for twist `s`: the mass of each `s`-sector is spread uniformly
over it (stationary laws are uniform on sectors, [DPR, Prop. 4.4]; (eq:branch)). -/
noncomputable def equilMatrix {N L : ℕ} (s : Perm (Fin N)) :
    Matrix (Fin L → Fin N) (Fin L → Fin N) ℝ :=
  Matrix.of fun x y =>
    if SectorRel s x y then 1 / ({z | SectorRel s x z}.ncard : ℝ) else 0

/-- Markov generator `M_s = ∑_r U_r - L I` (proof of cor:finite), row convention. -/
noncomputable def ssepGenerator {N L : ℕ} (s : Perm (Fin N)) :
    Matrix (Fin L → Fin N) (Fin L → Fin N) ℝ :=
  (∑ r : Fin L, Matrix.of (fun x y => if y = ssepElemMap s r x then (1 : ℝ) else 0)) -
    (L : ℝ) • (1 : Matrix (Fin L → Fin N) (Fin L → Fin N) ℝ)

/-- Position in the period of stage `k`. -/
def periodIndex (p k : ℕ) : Fin (p + 1) := ⟨k % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩

/-- Distribution after `k` stages, repeating the list `ℓ` with equilibration at each stage. -/
noncomputable def equilDist {N L p : ℕ} (ℓ : Fin (p + 1) → Perm (Fin N))
    (μ0 : (Fin L → Fin N) → ℝ) : ℕ → (Fin L → Fin N) → ℝ
  | 0 => μ0
  | k + 1 => Matrix.vecMul (equilDist ℓ μ0 k) (equilMatrix (ℓ (periodIndex p k)))

/-- Distribution after `k` stages, repeating the list `ℓ` with the fixed dwell time
`τ i > 0` at position `i` of the period. -/
noncomputable def dwellDist {N L p : ℕ} (ℓ : Fin (p + 1) → Perm (Fin N))
    (τ : Fin (p + 1) → ℝ) (μ0 : (Fin L → Fin N) → ℝ) : ℕ → (Fin L → Fin N) → ℝ
  | 0 => μ0
  | k + 1 => Matrix.vecMul (dwellDist ℓ τ μ0 k)
      (NormedSpace.exp ((τ (periodIndex p k)) • ssepGenerator (ℓ (periodIndex p k))))

open Classical in
/-- Mixture of uniform laws on the union-graph components weighted by the initial
masses: `y ↦ μ0(C(y)) / |C(y)|`. -/
noncomputable def limitLaw {N L p : ℕ} (ℓ : Fin (p + 1) → Perm (Fin N))
    (μ0 : (Fin L → Fin N) → ℝ) (y : Fin L → Fin N) : ℝ :=
  (∑ z ∈ Finset.univ.filter (fun z => UnionRel ℓ y z), μ0 z) /
    ({z | UnionRel ℓ y z}.ncard : ℝ)

/-- Corollary (cor:limit). The nonempty finite list is `ℓ 0, …, ℓ p`. -/
def wishpool_target_prop : Prop :=
  ∀ (N L : ℕ), 1 ≤ N → 2 ≤ L → ∀ (p : ℕ) (ℓ : Fin (p + 1) → Perm (Fin N)),
  ∀ μ0 : (Fin L → Fin N) → ℝ, (∀ y, 0 ≤ μ0 y) → ∑ y, μ0 y = 1 →
    (∀ y, Filter.Tendsto (fun k => equilDist ℓ μ0 k y) Filter.atTop
      (nhds (limitLaw ℓ μ0 y))) ∧
    (∀ τ : Fin (p + 1) → ℝ, (∀ i, 0 < τ i) →
      ∀ y, Filter.Tendsto (fun k => dwellDist ℓ τ μ0 k y) Filter.atTop
        (nhds (limitLaw ℓ μ0 y)))
