import Target

open Filter Topology Equiv Relation
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X]
variable {R : X → X → Prop} {a b : ℝ} {A B : Matrix X X ℝ}

-- Keep the common row and column sum explicit for the exponential series.
structure SwKernel (R : X → X → Prop) (a : ℝ) (A : Matrix X X ℝ) : Prop where
  nn : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y = a
  col : ∀ y, ∑ x, A x y = a
  supp : ∀ x y, A x y ≠ 0 → R x y

lemma sw_one (hR : Equivalence R) : SwKernel R 1 (1 : Matrix X X ℝ) where
  nn x y := by simp [Matrix.one_apply]; split <;> simp
  row x := by simp [Matrix.one_apply]
  col y := by simp [Matrix.one_apply]
  supp x y h := by
    by_cases e : x = y
    · subst y
      exact hR.refl _
    · simp [e] at h

omit [DecidableEq X] in
lemma SwKernel.mul (hA : SwKernel R a A) (hB : SwKernel R b B) (hR : Equivalence R) :
    SwKernel R (a * b) (A * B) where
  nn x y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hA.nn x z) (hB.nn z y)
  row x := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hB.row, ← Finset.sum_mul, hA.row]
  col y := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hA.col, ← Finset.mul_sum, hB.col]
  supp x y h := by
    by_contra hn
    apply h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hx : A x z = 0
    · rw [hx, zero_mul]
    have hy : B z y = 0 := by
      by_contra hy
      exact hn (hR.trans (hA.supp x z hx) (hB.supp z y hy))
    rw [hy, mul_zero]

lemma SwKernel.pow (hA : SwKernel R a A) (hR : Equivalence R) (n : ℕ) :
    SwKernel R (a ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using (sw_one hR)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hA hR

omit [DecidableEq X] in
lemma SwKernel.scale (hA : SwKernel R a A) (hb : 0 ≤ b) :
    SwKernel R (b * a) (b • A) where
  nn x y := mul_nonneg hb (hA.nn x y)
  row x := by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.row]
  col y := by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.col]
  supp x y h := hA.supp x y fun e => h (by simp [e])

omit [DecidableEq X] in
lemma sw_mul_pos (hA : SwKernel R a A) (hB : SwKernel R b B) {x y z : X}
    (hx : 0 < A x z) (hy : 0 < B z y) : 0 < (A * B) x y := by
  rw [Matrix.mul_apply]
  exact (mul_pos hx hy).trans_le (Finset.single_le_sum
    (f := fun w => A x w * B w y) (fun w _ => mul_nonneg (hA.nn x w) (hB.nn w y))
    (Finset.mem_univ z))

variable {N L p : ℕ}

lemma sw_invol (hL : 2 ≤ L) (s : Perm (Fin N)) (r : Fin L) :
    Function.Involutive (ssepElemMap s r) := by
  intro x
  by_cases hr : r.val + 1 < L
  · funext j
    simp [ssepElemMap, hr]
  let i : Fin L := ⟨0, r.pos⟩
  let k : Fin L := ⟨L - 1, Nat.sub_lt r.pos one_pos⟩
  have hik : i ≠ k := by
    intro he
    have he' : 0 = L - 1 := congrArg Fin.val he
    omega
  have hmap (v : Fin L → Fin N) : ssepElemMap s r v =
      Function.update (Function.update v i (s⁻¹ (v k))) k (s (v i)) :=
    ite_eq_right hr
  funext j
  rw [hmap, hmap]
  by_cases hj : j = i
  · subst j
    simp [hik]
  by_cases hk : j = k
  · subst j
    simp [hik]
  simp [hj, hk]

lemma sw_move_rev (hL : 2 ≤ L) (s : Perm (Fin N)) {u v : Fin L → Fin N}
    (h : ssepMove s u v) : ssepMove s v u := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r, (sw_invol hL s r u).symm⟩

lemma sw_rtg_equiv {Y : Type} {E : Y → Y → Prop}
    (hs : ∀ {u v}, E u v → E v u) : Equivalence (ReflTransGen E) := by
  refine ⟨fun _ => .refl, ?_, fun h k => h.trans k⟩
  intro u v h
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (hs e) ih

lemma sw_sector_equiv (hL : 2 ≤ L) (s : Perm (Fin N)) : Equivalence (SectorRel s (L := L)) :=
  sw_rtg_equiv (sw_move_rev hL s)

lemma sw_union_equiv (hL : 2 ≤ L) (ℓ : Fin (p + 1) → Perm (Fin N)) :
    Equivalence (UnionRel ℓ (L := L)) := by
  apply sw_rtg_equiv
  rintro x y ⟨i, hi⟩
  exact ⟨i, sw_move_rev hL _ hi⟩

open Classical in
noncomputable def swClass (R : X → X → Prop) (x : X) : Finset X :=
  Finset.univ.filter (R x)

omit [DecidableEq X] in
lemma sw_mem {x y : X} : y ∈ swClass R x ↔ R x y := by
  classical
  simp [swClass]

omit [DecidableEq X] in
lemma sw_card (R : X → X → Prop) (x : X) :
    {y | R x y}.ncard = (swClass R x).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  exact sw_mem.symm

omit [DecidableEq X] in
lemma sw_card_pos (hR : Equivalence R) (x : X) : 0 < ((swClass R x).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨x, sw_mem.mpr (hR.refl x)⟩

lemma sw_eq_row (hL : 2 ≤ L) (s : Perm (Fin N)) (x : Fin L → Fin N) :
    ∑ y, equilMatrix s x y = 1 := by
  classical
  have hp := sw_card_pos (sw_sector_equiv hL s) x
  simp only [equilMatrix, Matrix.of_apply, sw_card, ← Finset.sum_filter]
  change (∑ _y ∈ swClass (SectorRel s) x, 1 / ((swClass (SectorRel s) x).card : ℝ)) = 1
  rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hp.ne']

lemma sw_eq_symm (hL : 2 ≤ L) (s : Perm (Fin N)) (x y : Fin L → Fin N) :
    equilMatrix s x y = equilMatrix s y x := by
  classical
  have he := sw_sector_equiv hL s
  simp only [equilMatrix, Matrix.of_apply]
  by_cases h : SectorRel s x y
  · have e : {z | SectorRel s x z} = {z | SectorRel s y z} := by
      ext z
      exact ⟨fun h' => he.trans (he.symm h) h', fun h' => he.trans h h'⟩
    rw [ite_eq_left h, ite_eq_left (he.symm h), e]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (he.symm hh))]

lemma sw_eq_kernel (hL : 2 ≤ L) (s : Perm (Fin N)) :
    SwKernel (SectorRel s (L := L)) 1 (equilMatrix s) where
  nn x y := by
    simp only [equilMatrix, Matrix.of_apply]
    split <;> positivity
  row := sw_eq_row hL s
  col y := by
    simp_rw [fun x => sw_eq_symm hL s x y]
    exact sw_eq_row hL s y
  supp x y h := by
    by_contra hh
    simp [equilMatrix, hh] at h

lemma sw_eq_pos (hL : 2 ≤ L) (s : Perm (Fin N)) {x y : Fin L → Fin N}
    (h : SectorRel s x y) : 0 < equilMatrix s x y := by
  simp only [equilMatrix, Matrix.of_apply, ite_eq_left h, sw_card]
  exact one_div_pos.mpr (sw_card_pos (sw_sector_equiv hL s) x)

open NormedSpace

-- Evaluate the norm-convergent matrix series one entry at a time.
open scoped Matrix.Norms.Operator in
lemma sw_exp_entry (A : Matrix X X ℝ) (x y : X) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) x y) (exp A x y) := by
  let ev : Matrix X X ℝ →+ ℝ :=
    { toFun := fun M => M x y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous ev := continuous_id.matrix_elem x y
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) A).map ev hc

lemma sw_exp_real (a : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * a ^ n) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact exp_series_hasSum_exp' (𝕂 := ℝ) a

lemma sw_exp_scalar (b : ℝ) : exp (b • (1 : Matrix X X ℝ)) = Real.exp b • (1 : Matrix X X ℝ) := by
  ext x y
  have h := sw_exp_entry (b • (1 : Matrix X X ℝ)) x y
  simp only [smul_pow, one_pow, Matrix.smul_apply, smul_eq_mul, ← mul_assoc] at h
  exact h.unique ((sw_exp_real b).mul_right ((1 : Matrix X X ℝ) x y))

lemma sw_exp_kernel (hR : Equivalence R) (hA : SwKernel R a A) :
    SwKernel R (Real.exp a) (exp A) where
  nn x y := (sw_exp_entry A x y).nonneg fun n =>
    mul_nonneg (by positivity) ((hA.pow hR n).nn x y)
  row x := by
    have h := hasSum_sum (s := Finset.univ) (fun y _ => sw_exp_entry A x y)
    simp only [← Finset.mul_sum, fun n => (hA.pow hR n).row] at h
    exact h.unique (sw_exp_real a)
  col y := by
    have h := hasSum_sum (s := Finset.univ) (fun x _ => sw_exp_entry A x y)
    simp only [← Finset.mul_sum, fun n => (hA.pow hR n).col] at h
    exact h.unique (sw_exp_real a)
  supp x y h := by
    by_contra hn
    have hz (n : ℕ) : (A ^ n) x y = 0 := by
      by_contra he
      exact hn ((hA.pow hR n).supp x y he)
    have hs := sw_exp_entry A x y
    simp only [hz, mul_zero] at hs
    exact h (hs.unique hasSum_zero)

lemma sw_exp_pos (hR : Equivalence R) (hA : SwKernel R a A) (x y : X) (n : ℕ)
    (hn : 0 < (A ^ n) x y) : 0 < exp A x y := by
  have h := sw_exp_entry A x y
  rw [← h.tsum_eq]
  exact lt_of_lt_of_le (mul_pos (by positivity : 0 < (n.factorial : ℝ)⁻¹) hn)
    (h.summable.le_tsum n fun m _ => mul_nonneg (by positivity) ((hA.pow hR m).nn x y))

lemma sw_exp_shift (t c : ℝ) (A : Matrix X X ℝ) :
    exp (t • (A - c • (1 : Matrix X X ℝ))) = Real.exp (-(t * c)) • exp (t • A) := by
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    sw_exp_scalar, mul_smul_comm, mul_one]

noncomputable def swAdj (s : Perm (Fin N)) :
    Matrix (Fin L → Fin N) (Fin L → Fin N) ℝ :=
  ∑ r : Fin L, Matrix.of fun x y => if y = ssepElemMap s r x then (1 : ℝ) else 0

lemma sw_adj_apply (s : Perm (Fin N)) (x y : Fin L → Fin N) :
    swAdj s x y = ∑ r, if y = ssepElemMap s r x then (1 : ℝ) else 0 := by
  simp only [swAdj, Matrix.sum_apply, Matrix.of_apply]

lemma sw_adj_symm (hL : 2 ≤ L) (s : Perm (Fin N)) (x y : Fin L → Fin N) :
    swAdj s x y = swAdj s y x := by
  rw [sw_adj_apply, sw_adj_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : y = ssepElemMap s r x ↔ x = ssepElemMap s r y := by
    constructor
    · rintro rfl
      exact (sw_invol hL s r x).symm
    · rintro rfl
      exact (sw_invol hL s r y).symm
  simp only [e]

lemma sw_adj_row (s : Perm (Fin N)) (x : Fin L → Fin N) :
    ∑ y, swAdj s x y = L := by
  simp only [sw_adj_apply]
  rw [Finset.sum_comm]
  simp

lemma sw_adj_kernel (hL : 2 ≤ L) (s : Perm (Fin N)) :
    SwKernel (SectorRel s (L := L)) (L : ℝ) (swAdj s) where
  nn x y := by
    rw [sw_adj_apply]
    refine Finset.sum_nonneg fun r _ => ?_
    split <;> norm_num
  row := sw_adj_row s
  col y := by
    simp_rw [fun x => sw_adj_symm hL s x y]
    exact sw_adj_row s y
  supp x y h := by
    apply ReflTransGen.single
    by_contra hn
    apply h
    rw [sw_adj_apply]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right (fun e => hn ⟨r, e⟩)

lemma sw_adj_pos (s : Perm (Fin N)) {x y : Fin L → Fin N} (h : ssepMove s x y) :
    0 < swAdj s x y := by
  obtain ⟨r, rfl⟩ := h
  rw [sw_adj_apply]
  refine Finset.sum_pos' (fun i _ => by split <;> norm_num) ?_
  exact ⟨r, Finset.mem_univ _, by simp⟩

lemma sw_dwell_kernel (hL : 2 ≤ L) (s : Perm (Fin N)) {t : ℝ} (ht : 0 < t) :
    SwKernel (SectorRel s (L := L)) 1 (exp (t • ssepGenerator s)) := by
  change SwKernel _ _ (exp (t • (swAdj s - (L : ℝ) • 1)))
  rw [sw_exp_shift]
  have h := (sw_exp_kernel (sw_sector_equiv hL s)
    ((sw_adj_kernel hL s).scale ht.le)).scale (Real.exp_pos (-(t * L))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

lemma sw_dwell_pos (hL : 2 ≤ L) (s : Perm (Fin N)) {t : ℝ} (ht : 0 < t)
    {x y : Fin L → Fin N} (h : SectorRel s x y) :
    0 < exp (t • ssepGenerator s) x y := by
  change 0 < exp (t • (swAdj s - (L : ℝ) • 1)) x y
  rw [sw_exp_shift, Matrix.smul_apply, smul_eq_mul]
  apply mul_pos (Real.exp_pos _)
  have hk := (sw_adj_kernel hL s).scale ht.le
  have he := sw_sector_equiv hL s
  suffices ∃ n : ℕ, 0 < ((t • swAdj s) ^ n) x y by
    obtain ⟨n, hn⟩ := this
    exact sw_exp_pos he hk x y n hn
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ e ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [pow_succ]
    exact sw_mul_pos (hk.pow he n) hk hn (mul_pos ht (sw_adj_pos s e))

variable {K : Fin (p + 1) → Matrix X X ℝ}

noncomputable def swPrefix (K : Fin (p + 1) → Matrix X X ℝ) : ℕ → Matrix X X ℝ
  | 0 => 1
  | j + 1 => swPrefix K j * K (periodIndex p j)

omit [DecidableEq X] in
lemma SwKernel.compose (hA : SwKernel R 1 A) (hB : SwKernel R 1 B) (hR : Equivalence R) :
    SwKernel R 1 (A * B) := by
  simpa only [one_mul] using hA.mul hB hR

lemma SwKernel.iterate (hA : SwKernel R 1 A) (hR : Equivalence R) (n : ℕ) :
    SwKernel R 1 (A ^ n) := by
  simpa only [one_pow] using hA.pow hR n

lemma sw_prefix_kernel (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i)) (j : ℕ) :
    SwKernel R 1 (swPrefix K j) := by
  induction j with
  | zero => exact sw_one hR
  | succ j ih => exact ih.compose (hk _) hR

lemma sw_wait (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i))
    (hd : ∀ i x, 0 < K i x x) {x y : X} {j m : ℕ} (h : 0 < swPrefix K j x y)
    (hj : j ≤ m) : 0 < swPrefix K m x y := by
  induction hj with
  | refl => exact h
  | @step n _ ih =>
    rw [swPrefix]
    exact sw_mul_pos (sw_prefix_kernel hR hk n) (hk _) ih (hd _ _)

lemma sw_period_pos (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i))
    (hd : ∀ i x, 0 < K i x x) {x y : X} {i : Fin (p + 1)} (h : 0 < K i x y) :
    0 < swPrefix K (p + 1) x y := by
  have hx : 0 < swPrefix K i.val x x :=
    sw_wait hR hk hd (j := 0) (by simp [swPrefix]) (Nat.zero_le _)
  apply sw_wait hR hk hd _ i.isLt
  have ei : periodIndex p i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [swPrefix, ei]
  exact sw_mul_pos (sw_prefix_kernel hR hk _) (hk _) hx h

-- Once an entry is positive, waiting at its destination keeps it positive.
lemma sw_power_pos (hR : Equivalence R) (hA : SwKernel R 1 A)
    (hd : ∀ x, 0 < A x x) {E : X → X → Prop}
    (he : ∀ x y, E x y → 0 < A x y) {x y : X} (h : ReflTransGen E x y) :
    ∀ᶠ n : ℕ in atTop, 0 < (A ^ n) x y := by
  induction h with
  | refl =>
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact sw_mul_pos (hA.iterate hR n) hA ih (hd _)
  | tail _ e ih =>
    obtain ⟨n, hn⟩ := eventually_atTop.1 ih
    apply eventually_atTop.2
    refine ⟨n + 1, ?_⟩
    rintro (_ | m) hm
    · omega
    rw [pow_succ]
    exact sw_mul_pos (hA.iterate hR m) hA (hn m (by omega)) (he _ _ e)

lemma sw_block_pos (hR : Equivalence R) (hA : SwKernel R 1 A)
    (hd : ∀ x, 0 < A x x) {E : X → X → Prop}
    (he : ∀ x y, E x y → 0 < A x y) (hr : ∀ x y, R x y → ReflTransGen E x y) :
    ∃ d : ℕ, 0 < d ∧ ∀ x y, R x y → 0 < (A ^ d) x y := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ x y, R x y → 0 < (A ^ n) x y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases e : R x y
    · exact (sw_power_pos hR hA hd he (hr x y e)).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hxy => (e hxy).elim
  exact ((eventually_gt_atTop 0).and h).exists

-- Restrict the sums to a single component without changing the state type.
omit [DecidableEq X] in
lemma sw_row_restrict (hR : Equivalence R) (hA : SwKernel R 1 A)
    (w x : X) (hx : x ∈ swClass R w) : ∑ y ∈ swClass R w, A x y = 1 := by
  rw [← hA.row x]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  by_contra hn
  exact hy (sw_mem.mpr (hR.trans (sw_mem.mp hx) (hA.supp x y hn)))

omit [DecidableEq X] in
lemma sw_col_restrict (hR : Equivalence R) (hA : SwKernel R 1 A)
    (w y : X) (hy : y ∈ swClass R w) (v : X → ℝ) :
    ∑ x ∈ swClass R w, v x * A x y = (v ᵥ* A) y := by
  rw [Matrix.vecMul_apply_eq_sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have hz : A x y = 0 := by
    by_contra hn
    exact hx (sw_mem.mpr (hR.trans (sw_mem.mp hy) (hR.symm (hA.supp x y hn))))
  rw [hz, mul_zero]

omit [DecidableEq X] in
lemma sw_col_sum (hR : Equivalence R) (hA : SwKernel R 1 A)
    (w y : X) (hy : y ∈ swClass R w) : ∑ x ∈ swClass R w, A x y = 1 := by
  simpa only [Matrix.vecMul_apply_eq_sum, one_mul, hA.col] using
    sw_col_restrict hR hA w y hy (fun _ => 1)

omit [DecidableEq X] in
lemma sw_mass (hR : Equivalence R) (hA : SwKernel R 1 A) (w : X) (v : X → ℝ) :
    ∑ y ∈ swClass R w, (v ᵥ* A) y = ∑ x ∈ swClass R w, v x := by
  calc
    _ = ∑ y ∈ swClass R w, ∑ x ∈ swClass R w, v x * A x y :=
      Finset.sum_congr rfl fun y hy => (sw_col_restrict hR hA w y hy v).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.mul_sum, sw_row_restrict hR hA w x hx, mul_one]

-- The deviations sum to zero, so a common weight can be taken out of every entry.
omit [DecidableEq X] in
lemma sw_center (hR : Equivalence R) (hA : SwKernel R 1 A)
    (w y : X) (hy : y ∈ swClass R w) (v : X → ℝ) (c ε : ℝ)
    (hm : ∑ x ∈ swClass R w, v x = (swClass R w).card * c) :
    (v ᵥ* A) y - c = ∑ x ∈ swClass R w, (v x - c) * (A x y - ε) := by
  have hz : ∑ x ∈ swClass R w, (v x - c) = 0 := by
    rw [Finset.sum_sub_distrib, hm, Finset.sum_const, nsmul_eq_mul, sub_self]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  simp only [sub_mul, Finset.sum_sub_distrib, sw_col_restrict hR hA w y hy v,
    ← Finset.mul_sum, sw_col_sum hR hA w y hy, mul_one]

omit [DecidableEq X] in
lemma sw_contract (hR : Equivalence R) (hA : SwKernel R 1 A)
    (w : X) (v : X → ℝ) (c ε D : ℝ)
    (hm : ∑ x ∈ swClass R w, v x = (swClass R w).card * c)
    (hb : ∀ x ∈ swClass R w, |v x - c| ≤ D)
    (hl : ∀ x ∈ swClass R w, ∀ y ∈ swClass R w, ε ≤ A x y)
    (y : X) (hy : y ∈ swClass R w) :
    |(v ᵥ* A) y - c| ≤ D * (1 - (swClass R w).card * ε) := by
  rw [sw_center hR hA w y hy v c ε hm]
  calc
    _ ≤ ∑ x ∈ swClass R w, |(v x - c) * (A x y - ε)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ swClass R w, D * (A x y - ε) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hn := sub_nonneg.mpr (hl x hx y hy)
      rw [abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (hb x hx) hn
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sw_col_sum hR hA w y hy,
        Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq X] in
lemma sw_min (hR : Equivalence R) (hA : SwKernel R 1 A)
    (hp : ∀ x y, R x y → 0 < A x y) (w : X) :
    ∃ ε : ℝ, (∀ x ∈ swClass R w, ∀ y ∈ swClass R w, ε ≤ A x y) ∧
      0 ≤ 1 - (swClass R w).card * ε ∧ 1 - (swClass R w).card * ε < 1 := by
  have hw : w ∈ swClass R w := sw_mem.mpr (hR.refl _)
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := Finset.exists_min_image
    ((swClass R w).product (swClass R w)) (fun z => A z.1 z.2)
    ⟨(w, w), Finset.mem_product.mpr ⟨hw, hw⟩⟩
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have hpos : 0 < A i j := hp i j (hR.trans (hR.symm (sw_mem.mp hi)) (sw_mem.mp hj))
  have hl : ∀ x ∈ swClass R w, ∀ y ∈ swClass R w, A i j ≤ A x y :=
    fun x hx y hy => hmin (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  refine ⟨A i j, hl, sub_nonneg.mpr ?_, sub_lt_self _ (mul_pos (sw_card_pos hR w) hpos)⟩
  calc
    _ = ∑ _x ∈ swClass R w, A i j := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ swClass R w, A x w := Finset.sum_le_sum fun x hx => hl x hx w hw
    _ = 1 := sw_col_sum hR hA w w hw

variable {v : ℕ → X → ℝ}

lemma sw_advance (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k)) (n j : ℕ) :
    v ((p + 1) * n + j) = v ((p + 1) * n) ᵥ* swPrefix K j := by
  induction j with
  | zero => simp [swPrefix]
  | succ j ih =>
    have e : periodIndex p ((p + 1) * n + j) = periodIndex p j :=
      Fin.ext (Nat.mul_add_mod _ _ _)
    rw [← Nat.add_assoc, hs, ih, e, swPrefix, Matrix.vecMul_vecMul]

lemma sw_periods (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k)) (n d : ℕ) :
    v ((p + 1) * (n + d)) = v ((p + 1) * n) ᵥ* (swPrefix K (p + 1) ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.mul_succ, sw_advance hs (n + d), ih, pow_succ,
      Matrix.vecMul_vecMul]

lemma sw_mass_all (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i))
    (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k)) (w : X) (k : ℕ) :
    ∑ x ∈ swClass R w, v k x = ∑ x ∈ swClass R w, v 0 x := by
  have e : v k = v 0 ᵥ* swPrefix K k := by simpa using sw_advance hs 0 k
  rw [e, sw_mass hR (sw_prefix_kernel hR hk k)]

lemma sw_geometric (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i))
    (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k))
    (w : X) (d : ℕ) (c ε D : ℝ)
    (hm : ∀ k, ∑ x ∈ swClass R w, v k x = (swClass R w).card * c)
    (hb : ∀ x ∈ swClass R w, |v 0 x - c| ≤ D)
    (hl : ∀ x ∈ swClass R w, ∀ y ∈ swClass R w, ε ≤ (swPrefix K (p + 1) ^ d) x y)
    (n : ℕ) :
    ∀ x ∈ swClass R w, |v ((p + 1) * (d * n)) x - c| ≤
      D * (1 - (swClass R w).card * ε) ^ n := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [Nat.mul_succ d, sw_periods hs, pow_succ, ← mul_assoc D]
    exact sw_contract hR ((sw_prefix_kernel hR hk _).iterate hR d) w _ c ε _ (hm _) ih hl

lemma sw_remainder (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i))
    (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k))
    (w : X) (n k : ℕ) (c D : ℝ)
    (hm : ∀ j, ∑ x ∈ swClass R w, v j x = (swClass R w).card * c)
    (hb : ∀ x ∈ swClass R w, |v ((p + 1) * n) x - c| ≤ D)
    (hk' : (p + 1) * n ≤ k) : |v k w - c| ≤ D := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [sw_advance hs]
  have hj := sw_prefix_kernel hR hk j
  simpa only [mul_zero, sub_zero, mul_one] using
    sw_contract hR hj w _ c 0 D (hm _) hb (fun x _ y _ => hj.nn x y)
      w (sw_mem.mpr (hR.refl _))

lemma sw_limit (hR : Equivalence R) (hk : ∀ i, SwKernel R 1 (K i))
    (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k))
    (d : ℕ) (hp : ∀ x y, R x y → 0 < (swPrefix K (p + 1) ^ d) x y) (w : X) :
    Tendsto (fun k => v k w) atTop
      (𝓝 ((∑ x ∈ swClass R w, v 0 x) / (swClass R w).card)) := by
  let c := (∑ x ∈ swClass R w, v 0 x) / (swClass R w).card
  have hm (k : ℕ) : ∑ x ∈ swClass R w, v k x = (swClass R w).card * c := by
    rw [sw_mass_all hR hk hs w k]
    exact (mul_div_cancel₀ _ (sw_card_pos hR w).ne').symm
  obtain ⟨ε, hl, hn, ht⟩ :=
    sw_min hR ((sw_prefix_kernel hR hk (p + 1)).iterate hR d) hp w
  let D := ∑ x ∈ swClass R w, |v 0 x - c|
  have hb : ∀ x ∈ swClass R w, |v 0 x - c| ≤ D := fun x hx =>
    Finset.single_le_sum (f := fun z => |v 0 z - c|) (fun _ _ => abs_nonneg _) hx
  have hlim : Tendsto (fun n : ℕ => D * (1 - (swClass R w).card * ε) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hn ht).const_mul D
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨n, hn'⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  refine ⟨(p + 1) * (d * n), fun k hk' => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (sw_remainder hR hk hs w (d * n) k c _ hm
    (sw_geometric hR hk hs w d c ε D hm hb hl n) hk') hn'

lemma sw_model (hL : 2 ≤ L) (ℓ : Fin (p + 1) → Perm (Fin N))
    (K : Fin (p + 1) → Matrix (Fin L → Fin N) (Fin L → Fin N) ℝ)
    (hk : ∀ i, SwKernel (SectorRel (ℓ i)) 1 (K i))
    (hp : ∀ i x y, SectorRel (ℓ i) x y → 0 < K i x y)
    (v : ℕ → (Fin L → Fin N) → ℝ)
    (hs : ∀ k, v (k + 1) = v k ᵥ* K (periodIndex p k)) (w : Fin L → Fin N) :
    Tendsto (fun k => v k w) atTop (𝓝 (limitLaw ℓ (v 0) w)) := by
  have hR := sw_union_equiv hL ℓ
  have hu (i) : SwKernel (UnionRel ℓ) 1 (K i) := by
    refine ⟨(hk i).nn, (hk i).row, (hk i).col, ?_⟩
    intro x y h
    exact ReflTransGen.mono (fun _ _ e => ⟨i, e⟩) x y ((hk i).supp x y h)
  have hd : ∀ i x, 0 < K i x x := fun i x => hp i x x .refl
  have hP := sw_prefix_kernel hR hu (p + 1)
  have hdiag (x) : 0 < swPrefix K (p + 1) x x :=
    sw_period_pos hR hu hd (hd 0 x)
  have hedge (x y) (e : ∃ i, ssepMove (ℓ i) x y) : 0 < swPrefix K (p + 1) x y := by
    obtain ⟨i, hi⟩ := e
    exact sw_period_pos hR hu hd (hp i x y (ReflTransGen.single hi))
  obtain ⟨d, _, hmix⟩ := sw_block_pos hR hP hdiag hedge (fun _ _ h => h)
  unfold limitLaw
  rw [sw_card]
  exact sw_limit hR hu hs d hmix w

theorem wishpool_solution : wishpool_target_prop := by
  intro N L _ hL p ℓ μ0 _ _
  constructor
  · intro y
    exact sw_model hL ℓ (fun i => equilMatrix (ℓ i)) (fun i => sw_eq_kernel hL (ℓ i))
      (fun i _ _ h => sw_eq_pos hL (ℓ i) h) (equilDist ℓ μ0) (fun _ => rfl) y
  · intro τ ht y
    exact sw_model hL ℓ (fun i => exp (τ i • ssepGenerator (ℓ i)))
      (fun i => sw_dwell_kernel hL (ℓ i) (ht i))
      (fun i _ _ h => sw_dwell_pos hL (ℓ i) (ht i) h)
      (dwellDist ℓ τ μ0) (fun _ => rfl) y
