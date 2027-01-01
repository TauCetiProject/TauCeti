/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Standard
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Biproduct
public import TauCeti.CategoryTheory.Dagger.RigidBiproduct
import TauCeti.Analysis.CStarAlgebra.Category.Biproduct
import TauCeti.Analysis.CStarAlgebra.Category.Idempotent
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Intrinsic dimension in C*-tensor categories

The intrinsic dimension of a dualizable object is the infimum of the products of the
norms of evaluation and coevaluation, over all exact pairings with that object as left
member. The zigzag equations bound it below by one for nonzero objects. Isomorphisms preserve
it, since isomorphic objects of a C*-category are unitarily isomorphic.

The dagger of a solution for `X` paired with `Y` is a solution for `Y` paired with `X`, with the
same norm product, so conjugate objects have the same intrinsic dimension. The tensor product of
solutions for `X₁` and `X₂` is a solution for `X₁ ⊗ X₂` whose norm product is at most the product
of theirs, so intrinsic dimension is submultiplicative.

For orthogonal sums, the sums of solutions for the summands form a solution for the sum, and
orthogonality makes its squared cup norms at most the sums of the squared cup norms of the
summands. Every finite biproduct in a C*-category carries an orthogonal bicone on the same point,
and the right dual of a finite biproduct is a biproduct of the right duals of the summands. After
balancing each summand's solution so that its two cups have equal norms, this shows that intrinsic
dimension is subadditive on finite biproducts.

For an object with scalar endomorphisms, all these norm products agree. Consequently
any pairing computes the intrinsic dimension. For arbitrary objects, a standard pairing attains
the infimum with its squared coevaluation norm, and over a scalar tensor unit both of its loop
values `coev† coev` and `ev ev†` are the intrinsic dimension. If both the object and the tensor
unit have scalar endomorphisms, a positive rescaling supplies such a standard pairing.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  §2.2, especially Theorem 2.2.17 for the minimum formula.
-/

public section

open CategoryTheory MonoidalCategory Limits

open TauCeti

section

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C]

/-- Norm products of exact pairings with `X` as left member. -/
def TauCeti.pairingNormProducts (X : C) : Set ℝ :=
  {d : ℝ | ∃ (Y : C) (P : ExactPairing X Y),
    d = ‖@ExactPairing.coevaluation C _ _ X Y P‖ * ‖@ExactPairing.evaluation C _ _ X Y P‖}

/-- The intrinsic dimension is the infimum of the norm products of all solutions of the
conjugate equations. On an object without a right dual the defining set is empty, so the
value is zero by the convention for the real infimum. -/
noncomputable def TauCeti.intrinsicDimension (X : C) : ℝ :=
  sInf (pairingNormProducts X)

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C]
    [DaggerLinear ℂ C] [CStarCategory C] in
/-- Intrinsic dimension is the infimum of the norm products of all exact pairings. -/
theorem TauCeti.intrinsicDimension_def (X : C) :
    intrinsicDimension X = sInf (pairingNormProducts X) := by
  rfl

variable {X Y : C}

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C]
    [DaggerLinear ℂ C] [CStarCategory C] in
/-- Membership in the set defining intrinsic dimension is witnessed by an exact pairing. -/
theorem TauCeti.mem_pairingNormProducts_iff {d : ℝ} :
    d ∈ pairingNormProducts X ↔ ∃ (Y : C) (P : ExactPairing X Y),
      d = ‖@ExactPairing.coevaluation C _ _ X Y P‖ *
        ‖@ExactPairing.evaluation C _ _ X Y P‖ := Iff.rfl

private theorem TauCeti.nonneg_of_mem_pairingNormProducts {d : ℝ}
    (hd : d ∈ pairingNormProducts X) : 0 ≤ d := by
  obtain ⟨Y, P, rfl⟩ := hd
  exact mul_nonneg (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _)

private theorem TauCeti.normProducts_bddBelow (X : C) : BddBelow (pairingNormProducts X) :=
  ⟨0, fun _ hd ↦ nonneg_of_mem_pairingNormProducts hd⟩

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C]
    [DaggerLinear ℂ C] [CStarCategory C] in
/-- An object admitting no exact pairing has intrinsic dimension zero. -/
theorem TauCeti.intrinsicDimension_eq_zero_of_forall_isEmpty
    (h : ∀ Y, IsEmpty (ExactPairing X Y)) : intrinsicDimension X = 0 := by
  have hempty : pairingNormProducts X = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨Y, P, _⟩ := mem_pairingNormProducts_iff.mp hd
    exact (h Y).false P
  simp [intrinsicDimension, hempty]

/-- Every exact pairing gives an upper bound for intrinsic dimension. -/
theorem CategoryTheory.ExactPairing.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation
    (P : ExactPairing X Y) :
    intrinsicDimension X ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ :=
  csInf_le (normProducts_bddBelow X) ⟨Y, P, rfl⟩

/-- A number bounds intrinsic dimension below exactly when it bounds every solution's norm
product below. -/
theorem TauCeti.le_intrinsicDimension_iff [HasRightDual X] (r : ℝ) :
    r ≤ intrinsicDimension X ↔ ∀ (Y : C) (P : ExactPairing X Y),
      r ≤ ‖@ExactPairing.coevaluation C _ _ X Y P‖ *
        ‖@ExactPairing.evaluation C _ _ X Y P‖ := by
  refine ⟨fun h Y P ↦
    h.trans P.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation, fun h ↦ ?_⟩
  exact le_csInf ⟨_, Xᘁ, HasRightDual.exact, rfl⟩ (by rintro d ⟨Y, P, rfl⟩; exact h Y P)

/-- Intrinsic dimension is nonnegative. -/
theorem TauCeti.intrinsicDimension_nonneg : 0 ≤ intrinsicDimension X :=
  Real.sInf_nonneg fun _ hd ↦ nonneg_of_mem_pairingNormProducts hd

/-- There are solutions with norm product arbitrarily close to intrinsic dimension from
above. This does not assert that the infimum is attained. -/
theorem TauCeti.exists_norm_coevaluation_mul_norm_evaluation_lt [HasRightDual X] {r : ℝ}
    (hr : intrinsicDimension X < r) :
    ∃ (Y : C) (P : ExactPairing X Y),
      ‖@ExactPairing.coevaluation C _ _ X Y P‖ *
        ‖@ExactPairing.evaluation C _ _ X Y P‖ < r := by
  by_contra! h
  exact (le_intrinsicDimension_iff r).2 h |>.not_gt hr

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C]

/-- The intrinsic dimension of a nonzero dualizable object is at least one. -/
theorem TauCeti.one_le_intrinsicDimension [HasRightDual X] (hX : ¬IsZero X) :
    1 ≤ intrinsicDimension X :=
  (le_intrinsicDimension_iff 1).2 fun _ _ ↦
    CStarCategory.one_le_norm_coevaluation_mul_norm_evaluation hX

/-- The intrinsic dimension of a nonzero object with a right dual is positive. -/
theorem TauCeti.intrinsicDimension_pos [HasRightDual X] (hX : ¬IsZero X) :
    0 < intrinsicDimension X :=
  zero_lt_one.trans_le (one_le_intrinsicDimension hX)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- Zero objects have intrinsic dimension zero. -/
theorem TauCeti.intrinsicDimension_eq_zero_of_isZero (hX : IsZero X) :
    intrinsicDimension X = 0 := by
  apply le_antisymm _ intrinsicDimension_nonneg
  apply Real.sInf_nonpos
  rintro d ⟨Y, P, rfl⟩
  simp [coevaluation_eq_zero_of_isZero_left hX]

/-- A dualizable object has intrinsic dimension zero exactly when it is a zero object. -/
@[simp] theorem TauCeti.intrinsicDimension_eq_zero_iff [HasRightDual X] :
    intrinsicDimension X = 0 ↔ IsZero X := by
  refine ⟨fun h ↦ ?_, intrinsicDimension_eq_zero_of_isZero⟩
  by_contra hX
  have := one_le_intrinsicDimension hX
  linarith

/-- The tensor unit has dimension one unless it is zero, in which case its dimension is zero. -/
@[simp] theorem TauCeti.intrinsicDimension_unit : intrinsicDimension (𝟙_ C) = ‖𝟙 (𝟙_ C)‖ := by
  by_cases h : IsZero (𝟙_ C)
  · rw [intrinsicDimension_eq_zero_of_isZero h, h.norm_id]
  apply le_antisymm
  · rw [CStarCategory.norm_id h]
    refine (ExactPairing.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation
      (X := 𝟙_ C) (Y := 𝟙_ C) exactPairingUnit).trans ?_
    rw [TauCeti.ExactPairing.unit_coevaluation, TauCeti.ExactPairing.unit_evaluation]
    simpa only [one_mul] using mul_le_mul (isUnitary_rightUnitor_inv _).norm_le_one
      (isUnitary_rightUnitor _).norm_le_one (CStarCategory.norm_nonneg _) zero_le_one
  · rw [CStarCategory.norm_id h]
    exact one_le_intrinsicDimension h

/-- On an object with scalar endomorphisms, any solution computes intrinsic dimension. -/
theorem CategoryTheory.ExactPairing.intrinsicDimension_eq_norm_coevaluation_mul_norm_evaluation
    (P : ExactPairing X Y)
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    intrinsicDimension X = ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  let : HasRightDual X := ⟨Y⟩
  apply le_antisymm (ExactPairing.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation P)
  exact (le_intrinsicDimension_iff _).2 fun Z Q ↦
    (ExactPairing.norm_coevaluation_mul_norm_evaluation_eq P Q hX).symm.le

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A standard pairing attains intrinsic dimension with its squared coevaluation norm. -/
theorem CategoryTheory.ExactPairing.IsStandard.intrinsicDimension_eq_norm_coevaluation_sq
    {P : ExactPairing X Y} (hP : P.IsStandard) :
    intrinsicDimension X = ‖η_ X Y‖ ^ 2 := by
  apply le_antisymm
  · simpa [← hP.norm_coevaluation_eq_norm_evaluation, sq] using
      P.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation
  have hbound :=
    let _ : HasRightDual X := ⟨Y⟩
    le_intrinsicDimension_iff (X := X) (‖η_ X Y‖ ^ 2)
  apply hbound.2
  intro Z Q
  -- Transport the competitor to the same right dual without changing its norm product.
  obtain ⟨u, hu⟩ := (rightDualIso P Q).exists_isUnitary
  let Q' : ExactPairing X Y := @exactPairingCongrRight C _ _ X Y Z Q hu.toIso
  rw [← Q.norm_coevaluation_mul_norm_evaluation_exactPairingCongrRight hu.toIso (by simpa)]
  let t := leftDualIso P Q'
  let η := @ExactPairing.coevaluation C _ _ X Y P
  let ε := @ExactPairing.evaluation C _ _ X Y P
  have hη : η ≫ t.hom ▷ Y = @ExactPairing.coevaluation C _ _ X Y Q' :=
    coevaluation_comp_leftDualIso_hom_whiskerRight P Q'
  have hε : Y ◁ t.inv ≫ ε = @ExactPairing.evaluation C _ _ X Y Q' := by
    dsimp only [ε]
    rw [← whiskerLeft_leftDualIso_hom_evaluation P Q', ← whiskerLeft_comp_assoc,
      t.inv_hom_id, whiskerLeft_id, Category.id_comp]
  -- Standardness transfers the norm of the competing evaluation to a modified coevaluation.
  let v := η ≫ dagger t.inv ▷ Y
  have hv : ‖v‖ = ‖@ExactPairing.evaluation C _ _ X Y Q'‖ := by
    apply (sq_eq_sq₀ (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _)).mp
    rw [← CStarCategory.norm_self_comp_dagger v, ← CStarCategory.norm_dagger_comp_self, ← hε]
    have hclosure := (isStandard_iff P).1 hP (dagger t.inv ≫ t.inv)
    dsimp only [v, η, ε]
    simpa only [dagger_comp, dagger_whiskerRight, dagger_whiskerLeft, dagger_dagger,
      Category.assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc] using
      congrArg (fun f : 𝟙_ C ⟶ 𝟙_ C ↦ ‖f‖) hclosure
  -- The comparison and its inverse cancel between the two modified coevaluations.
  have hcross : @ExactPairing.coevaluation C _ _ X Y Q' ≫ dagger v = η ≫ dagger η := by
    rw [← hη]
    dsimp only [v]
    simp only [dagger_comp, dagger_whiskerRight, dagger_dagger, Category.assoc,
      ← comp_whiskerRight_assoc, t.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [← hv, ← CStarCategory.norm_dagger v,
    ← CStarCategory.norm_self_comp_dagger η, ← hcross]
  exact CStarCategory.norm_comp_le _ _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- For a standard pairing over a scalar tensor unit, `coev† coev` is the intrinsic dimension. -/
theorem CategoryTheory.ExactPairing.IsStandard.coevaluation_comp_dagger_coevaluation
    {P : ExactPairing X Y} (hP : P.IsStandard)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    η_ X Y ≫ dagger (η_ X Y) = (intrinsicDimension X : ℂ) • 𝟙 (𝟙_ C) := by
  rw [CStarCategory.self_comp_dagger_eq_norm_sq_smul_id _ hC,
    hP.intrinsicDimension_eq_norm_coevaluation_sq, Complex.ofReal_pow]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- For a standard pairing over a scalar tensor unit, `ev ev†` is the intrinsic dimension. -/
theorem CategoryTheory.ExactPairing.IsStandard.dagger_evaluation_comp_evaluation
    {P : ExactPairing X Y} (hP : P.IsStandard)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    dagger (ε_ X Y) ≫ ε_ X Y = (intrinsicDimension X : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← hP.coevaluation_comp_dagger, hP.coevaluation_comp_dagger_coevaluation hC]

/-- Over a scalar tensor unit, an object with scalar endomorphisms paired with `Y` admits
a standard pairing with `Y` attaining intrinsic dimension with squared coevaluation norm. -/
theorem CategoryTheory.ExactPairing.exists_isStandard_intrinsicDimension_eq_norm_coevaluation_sq
    (P : ExactPairing X Y)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ∃ Q : ExactPairing X Y, Q.IsStandard ∧
      intrinsicDimension X = ‖@ExactPairing.coevaluation C _ _ X Y Q‖ ^ 2 := by
  obtain ⟨r, hr, hQ⟩ := P.exists_pos_isStandard_rescale hUnit hX
  exact ⟨_, hQ, hQ.intrinsicDimension_eq_norm_coevaluation_sq⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Intrinsic dimension is invariant under isomorphism, including for objects without right duals.
The isomorphism need not be unitary: isomorphic objects of a C*-category are unitarily
isomorphic (`CategoryTheory.Iso.exists_isUnitary`). -/
theorem CategoryTheory.Iso.intrinsicDimension_eq {X' : C} (e : X ≅ X') :
    intrinsicDimension X = intrinsicDimension X' := by
  have key {A B : C} (i : A ≅ B) : pairingNormProducts B ⊆ pairingNormProducts A := by
    obtain ⟨u, hu⟩ := i.exists_isUnitary
    rintro d ⟨Y, P, rfl⟩
    exact ⟨Y, exactPairingCongrLeft hu.toIso,
      (P.norm_coevaluation_mul_norm_evaluation_exactPairingCongrLeft hu.toIso
        (by simpa using hu)).symm⟩
  exact congrArg sInf (Set.Subset.antisymm (key e.symm) (key e))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem CategoryTheory.ExactPairing.intrinsicDimension_right_le_left
    (P : ExactPairing X Y) : intrinsicDimension Y ≤ intrinsicDimension X := by
  refine le_csInf ⟨_, Y, P, rfl⟩ ?_
  rintro d ⟨Y', Q, rfl⟩
  -- The right member `Y'` of `Q` is isomorphic to `Y`, and the dagger of `Q` pairs it with `X`.
  rw [(rightDualIso P Q).intrinsicDimension_eq,
    ← Q.norm_coevaluation_mul_norm_evaluation_dagger]
  exact Q.dagger.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **Conjugate objects have the same intrinsic dimension.** If `X` and `Y` are paired by the
conjugate equations, then `Y` has the same intrinsic dimension as `X`. -/
theorem CategoryTheory.ExactPairing.intrinsicDimension_right_eq_left (P : ExactPairing X Y) :
    intrinsicDimension Y = intrinsicDimension X :=
  le_antisymm P.intrinsicDimension_right_le_left P.dagger.intrinsicDimension_right_le_left

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The right dual of an object has the same intrinsic dimension as the object. -/
@[simp] theorem TauCeti.intrinsicDimension_rightDual (X : C) [HasRightDual X] :
    intrinsicDimension Xᘁ = intrinsicDimension X :=
  ExactPairing.intrinsicDimension_right_eq_left (X := X) inferInstance

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The left dual of an object has the same intrinsic dimension as the object. -/
@[simp] theorem TauCeti.intrinsicDimension_leftDual (X : C) [HasLeftDual X] :
    intrinsicDimension (ᘁX) = intrinsicDimension X :=
  (ExactPairing.intrinsicDimension_right_eq_left (Y := X) inferInstance).symm

section Tensor

variable {X₁ X₂ Y₁ Y₂ : C}

/-- **Intrinsic dimension is submultiplicative.** For objects with right duals, the intrinsic
dimension of a tensor product is at most the product of the intrinsic dimensions. -/
theorem TauCeti.intrinsicDimension_tensor_le [HasRightDual X₁] [HasRightDual X₂] :
    intrinsicDimension (X₁ ⊗ X₂) ≤ intrinsicDimension X₁ * intrinsicDimension X₂ := by
  -- Every pair of solutions for `X₁` and `X₂` bounds the dimension of `X₁ ⊗ X₂` by the product
  -- of their norm products; pass to the infimum in each factor in turn.
  have key : ∀ d₁ ∈ pairingNormProducts X₁, ∀ d₂ ∈ pairingNormProducts X₂,
      intrinsicDimension (X₁ ⊗ X₂) ≤ d₁ * d₂ := by
    rintro _ ⟨Y₁, P₁, rfl⟩ _ ⟨Y₂, P₂, rfl⟩
    exact (ExactPairing.tensor (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂)
      |>.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation).trans
      ExactPairing.norm_tensor_coevaluation_mul_norm_tensor_evaluation_le
  have hne {Z : C} [HasRightDual Z] : (pairingNormProducts Z).Nonempty :=
    ⟨_, Zᘁ, HasRightDual.exact, rfl⟩
  have key₂ : ∀ d₂ ∈ pairingNormProducts X₂,
      intrinsicDimension (X₁ ⊗ X₂) ≤ intrinsicDimension X₁ * d₂ := by
    intro d₂ hd₂
    rw [mul_comm, ← smul_eq_mul, intrinsicDimension_def X₁,
      ← Real.sInf_smul_of_nonneg (nonneg_of_mem_pairingNormProducts hd₂)]
    refine le_csInf hne.smul_set ?_
    rintro _ ⟨d₁, hd₁, rfl⟩
    simpa only [smul_eq_mul, mul_comm] using key d₁ hd₁ d₂ hd₂
  rw [intrinsicDimension_def X₂, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg intrinsicDimension_nonneg]
  refine le_csInf hne.smul_set ?_
  rintro _ ⟨d₂, hd₂, rfl⟩
  simpa only [smul_eq_mul] using key₂ d₂ hd₂

end Tensor

section Biproduct

/-- For any `r` above the intrinsic dimension of `X`, there is a pairing with its chosen right
dual whose coevaluation and evaluation have equal norms and whose norm product is less than `r`. -/
theorem TauCeti.exists_rightDual_norm_coevaluation_eq_norm_evaluation_and_mul_lt
    [HasRightDual X] {r : ℝ}
    (hr : intrinsicDimension X < r) :
    ∃ P : ExactPairing X Xᘁ,
      ‖@ExactPairing.coevaluation C _ _ X Xᘁ P‖ = ‖@ExactPairing.evaluation C _ _ X Xᘁ P‖ ∧
        ‖@ExactPairing.coevaluation C _ _ X Xᘁ P‖ *
          ‖@ExactPairing.evaluation C _ _ X Xᘁ P‖ < r := by
  obtain ⟨Y, P, hP⟩ := exists_norm_coevaluation_mul_norm_evaluation_lt hr
  -- Move `P` to the chosen right dual along a unitary, then balance the two cups.
  obtain ⟨u, hu⟩ := (rightDualIso P (HasRightDual.exact (X := X))).exists_isUnitary
  let Q : ExactPairing X Xᘁ := @exactPairingCongrRight C _ _ X Xᘁ Y P hu.toIso.symm
  have hQ := P.norm_coevaluation_mul_norm_evaluation_exactPairingCongrRight hu.toIso.symm
    (by simpa using hu.dagger)
  obtain ⟨t, ht, heq⟩ := Q.exists_pos_norm_coevaluation_eq_norm_evaluation_rescale
  refine ⟨Q.rescale _, heq, ?_⟩
  rw [Q.norm_coevaluation_mul_norm_evaluation_rescale, hQ]
  exact hP

variable {ι : Type*} [Fintype ι] {X Y : ι → C} {c : Bicone X} {c' : Bicone Y}

omit [MonoidalLinear ℂ C] in
/-- The norm bound for orthogonal sums:
`CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_le` for orthogonal bicones, paired
with a given orthogonal limit bicone over the right members. -/
private theorem CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_le_of_isOrthogonal
    [P : ∀ i, ExactPairing (X i) (Y i)] (hc : c.IsBilimit) (hc' : c'.IsBilimit)
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) :
    intrinsicDimension c.pt ≤ (∑ i, (‖η_ (X i) (Y i)‖ ^ 2 + ‖ε_ (X i) (Y i)‖ ^ 2)) / 2 := by
  let Q : ExactPairing c.pt c'.pt := hc.exactPairing hc'
  have hηn : ‖η_ c.pt c'.pt‖ ^ 2 ≤ ∑ i, ‖η_ (X i) (Y i)‖ ^ 2 := by
    rw [hc.exactPairing_coevaluation]
    exact ho.norm_sum_comp_tensorHom_sq_le ho' _
  have hεn : ‖ε_ c.pt c'.pt‖ ^ 2 ≤ ∑ i, ‖ε_ (X i) (Y i)‖ ^ 2 := by
    rw [← CStarCategory.norm_dagger, hc.dagger_evaluation_exactPairing hc' ho ho']
    simpa using ho'.norm_sum_comp_tensorHom_sq_le ho fun i ↦ dagger (ε_ (X i) (Y i))
  refine Q.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation.trans ?_
  rw [Finset.sum_add_distrib]
  nlinarith [sq_nonneg (‖η_ c.pt c'.pt‖ - ‖ε_ c.pt c'.pt‖)]

omit [MonoidalLinear ℂ C] in
/-- **The norm bound for biproducts.** If each `X i` is paired with `Y i` by a solution of the
conjugate equations, the intrinsic dimension of the point of a finite limit bicone over `X` is
at most half the sum of the squared norms of the coevaluations and evaluations.
No right dual of the point is assumed. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_le
    [P : ∀ i, ExactPairing (X i) (Y i)] (hc : c.IsBilimit) :
    intrinsicDimension c.pt ≤ (∑ i, (‖η_ (X i) (Y i)‖ ^ 2 + ‖ε_ (X i) (Y i)‖ ^ 2)) / 2 := by
  by_cases h : Nonempty (HasRightDual c.pt)
  swap
  · rw [intrinsicDimension_eq_zero_of_forall_isEmpty fun Y ↦ ⟨fun P ↦ h ⟨⟨Y⟩⟩⟩]
    positivity
  obtain ⟨_⟩ := h
  -- With `Y i` as the chosen right dual of `X i`, the right dual of `c.pt` is the point of a
  -- limit bicone over `Y`.
  let _ : ∀ i, HasRightDual (X i) := fun i ↦ ⟨Y i⟩
  let c' : Bicone Y := c.rightDual
  have hc' : c'.IsBilimit := hc.rightDual
  exact intrinsicDimension_pt_le_of_isOrthogonal (P := P) (c := c.orthogonalize)
    (c' := c'.orthogonalize) (Bicone.isBilimitOrthogonalize hc) (Bicone.isBilimitOrthogonalize hc')
    (Bicone.isOrthogonal_orthogonalize c) (Bicone.isOrthogonal_orthogonalize c')

/-- **Intrinsic dimension is subadditive.** The intrinsic dimension of a finite biproduct of
dualizable objects is at most the sum of their intrinsic dimensions. -/
theorem TauCeti.intrinsicDimension_biproduct_le (X : ι → C) [HasBiproduct X]
    [∀ i, HasRightDual (X i)] :
    intrinsicDimension (⨁ X) ≤ ∑ i, intrinsicDimension (X i) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hδε⟩ := exists_pos_mul_lt hδ (Fintype.card ι : ℝ)
  choose P hPeq hPlt using fun i ↦
    exists_rightDual_norm_coevaluation_eq_norm_evaluation_and_mul_lt (X := X i)
      (r := intrinsicDimension (X i) + ε) (lt_add_of_pos_right _ hε)
  refine ((biproduct.isBilimit X).intrinsicDimension_pt_le (P := P)).trans ?_
  rw [Finset.sum_div]
  have hsum : (∑ i, (‖@ExactPairing.coevaluation C _ _ _ _ (P i)‖ ^ 2 +
      ‖@ExactPairing.evaluation C _ _ _ _ (P i)‖ ^ 2) / 2) ≤
      ∑ i, (intrinsicDimension (X i) + ε) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hPlt i).le
    rw [hPeq i] at hi ⊢
    nlinarith
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add_right hδε.le _)

end Biproduct

end
