/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Standard
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal

/-!
# Intrinsic dimension in C*-tensor categories

The intrinsic dimension of a dualizable object is the infimum of the products of the
norms of evaluation and coevaluation, over all exact pairings with that object as left
member. The zigzag equations bound it below by one for nonzero objects. Unitary
isomorphisms preserve it.

For an object with scalar endomorphisms, all these norm products agree. Consequently
any pairing computes the intrinsic dimension, and any standard pairing attains the
infimum with squared coevaluation norm. If the tensor unit also has scalar
endomorphisms, a positive rescaling supplies such a standard pairing.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  §2.2.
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

/-- A standard pairing of an object with scalar endomorphisms attains intrinsic dimension
with squared coevaluation norm. -/
theorem CategoryTheory.ExactPairing.IsStandard.intrinsicDimension_eq_norm_coevaluation_sq
    {P : ExactPairing X Y} (hP : P.IsStandard)
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    intrinsicDimension X = ‖η_ X Y‖ ^ 2 := by
  rw [P.intrinsicDimension_eq_norm_coevaluation_mul_norm_evaluation hX,
    hP.norm_coevaluation_eq_norm_evaluation, sq]

/-- Over a scalar tensor unit, an object with scalar endomorphisms paired with `Y` admits
a standard pairing with `Y` attaining intrinsic dimension with squared coevaluation norm. -/
theorem CategoryTheory.ExactPairing.exists_isStandard_intrinsicDimension_eq_norm_coevaluation_sq
    (P : ExactPairing X Y)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ∃ Q : ExactPairing X Y, Q.IsStandard ∧
      intrinsicDimension X = ‖@ExactPairing.coevaluation C _ _ X Y Q‖ ^ 2 := by
  obtain ⟨r, hr, hQ⟩ := P.exists_pos_isStandard_rescale hUnit hX
  exact ⟨_, hQ, hQ.intrinsicDimension_eq_norm_coevaluation_sq hX⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Unitary transport of an exact pairing preserves its norm product. -/
theorem CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_exactPairingCongrLeft
    {X' : C} (P : ExactPairing X' Y) (e : X ≅ X') (he : IsUnitary e.hom) :
    ‖@ExactPairing.coevaluation C _ _ X Y (exactPairingCongrLeft e)‖ *
        ‖@ExactPairing.evaluation C _ _ X Y (exactPairingCongrLeft e)‖ =
      ‖η_ X' Y‖ * ‖ε_ X' Y‖ := by
  rw [exactPairingCongrLeft_coevaluation, exactPairingCongrLeft_evaluation,
    (he.whiskerLeft Y).norm_comp_left,
    ← e.dagger_hom_eq_inv_of_isUnitary he,
    (he.dagger.whiskerRight Y).norm_comp_right]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Intrinsic dimension is invariant under unitary isomorphism, including for objects without
right duals. -/
theorem CategoryTheory.Iso.intrinsicDimension_eq_of_isUnitary
    {X' : C} (e : X ≅ X') (he : IsUnitary e.hom) :
    intrinsicDimension X = intrinsicDimension X' := by
  have key {A B : C} (i : A ≅ B) (hi : IsUnitary i.hom) :
      pairingNormProducts B ⊆ pairingNormProducts A := by
    rintro d ⟨Y, P, rfl⟩
    exact ⟨Y, exactPairingCongrLeft i,
      (P.norm_coevaluation_mul_norm_evaluation_exactPairingCongrLeft i hi).symm⟩
  exact congrArg sInf (Set.Subset.antisymm
    (key e.symm (by
      simpa only [Iso.symm_hom, ← e.dagger_hom_eq_inv_of_isUnitary he] using he.dagger))
    (key e he))

end
