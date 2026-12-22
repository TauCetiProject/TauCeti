/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Standard
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal
import TauCeti.Analysis.CStarAlgebra.Category.Idempotent
import Mathlib.Basic.Real.Pointwise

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
/-- Intrinsic dimension is invariant under isomorphism, including for objects without right duals.
The isomorphism need not be unitary: isomorphic objects of a C*-category are unitarily
isomorphic (`TauCeti.CStarCategory.exists_isUnitary_of_iso`). -/
theorem CategoryTheory.Iso.intrinsicDimension_eq {X' : C} (e : X ≅ X') :
    intrinsicDimension X = intrinsicDimension X' := by
  have key {A B : C} (i : A ≅ B) : pairingNormProducts B ⊆ pairingNormProducts A := by
    obtain ⟨u, hu⟩ := CStarCategory.exists_isUnitary_of_iso i
    rintro d ⟨Y, P, rfl⟩
    exact ⟨Y, exactPairingCongrLeft hu.toIso,
      (P.norm_coevaluation_mul_norm_evaluation_exactPairingCongrLeft hu.toIso
        (by simpa using hu)).symm⟩
  exact congrArg sInf (Set.Subset.antisymm (key e.symm) (key e))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The dagger of an exact pairing has the same norm product. -/
theorem CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_dagger
    (P : ExactPairing X Y) :
    ‖@ExactPairing.coevaluation C _ _ Y X P.dagger‖ *
        ‖@ExactPairing.evaluation C _ _ Y X P.dagger‖ =
      ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  rw [ExactPairing.dagger_coevaluation, ExactPairing.dagger_evaluation,
    CStarCategory.norm_dagger, CStarCategory.norm_dagger, mul_comm]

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

/-- The coevaluation of a tensor product of exact pairings has norm at most the product of the
norms of the two coevaluations. -/
theorem CategoryTheory.ExactPairing.norm_tensor_coevaluation_le [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] : ‖η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ ≤ ‖η_ X₁ Y₁‖ * ‖η_ X₂ Y₂‖ := by
  rw [ExactPairing.tensor_coevaluation_eq_comp]
  refine (CStarCategory.norm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (CStarCategory.norm_nonneg _))
  rw [((isUnitary_rightUnitor_inv X₁).whiskerRight Y₁).norm_comp_left, ← Category.assoc,
    (isUnitary_associator _ _ _).norm_comp_right,
    ((isUnitary_associator_inv _ _ _).whiskerRight Y₁).norm_comp_right]
  exact (CStarCategory.norm_whiskerRight_le _ _).trans (CStarCategory.norm_whiskerLeft_le _ _)

/-- The evaluation of a tensor product of exact pairings has norm at most the product of the
norms of the two evaluations. -/
theorem CategoryTheory.ExactPairing.norm_tensor_evaluation_le [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] : ‖ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ ≤ ‖ε_ X₁ Y₁‖ * ‖ε_ X₂ Y₂‖ := by
  rw [ExactPairing.tensor_evaluation_eq_comp, (isUnitary_associator _ _ _).norm_comp_left,
    ((isUnitary_associator_inv _ _ _).whiskerLeft Y₂).norm_comp_left]
  refine (CStarCategory.norm_comp_le _ _).trans (mul_le_mul ?_ ?_ (CStarCategory.norm_nonneg _)
    (CStarCategory.norm_nonneg _))
  · exact (CStarCategory.norm_whiskerLeft_le _ _).trans (CStarCategory.norm_whiskerRight_le _ _)
  · rw [((isUnitary_leftUnitor X₂).whiskerLeft Y₂).norm_comp_left]

/-- The tensor product of two exact pairings has norm product at most the product of their norm
products. -/
theorem CategoryTheory.ExactPairing.norm_tensor_coevaluation_mul_norm_tensor_evaluation_le
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ‖η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ * ‖ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ ≤
      (‖η_ X₁ Y₁‖ * ‖ε_ X₁ Y₁‖) * (‖η_ X₂ Y₂‖ * ‖ε_ X₂ Y₂‖) :=
  (mul_le_mul norm_tensor_coevaluation_le norm_tensor_evaluation_le
    (CStarCategory.norm_nonneg _)
    (mul_nonneg (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _))).trans_eq
    (by ring)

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
  have hdef (Z : C) : intrinsicDimension Z = sInf (pairingNormProducts Z) := rfl
  have key₂ : ∀ d₂ ∈ pairingNormProducts X₂,
      intrinsicDimension (X₁ ⊗ X₂) ≤ intrinsicDimension X₁ * d₂ := by
    intro d₂ hd₂
    rw [mul_comm, ← smul_eq_mul, hdef X₁,
      ← Real.sInf_smul_of_nonneg (nonneg_of_mem_pairingNormProducts hd₂)]
    refine le_csInf hne.smul_set ?_
    rintro _ ⟨d₁, hd₁, rfl⟩
    simpa only [smul_eq_mul, mul_comm] using key d₁ hd₁ d₂ hd₂
  rw [hdef X₂, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg intrinsicDimension_nonneg]
  refine le_csInf hne.smul_set ?_
  rintro _ ⟨d₂, hd₂, rfl⟩
  simpa only [smul_eq_mul] using key₂ d₂ hd₂

end Tensor

end
