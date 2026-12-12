/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Standard
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Standard solutions of the conjugate equations for simple objects

For an exact pairing of `X` with `Y`, the two cups are the coevaluation and the dagger of
the evaluation. When `X` and the unit have scalar endomorphisms, standardness is
equivalent to equality of the two cup norms. A positive rescaling makes any solution standard,
preserving the product of the original norms.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] {X Y : C}

variable [Preadditive C] [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ A B : C, Norm (A ⟶ B)] [CStarCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- For a standard pairing the evaluation and coevaluation have equal norms. -/
theorem IsStandard.norm_coevaluation_eq_norm_evaluation {P : ExactPairing X Y}
    (h : P.IsStandard) : ‖η_ X Y‖ = ‖ε_ X Y‖ := by
  have hn := congrArg norm h.coevaluation_comp_dagger
  rw [CStarCategory.norm_self_comp_dagger, CStarCategory.norm_dagger_comp_self] at hn
  nlinarith [CStarCategory.norm_nonneg (η_ X Y), CStarCategory.norm_nonneg (ε_ X Y)]

/-- With scalar endomorphisms of both the unit and the object, equality of the cup norms
characterizes standard solutions. -/
theorem isStandard_iff_norm_eq (P : ExactPairing X Y)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    P.IsStandard ↔ ‖η_ X Y‖ = ‖ε_ X Y‖ := by
  refine ⟨fun h ↦ h.norm_coevaluation_eq_norm_evaluation, fun h ↦ ?_⟩
  rw [P.isStandard_iff_of_surjective hX]
  apply_fun End.of using fun _ _ h ↦ congrArg End.asHom h
  rw [eq_algebraMap_norm_of_nonneg (End.self_comp_dagger_nonneg _) (hUnit _),
    eq_algebraMap_norm_of_nonneg (End.dagger_comp_self_nonneg _) (hUnit _)]
  simp [CStarCategory.norm_self_comp_dagger, CStarCategory.norm_dagger_comp_self, h]

/-- Rescaling by any nonzero complex scalar preserves the product of the two cup norms. -/
theorem norm_coevaluation_mul_norm_evaluation_rescale (P : ExactPairing X Y) (c : ℂˣ) :
    ‖@coevaluation C _ _ X Y (P.rescale c)‖ * ‖@evaluation C _ _ X Y (P.rescale c)‖ =
      ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  simp [CStarCategory.norm_smul, mul_mul_mul_comm, c.ne_zero]

/-- A rescaling is standard exactly when the squared modulus of its scalar times the original
coevaluation norm equals the evaluation norm. Thus standardness fixes the modulus of the
rescaling on a nonzero object. -/
theorem isStandard_rescale_iff (P : ExactPairing X Y)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) (c : ℂˣ) :
    (P.rescale c).IsStandard ↔ ‖(c : ℂ)‖ ^ 2 * ‖η_ X Y‖ = ‖ε_ X Y‖ := by
  rw [(P.rescale c).isStandard_iff_norm_eq hUnit hX]
  simp [CStarCategory.norm_smul]
  field_simp

/-- An exact pairing on an object with scalar endomorphisms admits a positive real rescaling
which is standard, provided the tensor unit also has scalar endomorphisms. -/
theorem exists_pos_isStandard_rescale (P : ExactPairing X Y)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ∃ (r : ℝ) (hr : 0 < r),
      (P.rescale (Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne'))).IsStandard := by
  by_cases hzero : Limits.IsZero X
  · refine ⟨1, one_pos, (P.isStandard_rescale_iff hUnit hX _).2 ?_⟩
    rw [coevaluation_eq_zero_of_isZero_left hzero,
      evaluation_eq_zero_of_isZero_right (isZero_right_of_isZero_left hzero)]
    simp
  have hη : 0 < ‖η_ X Y‖ := lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (fun h ↦ coevaluation_ne_zero hzero (CStarCategory.norm_eq_zero.mp h.symm))
  have hε : 0 < ‖ε_ X Y‖ := lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (fun h ↦ evaluation_ne_zero hzero (CStarCategory.norm_eq_zero.mp h.symm))
  let r := Real.sqrt (‖ε_ X Y‖ / ‖η_ X Y‖)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hε hη)
  refine ⟨r, hr, (P.isStandard_rescale_iff hUnit hX _).2 ?_⟩
  simp [Complex.norm_real, Real.norm_eq_abs, r, Real.sq_sqrt (div_nonneg hε.le hη.le),
    hη.ne']

end CategoryTheory.ExactPairing
