/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Standard solutions of the conjugate equations for simple objects

For an exact pairing of objects `X` and `Y`, the two conjugate cups are its coevaluation
and the dagger of its evaluation. The pairing is standard if closing any endomorphism
of `X` with these two cups gives the same endomorphism of the tensor unit.

When `X` and the unit have scalar endomorphisms, standardness is equivalent to equality
of the two cup norms. A positive rescaling makes any solution standard, preserving the
product of the original norms.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] {X Y : C}

/-- Standardness of a solution of the conjugate equations, expressed by equality of its
two induced forms on endomorphisms of the left object. -/
def IsStandard (_P : ExactPairing X Y) : Prop :=
  ∀ f : X ⟶ X, η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y

/-- The endomorphism test for standardness, with both traces valued in the endomorphisms
of the unit. -/
theorem isStandard_iff (P : ExactPairing X Y) :
    P.IsStandard ↔ ∀ f : X ⟶ X,
      η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y := Iff.rfl

/-- The two closed loops of a standard solution agree. -/
theorem IsStandard.coevaluation_comp_dagger {P : ExactPairing X Y} (h : P.IsStandard) :
    η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  simpa using h (𝟙 X)

variable [Preadditive C] [MonoidalPreadditive C]

/-- For an object with scalar endomorphisms it suffices to compare the two closed loops. -/
theorem isStandard_iff_of_surjective (P : ExactPairing X Y) {R : Type*} [CommSemiring R]
    [Linear R C] [MonoidalLinear R C] (hX : Function.Surjective (algebraMap R (End X))) :
    P.IsStandard ↔ η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  refine ⟨fun h ↦ h.coevaluation_comp_dagger, fun h f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX f
  simp [h]

variable [Linear ℂ C] [MonoidalLinear ℂ C]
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
  rcases subsingleton_or_nontrivial (End (𝟙_ C)) with hsub | hnon
  · exact Subsingleton.elim _ _
  let a := End.of (η_ X Y ≫ dagger (η_ X Y))
  let b := End.of (dagger (ε_ X Y) ≫ ε_ X Y)
  have hn : ‖a‖ = ‖b‖ := by
    simp [a, b, CStarCategory.norm_self_comp_dagger, CStarCategory.norm_dagger_comp_self, h]
  have scalar (x : End (𝟙_ C)) (hx : 0 ≤ x) : x = algebraMap ℂ _ (‖x‖ : ℂ) := by
    obtain ⟨z, hz⟩ := hUnit x
    have hm := spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg x hx)
    rw [← hz, spectrum.scalar_eq, Set.mem_singleton_iff, hz] at hm
    exact hz.symm.trans (congrArg _ hm.symm)
  exact (scalar a (End.self_comp_dagger_nonneg _)).trans
    ((congrArg (fun t : ℝ ↦ algebraMap ℂ _ (t : ℂ)) hn).trans
      (scalar b (End.dagger_comp_self_nonneg _)).symm)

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
  rw [(P.rescale c).isStandard_iff_norm_eq hUnit hX, rescale_coevaluation, rescale_evaluation,
    CStarCategory.norm_smul, CStarCategory.norm_smul, Units.val_inv_eq_inv_val, norm_inv]
  rw [eq_inv_mul_iff_mul_eq₀ (norm_ne_zero_iff.mpr c.ne_zero)]
  rw [sq, mul_assoc]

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
  have hε : 0 < ‖ε_ X Y‖ := by
    refine lt_of_le_of_ne (CStarCategory.norm_nonneg _) fun h ↦ hzero ?_
    have he := P.evaluation_coevaluation X Y
    rw [CStarCategory.norm_eq_zero.mp h.symm] at he
    exact (Limits.IsZero.iff_id_eq_zero X).2 (by simpa using (λ_ X).inv ≫= he.symm =≫ (ρ_ X).hom)
  let r := Real.sqrt (‖ε_ X Y‖ / ‖η_ X Y‖)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hε hη)
  refine ⟨r, hr, (P.isStandard_rescale_iff hUnit hX _).2 ?_⟩
  simp [Complex.norm_real, Real.norm_eq_abs, r, Real.sq_sqrt (div_nonneg hε.le hη.le),
    hη.ne']

end CategoryTheory.ExactPairing
