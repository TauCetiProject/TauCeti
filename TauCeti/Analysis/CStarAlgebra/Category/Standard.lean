/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Standard
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.CategoryTheory.Monoidal.Rigid.Simple

/-!
# Standard solutions of the conjugate equations in C*-categories

For an exact pairing of `X` with `Y`, the two cups are the coevaluation and the dagger of
the evaluation. When `X` and the unit have scalar endomorphisms, standardness is
equivalent to equality of the two cup norms. A positive rescaling makes any solution standard,
preserving the product of the original norms.

In a dagger monoidal C*-category, let `P` and `Q` be exact pairings of an object `X` with scalar
endomorphisms, with right duals `Y` and `Y'`. The comparison `T = rightDualIso P Q` then has
`T ≫ dagger T` and `dagger T ≫ T` equal to `‖T‖ ^ 2` times the identity. Transport along `T`
multiplies squared norms by `‖T‖ ^ 2` for coevaluation from `P` to `Q` and evaluation from `Q`
to `P`. Consequently:

* the product `‖η‖ * ‖ε‖` of the two cup norms is the same for every solution of the conjugate
  equations for `X`, and for a standard solution it is `‖η‖ ^ 2`, the intrinsic dimension of `X`;
* standard solutions are unique up to unitary transport: the comparison between two standard
  solutions is unitary, and a solution is standard exactly when its comparison with a standard
  one is unitary.

For an arbitrary object and an arbitrary unit, the mates of endomorphisms with respect to a
standard pairing are compatible with the dagger. The mate of the range projection of an isometry
`v : Z ⟶ X` is therefore again a self-adjoint projection, and when the category has unitary
splittings `Z` inherits a standard pairing from `X`.

## Main declarations

* `CategoryTheory.ExactPairing.rightDualIso_hom_comp_dagger`,
  `CategoryTheory.ExactPairing.dagger_comp_rightDualIso_hom`: the comparison is a scalar multiple
  of a unitary;
* `CategoryTheory.ExactPairing.norm_coevaluation_sq_eq_norm_rightDualIso_hom_sq_mul`,
  `CategoryTheory.ExactPairing.norm_evaluation_sq_eq_norm_rightDualIso_hom_sq_mul`: the effect of
  transport on the squared cup norms;
* `CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_eq`: the norm product does
  not depend on the solution;
* `CategoryTheory.ExactPairing.IsStandard.norm_coevaluation_sq_eq`: a standard solution has
  squared cup norm equal to the norm product of any solution;
* `CategoryTheory.ExactPairing.IsStandard.isUnitary_rightDualIso_hom`: uniqueness of standard
  solutions up to unitary transport;
* `CategoryTheory.ExactPairing.IsStandard.isStandard_iff_isUnitary_rightDualIso_hom`: the
  standard solutions are exactly the unitary transports of a given one;
* `CategoryTheory.ExactPairing.IsStandard.dagger_rightMate`: mates with respect to a standard
  pairing commute with the dagger;
* `CategoryTheory.ExactPairing.IsStandard.exists_isStandard_ofRetract`: subobjects inherit
  standard solutions.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2,
  Proposition 2.2.13.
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

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
variable [DaggerMonoidalCategory C] in
/-- The dagger of an exact pairing has the same norm product. -/
theorem norm_coevaluation_mul_norm_evaluation_dagger
    (P : ExactPairing X Y) :
    ‖@ExactPairing.coevaluation C _ _ Y X P.dagger‖ *
        ‖@ExactPairing.evaluation C _ _ Y X P.dagger‖ =
      ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  rw [ExactPairing.dagger_coevaluation, ExactPairing.dagger_evaluation,
    CStarCategory.norm_dagger, CStarCategory.norm_dagger, mul_comm]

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

section Uniqueness

variable [DaggerMonoidalCategory C] {Y' : C}

omit [DaggerMonoidalCategory C] in
/-- For an object `X` with scalar endomorphisms, the comparison `T` between the right duals of
two exact pairings of `X` satisfies `T ≫ dagger T = ‖T‖ ^ 2 • 𝟙 Y`. -/
theorem rightDualIso_hom_comp_dagger (P : ExactPairing X Y) (Q : ExactPairing X Y')
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    (rightDualIso P Q).hom ≫ dagger (rightDualIso P Q).hom =
      (‖(rightDualIso P Q).hom‖ : ℂ) ^ 2 • 𝟙 Y :=
  CStarCategory.self_comp_dagger_eq_norm_sq_smul_id _
    (TauCeti.surjective_algebraMap_end_left_iff_right.1 hX)

omit [DaggerMonoidalCategory C] in
/-- For an object `X` with scalar endomorphisms, the comparison `T` between the right duals of
two exact pairings of `X` satisfies `dagger T ≫ T = ‖T‖ ^ 2 • 𝟙 Y'`. -/
theorem dagger_comp_rightDualIso_hom (P : ExactPairing X Y) (Q : ExactPairing X Y')
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    dagger (rightDualIso P Q).hom ≫ (rightDualIso P Q).hom =
      (‖(rightDualIso P Q).hom‖ : ℂ) ^ 2 • 𝟙 Y' :=
  CStarCategory.dagger_comp_self_eq_norm_sq_smul_id _
    (TauCeti.surjective_algebraMap_end_left_iff_right.1 hX)

/-- For an object `X` with scalar endomorphisms, transporting the coevaluation of `P` along the
comparison `T = rightDualIso P Q` to that of `Q` multiplies its squared norm by `‖T‖ ^ 2`. -/
theorem norm_coevaluation_sq_eq_norm_rightDualIso_hom_sq_mul (P : ExactPairing X Y)
    (Q : ExactPairing X Y') (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ‖η_ X Y'‖ ^ 2 = ‖(rightDualIso P Q).hom‖ ^ 2 * ‖η_ X Y‖ ^ 2 := by
  rw [← coevaluation_comp_whiskerLeft_rightDualIso_hom P Q,
    CStarCategory.norm_comp_sq_of_comp_dagger_eq_smul_id (c := (‖(rightDualIso P Q).hom‖ : ℂ) ^ 2)
      (by rw [dagger_whiskerLeft, ← whiskerLeft_comp, rightDualIso_hom_comp_dagger P Q hX,
        MonoidalLinear.whiskerLeft_smul, whiskerLeft_id])]
  simp

/-- For an object `X` with scalar endomorphisms, transporting the evaluation of `Q` along the
comparison `T = rightDualIso P Q` to that of `P` multiplies its squared norm by `‖T‖ ^ 2`. -/
theorem norm_evaluation_sq_eq_norm_rightDualIso_hom_sq_mul (P : ExactPairing X Y)
    (Q : ExactPairing X Y') (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ‖ε_ X Y‖ ^ 2 = ‖(rightDualIso P Q).hom‖ ^ 2 * ‖ε_ X Y'‖ ^ 2 := by
  rw [← rightDualIso_hom_whiskerRight_evaluation P Q,
    CStarCategory.norm_comp_sq_of_dagger_comp_eq_smul_id (c := (‖(rightDualIso P Q).hom‖ : ℂ) ^ 2)
      (by rw [dagger_whiskerRight, ← comp_whiskerRight, dagger_comp_rightDualIso_hom P Q hX,
        MonoidalLinear.smul_whiskerRight, id_whiskerRight])]
  simp

/-- For an object with scalar endomorphisms, the product of the norms of the two cups is the same
for every solution of the conjugate equations. -/
theorem norm_coevaluation_mul_norm_evaluation_eq (P : ExactPairing X Y) (Q : ExactPairing X Y')
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ‖η_ X Y'‖ * ‖ε_ X Y'‖ = ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  have h₁ := norm_coevaluation_sq_eq_norm_rightDualIso_hom_sq_mul P Q hX
  have h₂ := norm_evaluation_sq_eq_norm_rightDualIso_hom_sq_mul P Q hX
  refine (pow_left_inj₀ (mul_nonneg (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _))
    (mul_nonneg (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, h₁, h₂]
  ring

/-- For an object with scalar endomorphisms, the squared cup norm of a standard solution is the
product of the cup norms of any solution of the conjugate equations. This common value is the
intrinsic dimension of the object. -/
theorem IsStandard.norm_coevaluation_sq_eq {P : ExactPairing X Y} (hP : P.IsStandard)
    (Q : ExactPairing X Y') (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ‖η_ X Y‖ ^ 2 = ‖η_ X Y'‖ * ‖ε_ X Y'‖ := by
  rw [norm_coevaluation_mul_norm_evaluation_eq P Q hX, sq,
    hP.norm_coevaluation_eq_norm_evaluation]

/-- Uniqueness of standard solutions up to unitary transport: for an object with scalar
endomorphisms, the comparison between the right duals of two standard solutions of the conjugate
equations is unitary. -/
theorem IsStandard.isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    {Q : ExactPairing X Y'} (hQ : Q.IsStandard)
    (hX : Function.Surjective (algebraMap ℂ (End X))) : IsUnitary (rightDualIso P Q).hom := by
  by_cases hzero : Limits.IsZero X
  · have hY := isZero_right_of_isZero_left (Y := Y) hzero
    have hY' := isZero_right_of_isZero_left (Y := Y') hzero
    exact (isUnitary_iff _).2 ⟨hY.eq_of_src _ _, hY'.eq_of_src _ _⟩
  have hQ0 : 0 < ‖η_ X Y'‖ ^ 2 := pow_pos (lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (Ne.symm (mt CStarCategory.norm_eq_zero.1 (coevaluation_ne_zero (Y := Y') hzero)))) 2
  -- The standard cups of `P` and `Q` have equal norms, and transport rescales by `‖T‖ ^ 2`.
  have hPQ : ‖η_ X Y‖ ^ 2 = ‖η_ X Y'‖ ^ 2 := by
    rw [hP.norm_coevaluation_sq_eq Q hX, ← hQ.norm_coevaluation_eq_norm_evaluation, ← sq]
  have hT : ‖(rightDualIso P Q).hom‖ ^ 2 = 1 := by
    have h := norm_coevaluation_sq_eq_norm_rightDualIso_hom_sq_mul P Q hX
    rw [hPQ] at h
    exact (mul_eq_right₀ hQ0.ne').1 h.symm
  have hT' : (‖(rightDualIso P Q).hom‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hT
  refine (isUnitary_iff _).2 ⟨?_, ?_⟩
  · rw [rightDualIso_hom_comp_dagger P Q hX, hT', one_smul]
  · rw [dagger_comp_rightDualIso_hom P Q hX, hT', one_smul]

/-- For an object with scalar endomorphisms, the standard solutions of the conjugate equations are
exactly the unitary transports of a given standard solution. -/
theorem IsStandard.isStandard_iff_isUnitary_rightDualIso_hom {P : ExactPairing X Y}
    (hP : P.IsStandard) (Q : ExactPairing X Y')
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    Q.IsStandard ↔ IsUnitary (rightDualIso P Q).hom :=
  ⟨fun hQ ↦ hP.isUnitary_rightDualIso_hom hQ hX, hP.of_isUnitary_rightDualIso_hom Q⟩

end Uniqueness

section Subobject

variable [DaggerMonoidalCategory C] {Z : C}

omit [MonoidalLinear ℂ C] in
/-- In a C*-tensor category, taking mates of endomorphisms with respect to a standard pairing
commutes with the dagger. No condition on the endomorphisms of the unit is needed. -/
theorem IsStandard.dagger_rightMate {P : ExactPairing X Y} (hP : P.IsStandard) (f : X ⟶ X) :
    dagger (rightMate P P f) = rightMate P P (dagger f) := by
  have key (g : X ⟶ X) (hg : g ≫ dagger g = dagger g ≫ g) :
      dagger (rightMate P P g) = rightMate P P (dagger g) :=
    (hP.dagger_rightMate_eq_iff (fun c d hc hd ↦ sub_eq_zero.1
      (CStarCategory.self_comp_dagger_eq_zero.1 (by simp [hc, hd]))) g).2 (by rw [hg])
  -- Apply this to the self-adjoint `f + f†` and the skew-adjoint `f - f†`, with sum `2 f`.
  have hadd (g h : X ⟶ X) : rightMate P P (g + h) = rightMate P P g + rightMate P P h :=
    rightDualHom_ext (X := X) (by simp [coevaluation_comp_rightMate P P])
  have hsub (g h : X ⟶ X) : rightMate P P (g - h) = rightMate P P g - rightMate P P h := by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  have h₁ := key (f + dagger f) (by simp [add_comm])
  have h₂ := key (f - dagger f) (by
    simp only [dagger_sub, dagger_dagger, Preadditive.sub_comp, Preadditive.comp_sub]
    abel)
  simp only [dagger_add, dagger_sub, dagger_dagger, hadd, hsub] at h₁ h₂
  have h₃ : (2 : ℂ) • dagger (rightMate P P f) = (2 : ℂ) • rightMate P P (dagger f) := by
    calc
      _ = (dagger (rightMate P P f) + dagger (rightMate P P (dagger f))) +
          (dagger (rightMate P P f) - dagger (rightMate P P (dagger f))) := by
        rw [two_smul]
        abel
      _ = _ := by
        rw [h₁, h₂, two_smul]
        abel
  exact smul_right_injective _ (two_ne_zero' ℂ) h₃

omit [MonoidalLinear ℂ C] in
/-- Subobjects inherit standard solutions: if `P` is a standard pairing of `X` with `Y` and
`v : Z ⟶ X` is an isometry, then the mate of the range projection of `v` is the range projection
of an isometry `w : W ⟶ Y`, and the compression of `P` along `v` and `w` is a standard pairing
of `Z` with `W`. -/
theorem IsStandard.exists_isStandard_ofRetract [HasUnitarySplittings C] {P : ExactPairing X Y}
    (hP : P.IsStandard) {v : Z ⟶ X} (hv : v ≫ dagger v = 𝟙 Z) :
    ∃ (W : C) (w : W ⟶ Y) (hw : w ≫ dagger w = 𝟙 W)
      (h : rightMate P P (dagger v ≫ v) = dagger w ≫ w),
      (P.ofRetract ⟨v, dagger v, hv⟩ ⟨w, dagger w, hw⟩ h).IsStandard := by
  obtain ⟨W, w, hw, h⟩ := HasUnitarySplittings.exists_isometry Y (rightMate P P (dagger v ≫ v))
    (by simp [hP.dagger_rightMate])
    (by rw [← comp_rightMate, Category.assoc, reassoc_of% hv])
  exact ⟨W, w, hw, h.symm, hP.ofRetract _ _ _ rfl rfl⟩

end Subobject

end CategoryTheory.ExactPairing
