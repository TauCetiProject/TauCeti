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
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Rigid.Simple

/-!
# Standard solutions of the conjugate equations in C*-categories

For an exact pairing of `X` with `Y`, the two cups are the coevaluation and the dagger of
the evaluation. When `X` and the unit have scalar endomorphisms, standardness is
equivalent to equality of the two cup norms. For any solution, a positive rescaling equalizes the
two cup norms, preserving their product; when `X` and the unit have scalar endomorphisms, this
rescaling is standard.

For any object `X`, with no condition on the endomorphisms of `X` or of the unit, taking mates of
endomorphisms of `X` with respect to a standard solution commutes with the dagger.

In a dagger monoidal C*-category, let `P` and `Q` be exact pairings of an object `X` with scalar
endomorphisms, with right duals `Y` and `Y'`. The comparison `T = rightDualIso P Q` then has
`T ≫ dagger T` and `dagger T ≫ T` equal to `‖T‖ ^ 2` times the identity. Transport along `T`
multiplies squared norms by `‖T‖ ^ 2` for coevaluation from `P` to `Q` and evaluation from `Q`
to `P`. Consequently:

* the product `‖η‖ * ‖ε‖` of the two cup norms is the same for every solution of the conjugate
  equations for `X`, and for a standard solution it is `‖η‖ ^ 2`, the intrinsic dimension of `X`.

For an arbitrary object `X` of a dagger monoidal C*-category, with no assumption on the
endomorphisms of `X` or of the unit:

* closing endomorphisms with standard solutions is a trace: for `f : X ⟶ Z` and `g : Z ⟶ X`, the
  closures of `f ≫ g` and `g ≫ f` with standard solutions for `X` and `Z` agree;
* standard solutions are unique up to unitary transport: the comparison between two standard
  solutions is unitary, and a solution is standard exactly when its comparison with a standard
  one is unitary.

For the trace property, moving `f` around the closure formed with the coevaluation turns `f ≫ g`
into `g ≫ t` for some arrow `t : X ⟶ Z`, and moving it around the closure formed with the evaluation
turns `g ≫ f` into `t ≫ g` for the same `t`. With `h = f - t`, the closures of `h ≫ dagger h` and
`dagger h ≫ h` then have sum zero. Both are positive, so `h = 0`. For uniqueness, the two closures
with the second solution are closures with the first one weighted by the mates of `T ≫ dagger T`
and of its inverse, where `T` is the comparison. The trace property makes these equal, so the
positive element `T ≫ dagger T` squares to the identity.

## Main declarations

* `CategoryTheory.ExactPairing.exists_isStandard_of_surjective`: over a unit with scalar
  endomorphisms, a dualizable object with scalar endomorphisms has a standard solution;
* `CategoryTheory.ExactPairing.IsStandard.dagger_rightMate`: mates of endomorphisms with respect to
  a standard pairing commute with the dagger;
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
* `CategoryTheory.ExactPairing.IsStandard.coevaluation_comp_whiskerRight_comp_dagger_comm`: the
  closure of endomorphisms with standard solutions is a trace;
* `CategoryTheory.ExactPairing.IsStandard.isUnitary_rightDualIso_hom`: uniqueness of standard
  solutions up to unitary transport;
* `CategoryTheory.ExactPairing.IsStandard.isStandard_iff_isUnitary_rightDualIso_hom`: the
  standard solutions are exactly the unitary transports of a given one.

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

/-- Every exact pairing admits a positive real rescaling whose coevaluation and evaluation have
equal norms. By `CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_rescale` the
rescaling keeps the product of the two norms. -/
theorem exists_pos_norm_coevaluation_eq_norm_evaluation_rescale (P : ExactPairing X Y) :
    ∃ (r : ℝ) (hr : 0 < r),
      ‖@coevaluation C _ _ X Y (P.rescale (Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne')))‖ =
        ‖@evaluation C _ _ X Y (P.rescale (Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne')))‖ := by
  by_cases hzero : Limits.IsZero X
  · refine ⟨1, one_pos, ?_⟩
    rw [rescale_coevaluation, rescale_evaluation, coevaluation_eq_zero_of_isZero_left hzero,
      evaluation_eq_zero_of_isZero_right (isZero_right_of_isZero_left hzero)]
    simp
  have hη : 0 < ‖η_ X Y‖ := lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (fun h ↦ coevaluation_ne_zero hzero (CStarCategory.norm_eq_zero.mp h.symm))
  have hε : 0 < ‖ε_ X Y‖ := lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (fun h ↦ evaluation_ne_zero hzero (CStarCategory.norm_eq_zero.mp h.symm))
  let r := Real.sqrt (‖ε_ X Y‖ / ‖η_ X Y‖)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hε hη)
  refine ⟨r, hr, ?_⟩
  have hr2 : r ^ 2 * ‖η_ X Y‖ = ‖ε_ X Y‖ := by
    rw [Real.sq_sqrt (div_nonneg hε.le hη.le), div_mul_cancel₀ _ hη.ne']
  simp only [rescale_coevaluation, rescale_evaluation, CStarCategory.norm_smul,
    Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  field_simp
  linarith

/-- An exact pairing on an object with scalar endomorphisms admits a positive real rescaling
which is standard, provided the tensor unit also has scalar endomorphisms. -/
theorem exists_pos_isStandard_rescale (P : ExactPairing X Y)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ∃ (r : ℝ) (hr : 0 < r),
      (P.rescale (Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne'))).IsStandard := by
  obtain ⟨r, hr, h⟩ := P.exists_pos_norm_coevaluation_eq_norm_evaluation_rescale
  exact ⟨r, hr, (_root_.CategoryTheory.ExactPairing.isStandard_iff_norm_eq _ hUnit hX).2 h⟩

/-- A dualizable object with scalar endomorphisms has a standard solution of the conjugate
equations, provided the tensor unit also has scalar endomorphisms. -/
theorem exists_isStandard_of_surjective [HasRightDual X]
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    ∃ (Y : C) (Q : ExactPairing X Y), Q.IsStandard :=
  let ⟨_, _, hQ⟩ := (HasRightDual.exact : ExactPairing X Xᘁ).exists_pos_isStandard_rescale hUnit hX
  ⟨_, _, hQ⟩

section Mate

variable [DaggerMonoidalCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- In a dagger monoidal C*-category, the mate of a normal endomorphism with respect to a standard
pairing commutes with the dagger. Additivity of the tensor product is not needed. -/
theorem IsStandard.dagger_rightMate_of_normal {P : ExactPairing X Y} (hP : P.IsStandard)
    {f : X ⟶ X} (hf : f ≫ dagger f = dagger f ≫ f) :
    dagger (rightMate P P f) = rightMate P P (dagger f) := by
  refine (hP.dagger_rightMate_eq_iff hP (fun c d hc hd ↦ ?_) f).2 (by rw [hf])
  exact sub_eq_zero.1 (CStarCategory.self_comp_dagger_eq_zero.1 (by simp [hc, hd]))

omit [MonoidalLinear ℂ C] in
/-- In a C*-tensor category, taking mates of endomorphisms with respect to a standard pairing
commutes with the dagger. No condition on the endomorphisms of the unit is needed. -/
theorem IsStandard.dagger_rightMate {P : ExactPairing X Y} (hP : P.IsStandard) (f : X ⟶ X) :
    dagger (rightMate P P f) = rightMate P P (dagger f) := by
  -- The self-adjoint `f + f†` and the skew-adjoint `f - f†` are normal, with sum `2 f`.
  have h₁ := hP.dagger_rightMate_of_normal (f := f + dagger f) (by simp [add_comm])
  have h₂ := hP.dagger_rightMate_of_normal (f := f - dagger f) (by
    simp only [dagger_sub, dagger_dagger, Preadditive.sub_comp, Preadditive.comp_sub]
    abel)
  simp only [dagger_add, dagger_sub, dagger_dagger, rightMate_add, rightMate_sub] at h₁ h₂
  have h₃ : (2 : ℂ) • dagger (rightMate P P f) = (2 : ℂ) • rightMate P P (dagger f) := by
    simpa only [two_smul, add_add_sub_cancel] using congrArg₂ (· + ·) h₁ h₂
  exact smul_right_injective _ (two_ne_zero' ℂ) h₃

end Mate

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

omit [MonoidalLinear ℂ C] in
/-- For any solutions of the conjugate equations for `X` and `Z`, if the closures of `h ≫ dagger h`
and `dagger h ≫ h` sum to zero, then `h = 0`. -/
private theorem eq_zero_of_closure_add_closure_eq_zero {Z W : C} [ExactPairing X Y]
    [ExactPairing Z W] {h : X ⟶ Z}
    (hh : η_ X Y ≫ (h ≫ dagger h) ▷ Y ≫ dagger (η_ X Y) +
      η_ Z W ≫ (dagger h ≫ h) ▷ W ≫ dagger (η_ Z W) = 0) : h = 0 := by
  have key : η_ X Y ≫ (h ≫ dagger h) ▷ Y ≫ dagger (η_ X Y) =
      (η_ X Y ≫ h ▷ Y) ≫ dagger (η_ X Y ≫ h ▷ Y) := by simp
  have key' : η_ Z W ≫ (dagger h ≫ h) ▷ W ≫ dagger (η_ Z W) =
      (η_ Z W ≫ dagger h ▷ W) ≫ dagger (η_ Z W ≫ dagger h ▷ W) := by simp
  rw [key, key'] at hh
  have hsum : End.of ((η_ X Y ≫ h ▷ Y) ≫ dagger (η_ X Y ≫ h ▷ Y)) +
      End.of ((η_ Z W ≫ dagger h ▷ W) ≫ dagger (η_ Z W ≫ dagger h ▷ W)) = 0 :=
    End.ext (by simpa only [End.add_asHom, End.zero_asHom] using hh)
  have h0 := ((add_eq_zero_iff_of_nonneg_left (End.self_comp_dagger_nonneg _)
    (End.self_comp_dagger_nonneg _)).1 hsum).1
  have h1 : (η_ X Y ≫ h ▷ Y) ≫ dagger (η_ X Y ≫ h ▷ Y) = 0 := by
    simpa only [End.zero_asHom] using congrArg End.asHom h0
  refine leftHom_ext (Y := Y) ?_
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  exact CStarCategory.self_comp_dagger_eq_zero.1 h1

omit [MonoidalLinear ℂ C] in
/-- **Closing with standard solutions is a trace.** In a C*-category, for `f : X ⟶ Z` and
`g : Z ⟶ X`, closing `f ≫ g` with a standard solution of the conjugate equations for `X` and
closing `g ≫ f` with a standard solution for `Z` give the same endomorphism of the unit. Neither the
unit nor the objects need have scalar endomorphisms. -/
@[reassoc]
theorem IsStandard.coevaluation_comp_whiskerRight_comp_dagger_comm {Z W : C}
    {P : ExactPairing X Y} {Q : ExactPairing Z W} (hP : P.IsStandard) (hQ : Q.IsStandard)
    (f : X ⟶ Z) (g : Z ⟶ X) :
    η_ X Y ≫ (f ≫ g) ▷ Y ≫ dagger (η_ X Y) = η_ Z W ≫ (g ≫ f) ▷ W ≫ dagger (η_ Z W) := by
  obtain ⟨t, ht₁, ht₂⟩ := hP.exists_forall_coevaluation_comp_whiskerRight_eq hQ f
  -- With `h = f - t`, the closures of `h ≫ dagger h` and `dagger h ≫ h` have sum zero.
  suffices f - t = 0 by rw [ht₁, ← sub_eq_zero.1 this]
  refine eq_zero_of_closure_add_closure_eq_zero (Y := Y) (W := W) ?_
  have hsub {A B : C} [ExactPairing A B] (a b : A ⟶ A) :
      η_ A B ≫ (a - b) ▷ B ≫ dagger (η_ A B) =
        η_ A B ≫ a ▷ B ≫ dagger (η_ A B) - η_ A B ≫ b ▷ B ≫ dagger (η_ A B) := by
    simp [sub_whiskerRight]
  generalize dagger (f - t) = k
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, hsub, ht₁ k, ht₂ k]
  abel

omit [MonoidalLinear ℂ C] in
/-- **Uniqueness of standard solutions up to unitary transport.** The comparison between the right
duals of two standard solutions of the conjugate equations for the same object of a C*-category
is unitary. Neither the unit nor the object need have scalar endomorphisms. -/
theorem IsStandard.isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    {Q : ExactPairing X Y'} (hQ : Q.IsStandard) : IsUnitary (rightDualIso P Q).hom := by
  have hη := coevaluation_comp_whiskerRight_comp_dagger_eq_rightDualIso P Q
  have hε := dagger_evaluation_comp_whiskerLeft_comp_evaluation_eq_rightDualIso P Q
  generalize rightDualIso P Q = T at hη hε ⊢
  -- `a` and `b` are the endomorphisms of `X` whose mates are `T T†` and its inverse.
  obtain ⟨a, ha⟩ : ∃ a : X ⟶ X, rightMate P P a = T.hom ≫ dagger T.hom :=
    ⟨leftMate P P _, rightMate_leftMate P P _⟩
  obtain ⟨b, hb⟩ : ∃ b : X ⟶ X, rightMate P P b = dagger T.inv ≫ T.inv :=
    ⟨leftMate P P _, rightMate_leftMate P P _⟩
  -- The two closures with `Q` are closures with `P` weighted by `a` and by `b`.
  have h₁ (f : X ⟶ X) : η_ X Y' ≫ f ▷ Y' ≫ dagger (η_ X Y') =
      η_ X Y ≫ (a ≫ f) ▷ Y ≫ dagger (η_ X Y) := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← coevaluation_comp_rightMate_assoc P P a, ha, whisker_exchange_assoc, hη]
  have h₂ (f : X ⟶ X) : dagger (ε_ X Y') ≫ Y' ◁ f ≫ ε_ X Y' =
      η_ X Y ≫ (f ≫ b) ▷ Y ≫ dagger (η_ X Y) := by
    simp only [P.isStandard_iff.1 hP, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← rightMate_comp_evaluation P P b, hb, hε]
  -- Since the closure with `P` is a faithful trace, `a = b`.
  have hclosure (f : X ⟶ X) : η_ X Y ≫ (a ≫ f) ▷ Y ≫ dagger (η_ X Y) =
      η_ X Y ≫ (b ≫ f) ▷ Y ≫ dagger (η_ X Y) :=
    calc
      _ = η_ X Y' ≫ f ▷ Y' ≫ dagger (η_ X Y') := (h₁ f).symm
      _ = dagger (ε_ X Y') ≫ Y' ◁ f ≫ ε_ X Y' := Q.isStandard_iff.1 hQ f
      _ = η_ X Y ≫ (f ≫ b) ▷ Y ≫ dagger (η_ X Y) := h₂ f
      _ = _ := hP.coevaluation_comp_whiskerRight_comp_dagger_comm hP f b
  have hab : a = b := by
    refine sub_eq_zero.1 (eq_zero_of_closure_add_closure_eq_zero (Y := Y) (W := Y) ?_)
    have h₃ (f : X ⟶ X) : η_ X Y ≫ ((a - b) ≫ f) ▷ Y ≫ dagger (η_ X Y) = 0 := by
      simp only [Preadditive.sub_comp, sub_whiskerRight, Preadditive.comp_sub, sub_eq_zero]
      exact hclosure f
    rw [hP.coevaluation_comp_whiskerRight_comp_dagger_comm hP (dagger (a - b)), h₃, add_zero]
  -- Hence the positive element `T T†` is its own inverse, so it is the identity.
  have hT : T.hom ≫ dagger T.hom = dagger T.inv ≫ T.inv := by rw [← ha, ← hb, hab]
  have hinv : (T.hom ≫ dagger T.hom) ≫ T.hom ≫ dagger T.hom = 𝟙 Y :=
    calc
      _ = (dagger T.inv ≫ T.inv) ≫ T.hom ≫ dagger T.hom := congrArg (· ≫ T.hom ≫ dagger T.hom) hT
      _ = 𝟙 Y := by simp [← dagger_comp]
  have hsq : End.of (T.hom ≫ dagger T.hom) * End.of (T.hom ≫ dagger T.hom) = 1 :=
    End.ext (by simpa only [End.mul_asHom, End.one_asHom] using hinv)
  have hone : T.hom ≫ dagger T.hom = 𝟙 Y := by
    simpa only [End.one_asHom] using congrArg End.asHom
      (((CFC.sqrt_eq_iff _ _ zero_le_one (End.self_comp_dagger_nonneg _)).2 hsq).symm.trans
        CFC.sqrt_one)
  refine (isUnitary_iff _).2 ⟨hone, ?_⟩
  rw [← cancel_epi T.hom, reassoc_of% hone, Category.comp_id]

omit [MonoidalLinear ℂ C] in
/-- The standard solutions of the conjugate equations for an object of a C*-category are exactly
the unitary transports of a given standard solution. -/
theorem IsStandard.isStandard_iff_isUnitary_rightDualIso_hom {P : ExactPairing X Y}
    (hP : P.IsStandard) (Q : ExactPairing X Y') :
    Q.IsStandard ↔ IsUnitary (rightDualIso P Q).hom :=
  ⟨fun hQ ↦ hP.isUnitary_rightDualIso_hom hQ, hP.of_isUnitary_rightDualIso_hom Q⟩

end Uniqueness

end CategoryTheory.ExactPairing
