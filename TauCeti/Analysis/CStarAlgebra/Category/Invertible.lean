/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Invertible objects of C*-tensor categories have intrinsic dimension one

Let `C` be a C*-tensor category whose tensor unit has scalar endomorphisms. A nonzero object `X`
has intrinsic dimension `1` exactly when it is invertible, that is when it has a tensor inverse
(`TauCeti.intrinsicDimension_eq_one_iff_isInvertible`). In fact intrinsic dimension never lies
strictly between `1` and `√2`: a nonzero object with a right dual and intrinsic dimension less
than `√2` is already invertible (`TauCeti.isInvertible_of_intrinsicDimension_lt_sqrt_two`). This is
consistent with Jones's index theorem, by which the intrinsic dimensions below `2` are the numbers
`2 cos (π / n)` for `n ≥ 3`, the first two being `1` and `√2`; the argument here is direct and
does not use it.

These results are stated for solutions of the conjugate equations, that is exact pairings, so
they also say that a solution with norm product less than `√2` consists of isomorphisms, and that
a solution with invertible coevaluation has norm product `1`.

## Implementation notes

Both directions rest on one estimate for an exact pairing of `X` with `Y`, with coevaluation `η`
and evaluation `ε`. Write `a = ‖η‖ ^ 2`, so that `η ≫ dagger η = a • 𝟙` over a scalar unit, and
let `Q = 𝟙 - a⁻¹ • (dagger η ≫ η)` be the projection of `X ⊗ Y` onto the complement of the range of
`η`. Closing the strand `Y` of `Q` with `ε` and its adjoint gives `‖ε‖ ^ 2 - a⁻¹` times the
identity of `X`, because the zigzag identity closes `dagger η ≫ η` to the identity. Since `Q`
is recovered from this closure by the dagger pairing of `Y` with `X`, its norm satisfies
`‖Q‖ ^ 2 ≤ ‖η‖ ^ 2 ‖ε‖ ^ 2 - 1`. A projection has norm `0` or `1`, so `Q = 0` as soon as
`‖η‖ ‖ε‖ < √2`; then `η` is a multiple of a unitary isomorphism `𝟙_ C ≅ X ⊗ Y`, and applying the
same argument to the dagger pairing makes `ε` an isomorphism too. Conversely, if `η` is an
isomorphism then `Q = 0`, and the closure computation forces `‖η‖ ‖ε‖ = 1`.

## Main results

* `CategoryTheory.ExactPairing.isIso_coevaluation_of_lt_sqrt_two`,
  `CategoryTheory.ExactPairing.isIso_evaluation_of_lt_sqrt_two`: a solution of
  the conjugate equations with norm product less than `√2` consists of isomorphisms.
* `CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_of_isIso`: if the
  coevaluation is an isomorphism, the norm product is `1`.
* `TauCeti.isInvertible_of_intrinsicDimension_lt_sqrt_two`: intrinsic dimension less than `√2`
  forces invertibility.
* `CategoryTheory.MonoidalCategory.IsInvertible.intrinsicDimension_eq_one`: invertible nonzero
  objects have intrinsic dimension `1`.
* `TauCeti.intrinsicDimension_eq_one_iff_isInvertible`: the characterization.
* `TauCeti.intrinsicDimension_lt_sqrt_two_iff`: no intrinsic dimension lies strictly between `1`
  and `√2`.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013), §2.7, Definition 2.7.1 and the
  remark following it.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C]
  {X Y : C}

/-- The projection of `X ⊗ Y` onto the complement of the range of the coevaluation. -/
private noncomputable def defect (_P : ExactPairing X Y) : X ⊗ Y ⟶ X ⊗ Y :=
  𝟙 (X ⊗ Y) - (((‖η_ X Y‖ ^ 2)⁻¹ : ℝ) : ℂ) • (dagger (η_ X Y) ≫ η_ X Y)

/-- The strand `Y` of the defect, opened with the adjoint of the evaluation. -/
private noncomputable def openDefect (P : ExactPairing X Y) : X ⟶ (X ⊗ Y) ⊗ X :=
  (ρ_ X).inv ≫ X ◁ dagger (ε_ X Y) ≫ (α_ X Y X).inv ≫ P.defect ▷ X

omit [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
private theorem dagger_defect (P : ExactPairing X Y) : dagger P.defect = P.defect := by
  simp [defect, Complex.conj_ofReal]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- The defect is idempotent. -/
private theorem defect_comp_defect (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) :
    P.defect ≫ P.defect = P.defect := by
  have ha : ‖η_ X Y‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mt CStarCategory.norm_eq_zero.1 (coevaluation_ne_zero hX))
  have hη := CStarCategory.self_comp_dagger_eq_norm_sq_smul_id (η_ X Y) hC
  have hT : (dagger (η_ X Y) ≫ η_ X Y) ≫ dagger (η_ X Y) ≫ η_ X Y =
      ((‖η_ X Y‖ ^ 2 : ℝ) : ℂ) • (dagger (η_ X Y) ≫ η_ X Y) := by
    rw [Category.assoc, reassoc_of% hη]
    simp
  simp only [defect, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Linear.smul_comp, Linear.comp_smul]
  rw [hT, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one, one_smul,
    sub_self, smul_zero, sub_zero]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- The defect is a projection, so its norm is `0` or `1`. -/
private theorem defect_eq_zero_of_norm_lt_one (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X)
    (h : ‖P.defect‖ < 1) : P.defect = 0 := by
  have hn : ‖P.defect‖ ^ 2 = ‖P.defect‖ := by
    rw [← CStarCategory.norm_dagger_comp_self, dagger_defect, defect_comp_defect P hC hX]
  have h0 : ‖P.defect‖ = 0 := by
    nlinarith [CStarCategory.norm_nonneg P.defect]
  exact CStarCategory.norm_eq_zero.1 h0

omit [Preadditive C] [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Opening the strand `Y` of `dagger η ≫ η` and closing it again gives the identity of `X`, by
the zigzag identity and its adjoint. -/
private theorem closure_dagger_coevaluation_comp_coevaluation (P : ExactPairing X Y) :
    (ρ_ X).inv ≫ X ◁ dagger (ε_ X Y) ≫ (α_ X Y X).inv ≫
        (dagger (η_ X Y) ≫ η_ X Y) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
  have h := congrArg dagger (ExactPairing.evaluation_coevaluation X Y)
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_leftUnitor_hom, dagger_rightUnitor_inv, Category.assoc] at h
  rw [comp_whiskerRight, Category.assoc, reassoc_of% h,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- The closure of the defect: `‖ε‖ ^ 2 - ‖η‖⁻²` times the identity of `X`. -/
private theorem openDefect_comp_dagger (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) :
    P.openDefect ≫ dagger P.openDefect =
      (((‖ε_ X Y‖ ^ 2 - (‖η_ X Y‖ ^ 2)⁻¹ : ℝ)) : ℂ) • 𝟙 X := by
  have hε := CStarCategory.dagger_comp_self_eq_norm_sq_smul_id (ε_ X Y) hC
  have hQ : P.defect ▷ X ≫ dagger P.defect ▷ X = P.defect ▷ X := by
    rw [← comp_whiskerRight, dagger_defect, defect_comp_defect P hC hX]
  have h1 : (ρ_ X).inv ≫ X ◁ dagger (ε_ X Y) ≫ (α_ X Y X).inv ≫ (α_ X Y X).hom ≫
      X ◁ ε_ X Y ≫ (ρ_ X).hom = (((‖ε_ X Y‖ ^ 2 : ℝ)) : ℂ) • 𝟙 X := by
    simp [← whiskerLeft_comp_assoc, hε]
  calc P.openDefect ≫ dagger P.openDefect
      = (ρ_ X).inv ≫ X ◁ dagger (ε_ X Y) ≫ (α_ X Y X).inv ≫ P.defect ▷ X ≫
          (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom := by
        simp [openDefect, reassoc_of% hQ]
    _ = _ := by
        simp only [defect, sub_eq_add_neg, ← neg_smul, MonoidalPreadditive.add_whiskerRight,
          MonoidalLinear.smul_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
          Linear.smul_comp, Linear.comp_smul, id_whiskerRight, Category.id_comp,
          closure_dagger_coevaluation_comp_coevaluation, h1]
        push_cast
        module

/-- The squared norm of the opened defect. -/
private theorem norm_openDefect_sq (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) :
    ‖P.openDefect‖ ^ 2 = |‖ε_ X Y‖ ^ 2 - (‖η_ X Y‖ ^ 2)⁻¹| := by
  rw [← CStarCategory.norm_self_comp_dagger, openDefect_comp_dagger P hC hX,
    CStarCategory.norm_smul, CStarCategory.norm_id hX, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The defect is recovered from its opened strand through the dagger pairing of `Y` with `X`,
so its norm is at most `‖η‖` times that of the opened strand. -/
private theorem norm_defect_le (P : ExactPairing X Y) :
    ‖P.defect‖ ≤ ‖P.openDefect‖ * ‖η_ X Y‖ := by
  have h := (@tensorRightHomEquiv C _ _ X Y X (X ⊗ Y) P.dagger).symm_apply_apply P.defect
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dagger_coevaluation,
    dagger_evaluation] at h
  rw [← h, ← openDefect, ← Category.assoc]
  refine (CStarCategory.norm_comp_le _ _).trans ?_
  rw [(isUnitary_associator _ _ _).norm_comp_right, (isUnitary_rightUnitor _).norm_comp_right]
  refine mul_le_mul (CStarCategory.norm_whiskerRight_le _ _) ?_ (CStarCategory.norm_nonneg _)
    (CStarCategory.norm_nonneg _)
  exact (CStarCategory.norm_whiskerLeft_le _ _).trans (CStarCategory.norm_dagger _).le

omit [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- The defect vanishes exactly when `dagger η ≫ η` is `‖η‖ ^ 2` times the identity. -/
private theorem defect_eq_zero_iff (P : ExactPairing X Y) :
    P.defect = 0 ↔ (((‖η_ X Y‖ ^ 2)⁻¹ : ℝ) : ℂ) • (dagger (η_ X Y) ≫ η_ X Y) = 𝟙 (X ⊗ Y) := by
  rw [defect, sub_eq_zero, eq_comm]

/-- **A solution of the conjugate equations with norm product less than `√2` has invertible
coevaluation.** Over a scalar unit, if an exact pairing of a nonzero object `X` with `Y` has
`‖η‖ ‖ε‖ < √2`, then `η : 𝟙_ C ⟶ X ⊗ Y` is an isomorphism, with inverse `‖η‖⁻² • dagger η`. -/
theorem isIso_coevaluation_of_lt_sqrt_two (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X)
    (h : ‖η_ X Y‖ * ‖ε_ X Y‖ < √2) : IsIso (η_ X Y) := by
  have hη0 : 0 < ‖η_ X Y‖ := lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (Ne.symm (mt CStarCategory.norm_eq_zero.1 (coevaluation_ne_zero hX)))
  have h1 := CStarCategory.one_le_norm_coevaluation_mul_norm_evaluation (Y := Y) hX
  have h2 : (‖η_ X Y‖ * ‖ε_ X Y‖) ^ 2 < 2 :=
    (Real.lt_sqrt (by positivity)).1 h
  -- The closure of the defect is a nonnegative multiple of the identity.
  have hkey : (‖ε_ X Y‖ ^ 2 - (‖η_ X Y‖ ^ 2)⁻¹) * ‖η_ X Y‖ ^ 2 =
      (‖η_ X Y‖ * ‖ε_ X Y‖) ^ 2 - 1 := by
    field_simp
  have hnn : 0 ≤ ‖ε_ X Y‖ ^ 2 - (‖η_ X Y‖ ^ 2)⁻¹ := by
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hη0 2)]
  have hd : ‖P.defect‖ ^ 2 < 1 := by
    calc ‖P.defect‖ ^ 2 ≤ (‖P.openDefect‖ * ‖η_ X Y‖) ^ 2 :=
          pow_le_pow_left₀ (CStarCategory.norm_nonneg _) (norm_defect_le P) 2
      _ = (‖η_ X Y‖ * ‖ε_ X Y‖) ^ 2 - 1 := by
          rw [mul_pow, norm_openDefect_sq P hC hX, abs_of_nonneg hnn, hkey]
      _ < 1 := by linarith
  have hdef : P.defect = 0 := defect_eq_zero_of_norm_lt_one P hC hX (by
    nlinarith [CStarCategory.norm_nonneg P.defect])
  have hη := CStarCategory.self_comp_dagger_eq_norm_sq_smul_id (η_ X Y) hC
  refine ⟨(((‖η_ X Y‖ ^ 2)⁻¹ : ℝ) : ℂ) • dagger (η_ X Y), ?_, ?_⟩
  · rw [Linear.comp_smul, hη, smul_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hη0.ne')), one_smul]
  · rw [Linear.smul_comp]
    exact (defect_eq_zero_iff P).1 hdef

/-- **A solution of the conjugate equations with norm product less than `√2` has invertible
evaluation.** Over a scalar unit, if an exact pairing of a nonzero object `X` with `Y` has
`‖η‖ ‖ε‖ < √2`, then `ε : Y ⊗ X ⟶ 𝟙_ C` is an isomorphism. -/
theorem isIso_evaluation_of_lt_sqrt_two (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X)
    (h : ‖η_ X Y‖ * ‖ε_ X Y‖ < √2) : IsIso (ε_ X Y) := by
  have hY : ¬IsZero Y := fun hY ↦ hX (isZero_left_of_isZero_right hY)
  have := P.dagger.isIso_coevaluation_of_lt_sqrt_two hC hY (by
    simpa [mul_comm] using h)
  simpa using this

/-- **A solution of the conjugate equations with invertible coevaluation has norm product `1`.**
Over a scalar unit, if the coevaluation of an exact pairing of a nonzero object `X` with `Y` is an
isomorphism, then `‖η‖ ‖ε‖ = 1`. -/
theorem norm_coevaluation_mul_norm_evaluation_of_isIso (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X)
    [IsIso (η_ X Y)] : ‖η_ X Y‖ * ‖ε_ X Y‖ = 1 := by
  have hη0 : 0 < ‖η_ X Y‖ := lt_of_le_of_ne (CStarCategory.norm_nonneg _)
    (Ne.symm (mt CStarCategory.norm_eq_zero.1 (coevaluation_ne_zero hX)))
  have hη := CStarCategory.self_comp_dagger_eq_norm_sq_smul_id (η_ X Y) hC
  -- Cancelling `η` from `η ≫ dagger η ≫ η = ‖η‖ ^ 2 • η` shows that the defect vanishes.
  have hT : dagger (η_ X Y) ≫ η_ X Y = ((‖η_ X Y‖ ^ 2 : ℝ) : ℂ) • 𝟙 (X ⊗ Y) := by
    apply (cancel_epi (η_ X Y)).1
    rw [reassoc_of% hη]
    simp
  have hdef : P.defect = 0 := by
    rw [defect_eq_zero_iff P, hT, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos hη0 2).ne', Complex.ofReal_one, one_smul]
  have hopen : P.openDefect = 0 := by simp [openDefect, hdef]
  have h0 := norm_openDefect_sq P hC hX
  rw [hopen, CStarCategory.norm_zero, zero_pow two_ne_zero, eq_comm, abs_eq_zero,
    sub_eq_zero] at h0
  have h2 : (‖η_ X Y‖ * ‖ε_ X Y‖) ^ 2 = 1 := by
    rw [mul_pow, h0]
    field_simp
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (CStarCategory.norm_nonneg _)
    (CStarCategory.norm_nonneg _)) two_ne_zero).1 h2

end CategoryTheory.ExactPairing

section IntrinsicDimension

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C]
  {X : C}

/-- **An object of intrinsic dimension less than `√2` is invertible.** Over a scalar unit, a
nonzero object with a right dual whose intrinsic dimension is less than `√2` has a tensor
inverse. -/
theorem TauCeti.isInvertible_of_intrinsicDimension_lt_sqrt_two
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) [HasRightDual X] (hX : ¬IsZero X)
    (h : intrinsicDimension X < √2) : IsInvertible X := by
  obtain ⟨Y, P, hP⟩ := exists_norm_coevaluation_mul_norm_evaluation_lt h
  have := P.isIso_coevaluation_of_lt_sqrt_two hC hX hP
  have := P.isIso_evaluation_of_lt_sqrt_two hC hX hP
  exact .of_tensorIso (asIso (η_ X Y)).symm (asIso (ε_ X Y))

/-- **An invertible object has intrinsic dimension `1`.** Over a scalar unit, every nonzero
invertible object has intrinsic dimension `1`. -/
theorem CategoryTheory.MonoidalCategory.IsInvertible.intrinsicDimension_eq_one
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) [IsInvertible X] :
    intrinsicDimension X = 1 := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  let P := exactPairingOfIso e₁ e₂
  let : HasRightDual X := ⟨Y⟩
  have : IsIso (η_ X Y) := by
    rw [exactPairingOfIso_coevaluation]
    infer_instance
  refine le_antisymm ?_ (one_le_intrinsicDimension hX)
  exact P.intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation.trans_eq
    (P.norm_coevaluation_mul_norm_evaluation_of_isIso hC hX)

/-- **Intrinsic dimension one characterizes invertible objects.** Over a scalar unit, a nonzero
object has intrinsic dimension `1` exactly when it is invertible. An object of intrinsic
dimension `1` has a right dual, since an object without one has intrinsic dimension `0`. -/
theorem TauCeti.intrinsicDimension_eq_one_iff_isInvertible
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) :
    intrinsicDimension X = 1 ↔ IsInvertible X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsInvertible.intrinsicDimension_eq_one hC hX⟩
  obtain ⟨Y, ⟨P⟩⟩ : ∃ Y, Nonempty (ExactPairing X Y) := by
    by_contra! hne
    have := intrinsicDimension_eq_zero_of_forall_isEmpty (X := X) hne
    linarith
  let : HasRightDual X := ⟨Y⟩
  exact isInvertible_of_intrinsicDimension_lt_sqrt_two hC hX (h ▸ Real.one_lt_sqrt_two)

/-- **No intrinsic dimension lies strictly between `1` and `√2`.** Over a scalar unit, a nonzero
object with a right dual has intrinsic dimension less than `√2` exactly when its intrinsic
dimension is `1`. -/
theorem TauCeti.intrinsicDimension_lt_sqrt_two_iff
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) [HasRightDual X] (hX : ¬IsZero X) :
    intrinsicDimension X < √2 ↔ intrinsicDimension X = 1 :=
  ⟨fun h ↦ have := isInvertible_of_intrinsicDimension_lt_sqrt_two hC hX h
      IsInvertible.intrinsicDimension_eq_one hC hX,
    fun h ↦ h ▸ Real.one_lt_sqrt_two⟩

end IntrinsicDimension
