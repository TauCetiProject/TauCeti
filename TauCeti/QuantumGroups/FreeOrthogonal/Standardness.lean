/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.FreeOrthogonal.Cup
public import TauCeti.CategoryTheory.Dagger.Standard

/-! # Standardness of the compact fundamental signed pairing

The compact fundamental matrix supplies a negative signed cup on ℂ². Its actual
finite-dimensional Hilbert pairing is standard exactly at the undeformed parameter q = 1.
The two closures of a coordinate projection distinguish every other positive parameter.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct TauCeti

namespace Matrix

private theorem compactFundamental_conjugate_square (q : ℝ) (hq : 0 < q) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    F * F.map star = ((-1 : ℝ) : ℂ) • 1 := by
  have hs : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Complex.conj_ofReal, hs]

private theorem cup_closure_values (F : Matrix (Fin 2) (Fin 2) ℂ)
    (f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    let E := EuclideanSpace ℂ (Fin 2)
    let X : FDHilbertCat.{0, 0} ℂ := FDHilbertCat.of ℂ E
    let g : X ⟶ X := ObjectProperty.homMk f
    (InducedCategory.Hom.hom (F.cup ≫ g ▷ X ≫ dagger F.cup) : ℂ →L[ℂ] ℂ) (1 : ℂ) =
      inner ℂ F.cupVector (TensorProduct.map f.toLinearMap LinearMap.id F.cupVector) ∧
    (InducedCategory.Hom.hom (F.cup ≫ X ◁ g ≫ dagger F.cup) : ℂ →L[ℂ] ℂ) (1 : ℂ) =
      inner ℂ F.cupVector (TensorProduct.map LinearMap.id f.toLinearMap F.cupVector) := by
  dsimp only
  constructor
  · simp only [ObjectProperty.FullSubcategory.comp_hom, FDHilbertCat.whiskerRight_hom,
      Matrix.cup_hom, Matrix.dagger_cup_hom, HilbertCat.hom_eq,
      HilbertCat.comp_eq_comp, ContinuousLinearMap.comp_apply, ObjectProperty.homMk_hom]
    change (innerSL ℂ F.cupVector) ((f.rTensor (EuclideanSpace ℂ (Fin 2)))
        ((ContinuousLinearMap.toSpanSingleton ℂ F.cupVector) (1 : ℂ))) = _
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    simp only [ContinuousLinearMap.rTensor_apply, LinearMap.rTensor]
    change inner ℂ F.cupVector _ = inner ℂ F.cupVector _
    rfl
  · simp only [ObjectProperty.FullSubcategory.comp_hom, FDHilbertCat.whiskerLeft_hom,
      Matrix.cup_hom, Matrix.dagger_cup_hom, HilbertCat.hom_eq,
      HilbertCat.comp_eq_comp, ContinuousLinearMap.comp_apply, ObjectProperty.homMk_hom]
    change (innerSL ℂ F.cupVector) ((f.lTensor (EuclideanSpace ℂ (Fin 2)))
        ((ContinuousLinearMap.toSpanSingleton ℂ F.cupVector) (1 : ℂ))) = _
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    simp only [ContinuousLinearMap.lTensor_apply, LinearMap.lTensor]
    change inner ℂ F.cupVector _ = inner ℂ F.cupVector _
    rfl

/-- The concrete compact fundamental cup has negative zigzag sign on its existing
finite-dimensional Hilbert object. -/
theorem compactFundamental_signedCup (q : ℝ) (hq : 0 < q) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    IsSignedCup (C := FDHilbertCat.{0, 0} ℂ)
      (X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) (-1 : ℤˣ) F.cup := by
  let F : Matrix (Fin 2) (Fin 2) ℂ :=
    !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
  let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
  have hF : F * F.map star = ((-1 : ℝ) : ℂ) • 1 :=
    compactFundamental_conjugate_square q hq
  have hSigned : IsSignedCup (C := FDHilbertCat.{0, 0} ℂ) (X := X) (-1 : ℤˣ)
      ((((Real.sqrt |(-1 : ℝ)|)⁻¹ : ℝ) : ℂ) •
        (F.cup : 𝟙_ (FDHilbertCat.{0, 0} ℂ) ⟶ X ⊗ X)) :=
    Matrix.isSignedCup_smul_cup (𝕜 := ℂ) (n := Fin 2) F (c := (-1 : ℝ)) hF
      (by norm_num) (s := (-1 : ℤˣ)) (by norm_num)
  simpa only [abs_neg, abs_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
    using hSigned

/-- At a nonpositive parameter the actual compact fundamental matrix and cup vanish. -/
private theorem compactFundamental_nonpositive_zero (q : ℝ) (hq : q ≤ 0) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    F = 0 ∧ F.cup = 0 := by
  dsimp only
  have hs : Real.sqrt q = 0 := Real.sqrt_eq_zero_of_nonpos hq
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hs]
  · have hz (i : Fin 2) : (EuclideanSpace.single i (0 : ℂ) :
        EuclideanSpace ℂ (Fin 2)) = 0 := (PiLp.single_eq_zero_iff 2 i).2 rfl
    ext1
    simp [cup_hom, cupVector_def, hs, hz]


private theorem compactFundamental_left_trace (q : ℝ) (hq : 0 ≤ q) :
    let E := EuclideanSpace ℂ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let π := (ContinuousLinearMap.toSpanSingleton ℂ e₀).comp (innerSL ℂ e₀)
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    inner ℂ F.cupVector (TensorProduct.map π.toLinearMap LinearMap.id F.cupVector) =
      (q : ℂ)⁻¹ := by
  by_cases hq0 : q = 0
  · subst q
    dsimp only
    rw [(compactFundamental_nonpositive_zero 0 (by norm_num)).1]
    have hn : ‖(0 : Matrix (Fin 2) (Fin 2) ℂ).cupVector‖ ^ 2 = 0 := by
      simp [norm_cupVector_sq]
    have hz : (0 : Matrix (Fin 2) (Fin 2) ℂ).cupVector = 0 := by
      simpa only [sq_eq_zero_iff, norm_eq_zero] using hn
    rw [hz]
    simp
  · have hp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hs : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
      exact_mod_cast Real.sq_sqrt hq
    dsimp only
    simp only [Matrix.cupVector_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_toSpanSingleton,
      ContinuousLinearMap.toLinearMap_innerSL_apply, map_add,
      map_tmul, LinearMap.coe_comp, coe_innerₛₗ_apply,
      EuclideanSpace.inner_single_left, map_one, one_mul,
      Function.comp_apply, PiLp.single_eq_same, LinearMap.toSpanSingleton_apply,
      LinearMap.id_coe, id_eq, zero_tmul,
      zero_add, ne_eq, zero_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, add_zero,
      inner_add_left, inner_tmul, map_zero,
      PiLp.smul_apply, smul_eq_mul, mul_one,
      zero_mul, EuclideanSpace.inner_single_right, one_ne_zero,
      mul_zero, map_inv₀, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, PiLp.norm_single, norm_one,
      one_pow, map_neg]
    field_simp [hs]
    linear_combination -hsq

private theorem compactFundamental_right_trace (q : ℝ) (hq : 0 ≤ q) :
    let E := EuclideanSpace ℂ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let π := (ContinuousLinearMap.toSpanSingleton ℂ e₀).comp (innerSL ℂ e₀)
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    inner ℂ F.cupVector (TensorProduct.map LinearMap.id π.toLinearMap F.cupVector) =
      (q : ℂ) := by
  have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq
  dsimp only
  simp only [Matrix.cupVector_def, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_toSpanSingleton,
    ContinuousLinearMap.toLinearMap_innerSL_apply, map_add,
    map_tmul, LinearMap.id_coe, id_eq,
    LinearMap.coe_comp, coe_innerₛₗ_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul, Function.comp_apply,
    PiLp.single_eq_same, LinearMap.toSpanSingleton_apply, one_smul,
    ne_eq, zero_ne_one, not_false_eq_true,
    PiLp.single_eq_of_ne, tmul_zero,
    add_zero, inner_add_right, inner_add_left,
    inner_self_eq_norm_sq_to_K, norm_tmul, PiLp.norm_single,
    norm_zero, norm_one, mul_one,
    Complex.coe_algebraMap, OfNat.ofNat_ne_zero, zero_pow,
    inner_tmul, EuclideanSpace.inner_single_right, map_inv₀,
    Complex.conj_ofReal, zero_mul, map_zero,
    mul_zero, one_pow, one_ne_zero,
    norm_neg, Complex.norm_real, Real.norm_eq_abs,
    zero_add]
  rw [abs_of_nonneg (Real.sqrt_nonneg q)]
  exact hsq


/-- At q = 1 both fundamental cup closures agree for every continuous linear endomorphism. -/
private theorem compactFundamental_closures_one
    (f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    let F : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    inner ℂ F.cupVector (TensorProduct.map f.toLinearMap LinearMap.id F.cupVector) =
      inner ℂ F.cupVector (TensorProduct.map LinearMap.id f.toLinearMap F.cupVector) := by
  dsimp only
  have hz (i : Fin 2) : EuclideanSpace.single i (0 : ℂ) = 0 :=
    (PiLp.single_eq_zero_iff 2 i).2 rfl
  simp [Matrix.cupVector_def, Fin.sum_univ_two, map_tmul, inner_add_left,
    inner_add_right, inner_tmul, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, hz, PiLp.single_neg,
    PiLp.single_eq_of_ne, add_comm]


/-- No exact pairing on the actual two-dimensional Hilbert object has this zero cup. -/
private theorem compactFundamental_no_exactPairing_of_nonpositive (q : ℝ) (hq : q ≤ 0) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
    ¬ ∃ P : ExactPairing X X,
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ X X P = F.cup := by
  dsimp only
  rintro ⟨P, hP⟩
  let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
  have hn := TauCeti.coevaluation_ne_zero
    (Y := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
    (FDHilbertCat.not_isZero_of_nontrivial (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
  apply hn
  exact hP.trans (compactFundamental_nonpositive_zero q hq).2


/-- The compact fundamental cup is a coevaluation on ℂ² exactly for positive real
parameters. Its evaluation is then the negative adjoint, by the signed cup equation. -/
theorem compactFundamental_exactPairing_iff (q : ℝ) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
    (∃ P : ExactPairing X X,
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ X X P = F.cup) ↔ 0 < q := by
  dsimp only
  constructor
  · rintro ⟨P, hη⟩
    by_contra hq
    exact compactFundamental_no_exactPairing_of_nonpositive q (le_of_not_gt hq) ⟨P, hη⟩
  · intro hq
    have hs := compactFundamental_signedCup q hq
    exact ⟨hs.exactPairing, hs.exactPairing_coevaluation⟩

private theorem compactFundamental_standard_implies_one (q : ℝ) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
    ∀ P : ExactPairing X X,
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ X X P = F.cup →
      P.IsStandard → q = 1 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let π := (ContinuousLinearMap.toSpanSingleton ℂ e₀).comp (innerSL ℂ e₀)
  let F : Matrix (Fin 2) (Fin 2) ℂ :=
    !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
  let X := FDHilbertCat.of ℂ E
  dsimp only
  intro P hη h
  have hq : 0 < q := (compactFundamental_exactPairing_iff q).mp ⟨P, hη⟩
  let : ExactPairing X X := P
  have hε := ((IsSignedCup.iff_evaluation_eq (s := (-1 : ℤˣ)) hη).mp
    (compactFundamental_signedCup q hq)).trans (neg_one_zsmul _)
  let f : X ⟶ X := ObjectProperty.homMk π
  have hc := (ExactPairing.isStandard_iff P).mp h f
  rw [hη, hε] at hc
  simp only [dagger_neg, dagger_dagger, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] at hc
  have hv := congrArg (fun g : 𝟙_ (FDHilbertCat.{0, 0} ℂ) ⟶ 𝟙_ (FDHilbertCat.{0, 0} ℂ) =>
    (InducedCategory.Hom.hom g : ℂ →L[ℂ] ℂ) (1 : ℂ)) hc
  obtain ⟨hl, hr⟩ := cup_closure_values F π
  rw [hl, hr, compactFundamental_left_trace q hq.le, compactFundamental_right_trace q hq.le] at hv
  have he : q⁻¹ = q := Complex.ofReal_injective (by simpa only [Complex.ofReal_inv] using hv)
  have hs : q * q = 1 := by
    calc
      q * q = q * q⁻¹ := by rw [he]
      _ = 1 := mul_inv_cancel₀ hq.ne'
  nlinarith [sq_nonneg (q - 1)]

/-- The compact fundamental signed pairing is standard in finite-dimensional Hilbert
spaces exactly at the undeformed parameter. This tests every Hilbert endomorphism,
including the coordinate projection that distinguishes positive q ≠ 1. -/
theorem compactFundamental_isStandard_iff (q : ℝ) :
    let F : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]
    let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
    ∀ P : ExactPairing X X,
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ X X P = F.cup →
      (P.IsStandard ↔ q = 1) := by
  dsimp only
  intro P hη
  constructor
  · exact compactFundamental_standard_implies_one q P hη
  · intro h
    subst q
    let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
        (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
    have hε := ((IsSignedCup.iff_evaluation_eq (s := (-1 : ℤˣ)) hη).mp
      (compactFundamental_signedCup 1 (by norm_num))).trans (neg_one_zsmul _)
    simp only [Real.sqrt_one, Complex.ofReal_one, inv_one] at hη hε
    apply (ExactPairing.isStandard_iff P).mpr
    intro f
    rw [hη, hε]
    simp only [dagger_neg, dagger_dagger, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    ext
    obtain ⟨hl, hr⟩ := cup_closure_values !![0, -1; 1, 0]
      (InducedCategory.Hom.hom f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    have hf : (ObjectProperty.homMk (InducedCategory.Hom.hom f :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)) ⟶
          FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) = f := by
      ext1
      rfl
    rw [hf] at hl hr
    rw [hl, hr]
    exact compactFundamental_closures_one
      (InducedCategory.Hom.hom f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

end Matrix
