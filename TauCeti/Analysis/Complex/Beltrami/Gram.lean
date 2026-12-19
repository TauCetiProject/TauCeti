/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.ChartChange
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.Complex.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Beltrami coefficients of planar Gram forms

A symmetric positive-definite real bilinear form on the complex plane is determined by a
positive scale and a coefficient in the open unit disk. Two such forms have the same
coefficient exactly when one is a positive multiple of the other. For a pullback of the
Euclidean inner product by a real-linear map of positive determinant, this coefficient
agrees with the Wirtinger ratio. The phase under a complex change of source coordinates
comes from pulling back the form. The target coordinate change rescales the pullback metric
by a positive factor, which preserves the coefficient.

## Main declarations

* `LinearMap.BilinForm.IsSymm.gram_det_pos` gives positivity of the Gram determinant.
* `LinearMap.BilinForm.apply_self_eq_beltramiScale_mul` gives the decomposition.
  `LinearMap.BilinForm.beltrami_decomposition_unique` gives uniqueness.
* `LinearMap.BilinForm.beltramiCoeff_eq_iff_exists_pos_smul` identifies the positive rays.
* `LinearMap.BilinForm.beltramiScale_smul` and `LinearMap.BilinForm.beltramiCoeff_smul`
  describe positive rescaling.
* `LinearMap.BilinForm.beltramiScale_compl₁₂_mul` and
  `LinearMap.BilinForm.beltramiCoeff_compl₁₂_mul` transport the canonical parameters
  under complex multiplication on the domain.
* `LinearMap.bilinFormBeltramiScale_innerₗ_compl₁₂` and
  `LinearMap.bilinFormBeltramiCoeff_innerₗ_compl₁₂` describe a Euclidean pullback.
  `LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂` allows a positive multiple
  of the Euclidean target form.
* `HasFDerivAt.bilinFormBeltramiCoeff_comp_hasDerivAt` gives the chart change law
  for independently chosen conformal target metric representatives.
  `HasFDerivAt.norm_bilinFormBeltramiCoeff_comp_hasDerivAt` compares their coefficient norms.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.5.1, formula (1.10).
* The explicit Gram formula is adapted from the public
  [MetricBeltramiGram](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/MetricBeltramiGram.lean)
  and [RawMetricGram](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RawMetricGram.lean)
  developments. The proportionality criterion is adapted from
  [RawMetricGramProportional](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RawMetricGramProportional.lean).
  These sources are distributed under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace

/-- Expand the squared norm of `z + μ * conj z` in real coordinates. -/
private theorem sq_norm_add_mul_conj (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

namespace LinearMap.BilinForm

variable (B : LinearMap.BilinForm ℝ ℂ)

private def gramDenominator : ℝ :=
  B 1 1 + B I I + 2 * Real.sqrt (B 1 1 * B I I - B 1 I ^ 2)

/-- The scale of a planar form in its Beltrami representation. -/
def beltramiScale : ℝ := gramDenominator B / 4

/-- The coefficient of a planar form in its Beltrami representation, given by the
Gram entries in the real basis `1, I`. -/
def beltramiCoeff : ℂ :=
  (((B 1 1 - B I I : ℝ) : ℂ) + 2 * I * (B 1 I : ℂ)) / (gramDenominator B : ℂ)

/-- Explicit Gram formula for the scale. -/
theorem beltramiScale_def :
    B.beltramiScale = (B 1 1 + B I I + 2 * Real.sqrt (B 1 1 * B I I - B 1 I ^ 2)) / 4 := by
  rfl

/-- Explicit Gram formula for the coefficient, with the conjugation convention
`z ↦ z + μ * conj z`. -/
theorem beltramiCoeff_def :
    B.beltramiCoeff = (((B 1 1 - B I I : ℝ) : ℂ) + 2 * I * (B 1 I : ℂ)) /
      ((B 1 1 + B I I + 2 * Real.sqrt (B 1 1 * B I I - B 1 I ^ 2) : ℝ) : ℂ) := by
  rfl

private theorem diag_sum_pos (hp : B.toQuadraticMap.PosDef) : 0 < B 1 1 + B I I := by
  have h₁ := hp 1 one_ne_zero
  have hI := hp I I_ne_zero
  rw [BilinMap.toQuadraticMap_apply] at h₁ hI
  exact add_pos h₁ hI

private theorem gramDenominator_pos (hp : B.toQuadraticMap.PosDef) : 0 < gramDenominator B :=
  add_pos_of_pos_of_nonneg (B.diag_sum_pos hp) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

private theorem four_mul_beltramiScale : 4 * B.beltramiScale = gramDenominator B := by
  rw [beltramiScale]
  ring

private theorem re_beltramiCoeff_eq_div_gramDenominator :
    B.beltramiCoeff.re = (B 1 1 - B I I) / gramDenominator B := by
  rw [beltramiCoeff, div_ofReal_re]
  simp

private theorem im_beltramiCoeff_eq_div_gramDenominator :
    B.beltramiCoeff.im = 2 * B 1 I / gramDenominator B := by
  rw [beltramiCoeff, div_ofReal_im]
  simp

/-- The real part of the coefficient is the difference of the diagonal Gram
entries divided by four times the Beltrami scale. -/
theorem re_beltramiCoeff : B.beltramiCoeff.re = (B 1 1 - B I I) / (4 * B.beltramiScale) := by
  rw [B.four_mul_beltramiScale, B.re_beltramiCoeff_eq_div_gramDenominator]

/-- The imaginary part of the coefficient is twice the off-diagonal Gram entry
divided by four times the Beltrami scale. -/
theorem im_beltramiCoeff : B.beltramiCoeff.im = 2 * B 1 I / (4 * B.beltramiScale) := by
  rw [B.four_mul_beltramiScale, B.im_beltramiCoeff_eq_div_gramDenominator]

/-- A positive-definite form has positive Beltrami scale. -/
theorem beltramiScale_pos (hp : B.toQuadraticMap.PosDef) : 0 < B.beltramiScale :=
  div_pos (B.gramDenominator_pos hp) (by norm_num)

variable {B} in
/-- The Gram determinant of a symmetric positive-definite real form on `ℂ` in the basis
`(1, I)` is positive. -/
theorem IsSymm.gram_det_pos (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef) :
    0 < B 1 1 * B I I - B 1 I ^ 2 := by
  have hM := (posDef_toQuadraticMap_iff_matrix basisOneI B hs).mp hp
  have hdet := hM.det_pos
  rw [Matrix.det_fin_two] at hdet
  simp only [toMatrix_apply, coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdet
  rwa [hs.eq I 1, ← pow_two] at hdet

private theorem beltrami_decomposition (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef) :
    ‖B.beltramiCoeff‖ < 1 ∧
      ∀ z : ℂ, B z z = B.beltramiScale * ‖z + B.beltramiCoeff * conj z‖ ^ 2 := by
  have hd := B.gramDenominator_pos hp
  have hdet := hs.gram_det_pos hp
  have hsqrt := Real.sqrt_pos.2 hdet
  have hsquare := Real.sq_sqrt hdet.le
  have hn : ‖B.beltramiCoeff‖ ^ 2 =
      ((B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2) / gramDenominator B ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, B.re_beltramiCoeff_eq_div_gramDenominator,
      B.im_beltramiCoeff_eq_div_gramDenominator]
    field_simp
    ring
  refine ⟨?_, fun z => ?_⟩
  · have hgap : (B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2 < gramDenominator B ^ 2 := by
      unfold gramDenominator
      have hprod := mul_pos (B.diag_sum_pos hp) hsqrt
      nlinarith only [hsquare, hprod, hdet]
    have hlt : ‖B.beltramiCoeff‖ ^ 2 < 1 := by
      rw [hn, div_lt_iff₀ (sq_pos_of_pos hd), one_mul]
      exact hgap
    nlinarith [norm_nonneg B.beltramiCoeff]
  · have htrace : gramDenominator B ^ 2 - 2 * (B 1 1 + B I I) * gramDenominator B +
        (B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2 = 0 := by
      unfold gramDenominator
      linear_combination 4 * hsquare
    have hE : B.beltramiScale * (1 + ‖B.beltramiCoeff‖ ^ 2 + 2 * B.beltramiCoeff.re) =
        B 1 1 := by
      rw [beltramiScale, hn, B.re_beltramiCoeff_eq_div_gramDenominator]
      field_simp [hd.ne']
      linarith
    have hF : B.beltramiScale * (4 * B.beltramiCoeff.im) = 2 * B 1 I := by
      rw [beltramiScale, B.im_beltramiCoeff_eq_div_gramDenominator]
      field_simp [hd.ne']
    have hG : B.beltramiScale * (1 + ‖B.beltramiCoeff‖ ^ 2 - 2 * B.beltramiCoeff.re) =
        B I I := by
      rw [beltramiScale, hn, B.re_beltramiCoeff_eq_div_gramDenominator]
      field_simp [hd.ne']
      linarith
    rw [hs.apply_self_eq_re_im, sq_norm_add_mul_conj]
    linear_combination -(z.re ^ 2) * hE - (z.re * z.im) * hF - (z.im ^ 2) * hG

/-- The coefficient of a symmetric positive-definite form lies in the open unit disk. -/
theorem norm_beltramiCoeff_lt_one (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef) :
    ‖B.beltramiCoeff‖ < 1 :=
  (B.beltrami_decomposition hs hp).1

/-- The diagonal of a symmetric positive-definite form in its Beltrami representation. -/
theorem apply_self_eq_beltramiScale_mul (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef) (z : ℂ) :
    B z z = B.beltramiScale * ‖z + B.beltramiCoeff * conj z‖ ^ 2 :=
  (B.beltrami_decomposition hs hp).2 z

/-- A representation with positive scale and coefficient in the closed unit disk recovers the
explicit Gram scale and coefficient. The closed disk allows a degenerate form. -/
theorem beltrami_decomposition_unique (hs : B.IsSymm) {c : ℝ} {μ : ℂ}
    (hc : 0 < c) (hμ : ‖μ‖ ≤ 1) (h : ∀ z, B z z = c * ‖z + μ * conj z‖ ^ 2) :
    c = B.beltramiScale ∧ μ = B.beltramiCoeff := by
  have hE : B 1 1 = c * (1 + ‖μ‖ ^ 2 + 2 * μ.re) := by
    rw [h, sq_norm_add_mul_conj]
    simp
  have hG : B I I = c * (1 + ‖μ‖ ^ 2 - 2 * μ.re) := by
    rw [h, sq_norm_add_mul_conj]
    simp
  have hF : B 1 I = 2 * c * μ.im := by
    have hsum := h (1 + I)
    rw [hs.polarization 1 I, hsum, sq_norm_add_mul_conj, hE, hG]
    simp only [add_re, add_im, one_re, one_im, I_re, I_im, add_zero, zero_add, one_pow]
    ring
  have hdet : B 1 1 * B I I - B 1 I ^ 2 = (c * (1 - ‖μ‖ ^ 2)) ^ 2 := by
    rw [hE, hF, hG]
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hμsq : 0 ≤ 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have hd : gramDenominator B = 4 * c := by
    unfold gramDenominator
    rw [hdet, Real.sqrt_sq (mul_nonneg hc.le hμsq), hE, hG]
    ring
  refine ⟨by rw [beltramiScale, hd]; ring, ?_⟩
  apply Complex.ext
  · rw [B.re_beltramiCoeff_eq_div_gramDenominator, hd, hE, hG]
    field_simp [hc.ne']
    ring
  · rw [B.im_beltramiCoeff_eq_div_gramDenominator, hd, hF]
    field_simp [hc.ne']
    ring

private theorem gramDenominator_smul {c : ℝ} (hc : 0 ≤ c) :
    gramDenominator (c • B) = c * gramDenominator B := by
  unfold gramDenominator
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [show c * B 1 1 * (c * B I I) - (c * B 1 I) ^ 2 =
    c ^ 2 * (B 1 1 * B I I - B 1 I ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

/-- A nonnegative rescaling multiplies the Beltrami scale by the same factor. -/
theorem beltramiScale_smul {c : ℝ} (hc : 0 ≤ c) :
    (c • B).beltramiScale = c * B.beltramiScale := by
  rw [beltramiScale, B.gramDenominator_smul hc, beltramiScale, mul_div_assoc]

/-- A positive rescaling leaves the Beltrami coefficient unchanged. -/
theorem beltramiCoeff_smul {c : ℝ} (hc : 0 < c) :
    (c • B).beltramiCoeff = B.beltramiCoeff := by
  simp only [beltramiCoeff, B.gramDenominator_smul hc.le, LinearMap.smul_apply, smul_eq_mul,
    ofReal_mul, ofReal_sub]
  rw [show (c : ℂ) * (B 1 1 : ℂ) - c * (B I I : ℂ) +
    2 * I * (c * (B 1 I : ℂ)) =
      c * ((B 1 1 : ℂ) - (B I I : ℂ) + 2 * I * (B 1 I : ℂ)) by ring,
    mul_div_mul_left _ _ (ofReal_ne_zero.mpr hc.ne')]

/-- Positive symmetric planar forms have equal Beltrami coefficients exactly when
they differ by a positive scalar. -/
theorem beltramiCoeff_eq_iff_exists_pos_smul {C : LinearMap.BilinForm ℝ ℂ}
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
    (hCs : C.IsSymm) (hCp : C.toQuadraticMap.PosDef) :
    B.beltramiCoeff = C.beltramiCoeff ↔ ∃ c : ℝ, 0 < c ∧ B = c • C := by
  have hBscale := B.beltramiScale_pos hBp
  have hCscale := C.beltramiScale_pos hCp
  constructor
  · intro hμ
    refine ⟨B.beltramiScale / C.beltramiScale, div_pos hBscale hCscale,
      ext_of_isSymm hBs (hCs.smul _) (fun z => ?_)⟩
    simp only [LinearMap.smul_apply, smul_eq_mul,
      B.apply_self_eq_beltramiScale_mul hBs hBp z, C.apply_self_eq_beltramiScale_mul hCs hCp z, hμ]
    rw [← mul_assoc, div_mul_cancel₀ _ hCscale.ne']
  · rintro ⟨c, hc, rfl⟩
    exact C.beltramiCoeff_smul hc

/-- Pullback by multiplication by a nonzero complex number preserves positive definiteness. -/
theorem posDef_toQuadraticMap_compl₁₂_mul (hp : B.toQuadraticMap.PosDef) {a : ℂ} (ha : a ≠ 0) :
    (BilinMap.toQuadraticMap (B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a))).PosDef :=
  B.posDef_toQuadraticMap_compl₁₂ hp _ (fun _ _ h => mul_left_cancel₀ ha h)

private theorem beltrami_params_compl₁₂_mul (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef)
    {a : ℂ} (ha : a ≠ 0) :
    beltramiScale (B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)) = B.beltramiScale * ‖a‖ ^ 2 ∧
      beltramiCoeff (B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)) = (conj a / a) * B.beltramiCoeff := by
  let C := B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)
  let μ := (conj a / a) * B.beltramiCoeff
  have hs' : IsSymm C := hs.compl₁₂ _
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hμ : ‖μ‖ ≤ 1 := by
    simpa [μ, norm_mul, norm_div, norm_conj, hnorma] using (B.norm_beltramiCoeff_lt_one hs hp).le
  have hscale : 0 < B.beltramiScale * ‖a‖ ^ 2 :=
    mul_pos (B.beltramiScale_pos hp) (sq_pos_of_pos (norm_pos_iff.2 ha))
  have hdiag (z : ℂ) : C z z = (B.beltramiScale * ‖a‖ ^ 2) * ‖z + μ * conj z‖ ^ 2 := by
    have hz : a * z + B.beltramiCoeff * conj (a * z) = a * (z + μ * conj z) := by
      simp only [μ, map_mul]
      field_simp
    dsimp only [C]
    rw [compl₁₂_apply, mul_apply', B.apply_self_eq_beltramiScale_mul hs hp, hz,
      norm_mul, mul_pow, ← mul_assoc]
  obtain ⟨hscale', hμ'⟩ := beltrami_decomposition_unique C hs' hscale hμ hdiag
  exact ⟨hscale'.symm, hμ'.symm⟩

/-- Pullback by multiplication by `a ≠ 0` multiplies the scale by `‖a‖ ^ 2`. -/
theorem beltramiScale_compl₁₂_mul (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef)
    {a : ℂ} (ha : a ≠ 0) :
    beltramiScale (B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)) = B.beltramiScale * ‖a‖ ^ 2 :=
  (B.beltrami_params_compl₁₂_mul hs hp ha).1

/-- Pullback by multiplication by `a ≠ 0` changes the coefficient by `conj a / a`. -/
theorem beltramiCoeff_compl₁₂_mul (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef)
    {a : ℂ} (ha : a ≠ 0) :
    beltramiCoeff (B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)) = (conj a / a) * B.beltramiCoeff :=
  (B.beltrami_params_compl₁₂_mul hs hp ha).2

end LinearMap.BilinForm

namespace LinearMap

private theorem bilinFormBeltramiParams_innerₗ_compl₁₂ (L : ℂ →ₗ[ℝ] ℂ)
    (hL : 0 < L.det) :
    BilinForm.beltramiScale ((innerₗ ℂ).compl₁₂ L L) = ‖L.complexCoeff‖ ^ 2 ∧
      BilinForm.beltramiCoeff ((innerₗ ℂ).compl₁₂ L L) = (L.beltramiCoeff hL : ℂ) := by
  have hμ : ‖(L.beltramiCoeff hL : ℂ)‖ < 1 :=
    mem_ball_zero_iff.mp (L.beltramiCoeff hL).property
  have hscale := sq_pos_of_pos (norm_pos_iff.2 (L.complexCoeff_ne_zero hL))
  have hdiag (z : ℂ) : (innerₗ ℂ).compl₁₂ L L z z =
      ‖L.complexCoeff‖ ^ 2 * ‖z + (L.beltramiCoeff hL : ℂ) * conj z‖ ^ 2 := by
    have hz := DFunLike.congr_fun (L.mul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff hL) z
    simp only [Module.End.mul_eq_comp, comp_apply, mul_apply', ContinuousLinearMap.coe_coe,
      TauCeti.wirtingerPartsCLM_apply, smul_eq_mul, mul_one] at hz
    rw [compl₁₂_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← hz,
      norm_mul, mul_pow, mul_comm (conj z)]
  obtain ⟨hs, hμ'⟩ := BilinForm.beltrami_decomposition_unique
    ((innerₗ ℂ).compl₁₂ L L) (TauCeti.isSymm_innerₗ.compl₁₂ L) hscale hμ.le hdiag
  exact ⟨hs.symm, hμ'.symm⟩

/-- The scale of the Euclidean form pulled back by an orientation-preserving
real-linear map is the squared norm of its complex Wirtinger coefficient. -/
@[simp]
theorem bilinFormBeltramiScale_innerₗ_compl₁₂ (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) :
    BilinForm.beltramiScale ((innerₗ ℂ).compl₁₂ L L) = ‖L.complexCoeff‖ ^ 2 :=
  (L.bilinFormBeltramiParams_innerₗ_compl₁₂ hL).1

/-- The coefficient of the Euclidean form pulled back by an orientation-preserving
real-linear map is its native Wirtinger Beltrami coefficient. -/
@[simp]
theorem bilinFormBeltramiCoeff_innerₗ_compl₁₂ (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) :
    BilinForm.beltramiCoeff ((innerₗ ℂ).compl₁₂ L L) = (L.beltramiCoeff hL : ℂ) :=
  (L.bilinFormBeltramiParams_innerₗ_compl₁₂ hL).2

/-- The pullback coefficient is independent of the positive scale of the Euclidean
target form. -/
theorem bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det)
    {c : ℝ} (hc : 0 < c) :
    BilinForm.beltramiCoeff ((c • innerₗ ℂ).compl₁₂ L L) =
      (L.beltramiCoeff hL : ℂ) := by
  let B : LinearMap.BilinForm ℝ ℂ := (innerₗ ℂ).compl₁₂ L L
  have hpull : (c • innerₗ ℂ).compl₁₂ L L = c • B := by
    ext v w
    simp only [B, compl₁₂_apply, LinearMap.smul_apply]
  rw [hpull, B.beltramiCoeff_smul hc]
  exact L.bilinFormBeltramiCoeff_innerₗ_compl₁₂ hL

end LinearMap

/-- The chart change phase law is independent of the two positive conformal
multiples of the Euclidean target form. -/
theorem HasFDerivAt.bilinFormBeltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    LinearMap.BilinForm.beltramiCoeff ((c' • innerₗ ℂ).compl₁₂
        (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap) =
      (conj a / a) *
        LinearMap.BilinForm.beltramiCoeff ((c • innerₗ ℂ).compl₁₂ F.toLinearMap F.toLinearMap) := by
  have hM := hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF
  rw [LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hM hc',
    LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hF hc]
  exact hf.beltramiCoeff_comp_hasDerivAt hψ hφ hF hM

/-- The independently chosen positive target metric scales give the same norm of
the coefficient before and after the chart change. -/
theorem HasFDerivAt.norm_bilinFormBeltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    ‖LinearMap.BilinForm.beltramiCoeff ((c' • innerₗ ℂ).compl₁₂
        (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap)‖ =
      ‖LinearMap.BilinForm.beltramiCoeff ((c • innerₗ ℂ).compl₁₂ F.toLinearMap F.toLinearMap)‖ := by
  have hM := hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF
  rw [LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hM hc',
    LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hF hc]
  exact hf.norm_beltramiCoeff_comp_hasDerivAt hψ hφ ha hb hF
