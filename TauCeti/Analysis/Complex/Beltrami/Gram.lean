/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion

/-!
# Beltrami coefficients of planar Gram forms

A symmetric positive-definite real bilinear form on the complex plane is determined by a
positive scale and a coefficient in the open unit disk. Two such forms have the same
coefficient exactly when one is a positive multiple of the other. For a pullback of the
Euclidean inner product by a real-linear map of positive determinant, this coefficient
agrees with the Wirtinger ratio.

## Main declarations

* `LinearMap.BilinForm.beltrami_decomposition` and
  `LinearMap.BilinForm.beltrami_decomposition_unique` give existence and uniqueness.
* `LinearMap.BilinForm.beltramiCoeff_eq_iff_exists_pos_smul` identifies the positive rays.
* `LinearMap.beltramiCoeff_inner_compl₁₂` compares the metric and Wirtinger coefficients.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.5.1, formula (1.10).
* The explicit Gram formula is adapted from the public
  [MetricBeltramiGram](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/MetricBeltramiGram.lean)
  and [RawMetricGram](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RawMetricGram.lean)
  developments, distributed under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace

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

private theorem diag_eq_gram (hs : B.IsSymm) (z : ℂ) :
    B z z = B 1 1 * z.re ^ 2 + 2 * B 1 I * z.re * z.im + B I I * z.im ^ 2 := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs.eq I 1]
  ring

private theorem norm_add_mul_conj_sq (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem gramDenominator_pos (hp : B.toQuadraticMap.PosDef) : 0 < gramDenominator B :=
  add_pos_of_pos_of_nonneg (add_pos (hp 1 one_ne_zero) (hp I I_ne_zero))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

private theorem gramCoeff_components :
    B.beltramiCoeff.re = (B 1 1 - B I I) / gramDenominator B ∧
    B.beltramiCoeff.im = 2 * B 1 I / gramDenominator B := by
  unfold beltramiCoeff
  exact ⟨by rw [div_ofReal_re]; simp, by rw [div_ofReal_im]; simp⟩

/-- The explicit scale is positive and the explicit coefficient lies in the open unit disk.
Together they represent the diagonal of the form. -/
theorem beltrami_decomposition (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef) :
    0 < B.beltramiScale ∧ ‖B.beltramiCoeff‖ < 1 ∧
      ∀ z : ℂ, B z z = B.beltramiScale * ‖z + B.beltramiCoeff * conj z‖ ^ 2 := by
  have hd := B.gramDenominator_pos hp
  have hdet : 0 < B 1 1 * B I I - B 1 I ^ 2 := by
    have hM := (posDef_toQuadraticMap_iff_matrix basisOneI B hs).mp hp
    simpa [Matrix.det_fin_two, toMatrix_apply, coe_basisOneI, hs.eq I 1, pow_two]
      using hM.det_pos
  have hsqrt := Real.sqrt_pos.2 hdet
  have hsquare := Real.sq_sqrt hdet.le
  obtain ⟨hre, him⟩ := B.gramCoeff_components
  have hn : ‖B.beltramiCoeff‖ ^ 2 =
      ((B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2) / gramDenominator B ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hre, him]
    field_simp
    ring
  refine ⟨div_pos hd (by norm_num), ?_, fun z => ?_⟩
  · have hgap : (B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2 < gramDenominator B ^ 2 := by
      unfold gramDenominator
      have hprod := mul_pos (add_pos (hp 1 one_ne_zero) (hp I I_ne_zero)) hsqrt
      change 0 < (B 1 1 + B I I) * _ at hprod
      nlinarith only [hsquare, hprod, hdet]
    have hlt : ‖B.beltramiCoeff‖ ^ 2 < 1 := by
      rw [hn, div_lt_iff₀ (sq_pos_of_pos hd), one_mul]
      exact hgap
    nlinarith [norm_nonneg B.beltramiCoeff]
  · have htrace : gramDenominator B ^ 2 - 2 * (B 1 1 + B I I) * gramDenominator B +
        (B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2 = 0 := by
      unfold gramDenominator
      nlinarith
    have hE : B.beltramiScale * (1 + ‖B.beltramiCoeff‖ ^ 2 + 2 * B.beltramiCoeff.re) =
        B 1 1 := by
      rw [beltramiScale, hn, hre]
      field_simp [hd.ne']
      linarith
    have hF : B.beltramiScale * (4 * B.beltramiCoeff.im) = 2 * B 1 I := by
      rw [beltramiScale, him]
      field_simp [hd.ne']
    have hG : B.beltramiScale * (1 + ‖B.beltramiCoeff‖ ^ 2 - 2 * B.beltramiCoeff.re) =
        B I I := by
      rw [beltramiScale, hn, hre]
      field_simp [hd.ne']
      linarith
    rw [B.diag_eq_gram hs, norm_add_mul_conj_sq]
    linear_combination -(z.re ^ 2) * hE - (z.re * z.im) * hF - (z.im ^ 2) * hG

/-- A representation with positive scale and coefficient in the closed unit disk recovers the
explicit Gram scale and coefficient. The closed disk allows a degenerate form. -/
theorem beltrami_decomposition_unique (hs : B.IsSymm) {c : ℝ} {μ : ℂ}
    (hc : 0 < c) (hμ : ‖μ‖ ≤ 1) (h : ∀ z, B z z = c * ‖z + μ * conj z‖ ^ 2) :
    c = B.beltramiScale ∧ μ = B.beltramiCoeff := by
  have hE : B 1 1 = c * (1 + ‖μ‖ ^ 2 + 2 * μ.re) := by
    rw [h, norm_add_mul_conj_sq]
    simp
  have hG : B I I = c * (1 + ‖μ‖ ^ 2 - 2 * μ.re) := by
    rw [h, norm_add_mul_conj_sq]
    simp
  have hF : B 1 I = 2 * c * μ.im := by
    have hsum := h (1 + I)
    rw [hs.polarization 1 I, hsum, norm_add_mul_conj_sq, hE, hG]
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
  obtain ⟨hre, him⟩ := B.gramCoeff_components
  apply Complex.ext
  · rw [hre, hd, hE, hG]
    field_simp [hc.ne']
    ring
  · rw [him, hd, hF]
    field_simp [hc.ne']
    ring

/-- Positive symmetric planar forms have equal Beltrami coefficients exactly when
they differ by a positive scalar. -/
theorem beltramiCoeff_eq_iff_exists_pos_smul {C : LinearMap.BilinForm ℝ ℂ}
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
    (hCs : C.IsSymm) (hCp : C.toQuadraticMap.PosDef) :
    B.beltramiCoeff = C.beltramiCoeff ↔ ∃ c : ℝ, 0 < c ∧ B = c • C := by
  obtain ⟨hBscale, _, hB⟩ := B.beltrami_decomposition hBs hBp
  obtain ⟨hCscale, hCμ, hC⟩ := C.beltrami_decomposition hCs hCp
  constructor
  · intro hμ
    refine ⟨B.beltramiScale / C.beltramiScale, div_pos hBscale hCscale,
      ext_of_isSymm hBs (hCs.smul _) (fun z => ?_)⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, hB z, hC z, hμ]
    rw [← mul_assoc, div_mul_cancel₀ _ hCscale.ne']
  · rintro ⟨c, hc, hBC⟩
    exact (B.beltrami_decomposition_unique hBs (mul_pos hc hCscale) hCμ.le fun z => by
      rw [hBC, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hC z, mul_assoc]).2.symm

end LinearMap.BilinForm

namespace LinearMap

/-- The coefficient of the Euclidean form pulled back by an orientation-preserving
real-linear map is its native Wirtinger Beltrami coefficient. -/
theorem beltramiCoeff_inner_compl₁₂ (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) :
    BilinForm.beltramiCoeff ((innerₗ ℂ).compl₁₂ L L) = (L.beltramiCoeff hL : ℂ) := by
  have hs : BilinForm.IsSymm ((innerₗ ℂ).compl₁₂ L L) :=
    ⟨fun z w => by simp [real_inner_comm]⟩
  have hμ : ‖(L.beltramiCoeff hL : ℂ)‖ < 1 :=
    mem_ball_zero_iff.mp (L.beltramiCoeff hL).property
  have hscale := sq_pos_of_pos (norm_pos_iff.2 (L.complexCoeff_ne_zero hL))
  refine (BilinForm.beltrami_decomposition_unique
    ((innerₗ ℂ).compl₁₂ L L) hs hscale hμ.le ?_).2.symm
  intro z
  have hz := DFunLike.congr_fun (L.mul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff hL) z
  simp only [Module.End.mul_eq_comp, comp_apply, mul_apply', ContinuousLinearMap.coe_coe,
    TauCeti.wirtingerPartsCLM_apply, smul_eq_mul, mul_one] at hz
  rw [compl₁₂_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← hz,
    norm_mul, mul_pow, mul_comm (conj z)]

end LinearMap
