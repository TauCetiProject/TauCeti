/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.Complex.Gram
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import Mathlib.RingTheory.Complex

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

* `LinearMap.BilinForm.beltrami_decomposition` and
  `LinearMap.BilinForm.beltrami_decomposition_unique` give existence and uniqueness.
* `LinearMap.BilinForm.beltramiCoeff_eq_iff_exists_pos_smul` identifies the positive rays.
* `LinearMap.BilinForm.beltrami_decomposition_compl₁₂_mul` transports the canonical
  parameters under complex multiplication on the domain.
* `LinearMap.bilinFormBeltramiScale_innerₗ_compl₁₂` and
  `LinearMap.bilinFormBeltramiCoeff_innerₗ_compl₁₂` describe a Euclidean pullback.
  `LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂` allows a positive multiple
  of the Euclidean target form.
* `LinearMap.conjCoeff_mul_comp_comp_mul` transforms the Beltrami equation for a
  linear derivative, including the zero derivative.
* `HasFDerivAt.beltramiCoeff_comp_hasDerivAt` gives the pointwise chart change law.
  `HasFDerivAt.bilinFormBeltramiCoeff_comp_hasDerivAt` compares the chart coefficients
  using independently chosen conformal target metric representatives.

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

/-- The real part of the coefficient is the difference of the diagonal Gram
entries divided by four times the Beltrami scale. -/
theorem re_beltramiCoeff : B.beltramiCoeff.re = (B 1 1 - B I I) / (4 * B.beltramiScale) := by
  rw [B.four_mul_beltramiScale, beltramiCoeff, div_ofReal_re]
  simp

/-- The imaginary part of the coefficient is twice the off-diagonal Gram entry
divided by four times the Beltrami scale. -/
theorem im_beltramiCoeff : B.beltramiCoeff.im = 2 * B 1 I / (4 * B.beltramiScale) := by
  rw [B.four_mul_beltramiScale, beltramiCoeff, div_ofReal_im]
  simp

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
  have hre := B.re_beltramiCoeff
  have him := B.im_beltramiCoeff
  rw [B.four_mul_beltramiScale] at hre him
  have hn : ‖B.beltramiCoeff‖ ^ 2 =
      ((B 1 1 - B I I) ^ 2 + 4 * B 1 I ^ 2) / gramDenominator B ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hre, him]
    field_simp
    ring
  refine ⟨div_pos hd (by norm_num), ?_, fun z => ?_⟩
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
    rw [hs.apply_self_eq_re_im, sq_norm_add_mul_conj]
    linear_combination -(z.re ^ 2) * hE - (z.re * z.im) * hF - (z.im ^ 2) * hG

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
  have hre := B.re_beltramiCoeff
  have him := B.im_beltramiCoeff
  rw [B.four_mul_beltramiScale] at hre him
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

/-- Pullback by multiplication by a nonzero complex number keeps the form positive
definite, multiplies its scale by `‖a‖ ^ 2`, and changes its coefficient by the phase
`conj a / a`. -/
theorem beltrami_decomposition_compl₁₂_mul (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef)
    {a : ℂ} (ha : a ≠ 0) :
    let C := B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)
    (BilinMap.toQuadraticMap C).PosDef ∧
      beltramiScale C = B.beltramiScale * ‖a‖ ^ 2 ∧
      beltramiCoeff C = (conj a / a) * B.beltramiCoeff := by
  let C := B.compl₁₂ (mul ℝ ℂ a) (mul ℝ ℂ a)
  let μ := (conj a / a) * B.beltramiCoeff
  obtain ⟨hBscale, hBμ, hB⟩ := B.beltrami_decomposition hs hp
  have hs' : IsSymm C := ⟨fun x y => by simp only [C, compl₁₂_apply, hs.eq]⟩
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hμ : ‖μ‖ ≤ 1 := by
    simpa [μ, norm_mul, norm_div, norm_conj, hnorma] using hBμ.le
  have hscale : 0 < B.beltramiScale * ‖a‖ ^ 2 :=
    mul_pos hBscale (sq_pos_of_pos (norm_pos_iff.2 ha))
  have hdiag (z : ℂ) : C z z = (B.beltramiScale * ‖a‖ ^ 2) * ‖z + μ * conj z‖ ^ 2 := by
    have hz : a * z + B.beltramiCoeff * conj (a * z) = a * (z + μ * conj z) := by
      simp only [μ, map_mul]
      field_simp
    dsimp only [C]
    rw [compl₁₂_apply, mul_apply', hB, hz, norm_mul, mul_pow, ← mul_assoc]
  obtain ⟨hscale', hμ'⟩ := beltrami_decomposition_unique C hs' hscale hμ hdiag
  refine ⟨B.posDef_toQuadraticMap_compl₁₂ hp _ ?_, hscale'.symm, hμ'.symm⟩
  intro x y hxy
  exact mul_left_cancel₀ ha hxy

end LinearMap.BilinForm

namespace LinearMap

private theorem inner_compl₁₂_isSymm (L : ℂ →ₗ[ℝ] ℂ) :
    BilinForm.IsSymm ((innerₗ ℂ).compl₁₂ L L) :=
  ⟨fun z w => by
    simpa only [compl₁₂_apply] using (TauCeti.isSymm_innerₗ (E := ℂ)).eq (L z) (L w)⟩

private theorem inner_compl₁₂_posDef (L : ℂ →ₗ[ℝ] ℂ) (hL : L.det ≠ 0) :
    (BilinMap.toQuadraticMap ((innerₗ ℂ).compl₁₂ L L)).PosDef := by
  have hinj : Function.Injective L := ker_eq_bot.mp <| by
    by_contra h
    exact hL (det_eq_zero_iff_ker_ne_bot.2 h)
  exact BilinForm.posDef_toQuadraticMap_compl₁₂ _ TauCeti.posDef_toQuadraticMap_innerₗ L hinj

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
    ((innerₗ ℂ).compl₁₂ L L) (inner_compl₁₂_isSymm L) hscale hμ.le hdiag
  exact ⟨hs.symm, hμ'.symm⟩

/-- The scale of the Euclidean form pulled back by an orientation-preserving
real-linear map is the squared norm of its complex Wirtinger coefficient. -/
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
  let B := (innerₗ ℂ).compl₁₂ L L
  change BilinForm.beltramiCoeff (c • B) = _
  have hs := inner_compl₁₂_isSymm L
  have hp := inner_compl₁₂_posDef L hL.ne'
  have hp' : (BilinMap.toQuadraticMap (c • B)).PosDef := by
    rw [BilinMap.toQuadraticMap_smul]
    exact hp.smul hc
  rw [(BilinForm.beltramiCoeff_eq_iff_exists_pos_smul (c • B) (hs.smul c) hp' hs hp).2
    ⟨c, hc, rfl⟩]
  exact L.bilinFormBeltramiCoeff_innerₗ_compl₁₂ hL

/-- A Beltrami equation for a real-linear planar map transforms under complex
multiplication of its source and target by the source phase `conj a / a`. This
form of the equation also applies to the zero map. -/
theorem conjCoeff_mul_comp_comp_mul {F : ℂ →ₗ[ℝ] ℂ} {μ : ℂ}
    (hF : F.conjCoeff = μ * F.complexCoeff) (a b : ℂ) :
    let D := (mul ℝ ℂ b).comp (F.comp (mul ℝ ℂ a))
    D.conjCoeff = (conj a / a * μ) * D.complexCoeff := by
  have hmul (c : ℂ) : mul ℝ ℂ c = (TauCeti.wirtingerPartsCLM c 0 : ℂ →ₗ[ℝ] ℂ) := by
    ext z
    simp [TauCeti.wirtingerPartsCLM_apply, mul_comm]
  have hphase : conj a / a * a = conj a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact div_mul_cancel₀ _ ha
  simp only [hmul, conjCoeff_comp, complexCoeff_comp, conjCoeff_wirtingerPartsCLM,
    complexCoeff_wirtingerPartsCLM, map_zero, zero_mul, mul_zero, add_zero, zero_add, hF]
  linear_combination -b * μ * F.complexCoeff * hphase

end LinearMap

/-- The pointwise Beltrami coefficient of `φ ∘ f ∘ ψ` at `z`, for a real derivative
of positive determinant and nonzero complex derivatives of the source and target
coordinate changes. The source contributes a phase and the norm is invariant. -/
theorem HasFDerivAt.beltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det) :
    ∃ h : 0 < (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.det,
      ((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff h : ℂ) =
        (conj a / a) * (F.toLinearMap.beltramiCoeff hF : ℂ) ∧
      ‖((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff h : ℂ)‖ =
        ‖(F.toLinearMap.beltramiCoeff hF : ℂ)‖ := by
  let L := F.toLinearMap
  let P := L.comp (LinearMap.mul ℝ ℂ a)
  let M := (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap
  have hchain := ((hφ.hasFDerivAt.restrictScalars ℝ).comp z
    (hf.comp z (hψ.hasFDerivAt.restrictScalars ℝ))).fderiv
  have hM_eq : M = (LinearMap.mul ℝ ℂ b).comp P := by
    ext v
    dsimp only [M]
    rw [hchain]
    simp [P, L, mul_comm]
  have hdet_mul (c : ℂ) (hc : c ≠ 0) : 0 < (LinearMap.mul ℝ ℂ c).det := by
    rw [← Algebra.coe_lmul_eq_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact normSq_pos.2 hc
  have hP : 0 < P.det := L.det_comp_pos _ hF (hdet_mul a ha)
  have hM : 0 < M.det := hM_eq ▸ (LinearMap.mul ℝ ℂ b).det_comp_pos P (hdet_mul b hb) hP
  have hL_eq : L.conjCoeff = (L.beltramiCoeff hF : ℂ) * L.complexCoeff := by
    rw [L.beltramiCoeff_def, div_mul_cancel₀ _ (L.complexCoeff_ne_zero hF)]
  have hM_eq' :
      M.conjCoeff = (conj a / a * (L.beltramiCoeff hF : ℂ)) * M.complexCoeff := by
    rw [hM_eq]
    exact LinearMap.conjCoeff_mul_comp_comp_mul hL_eq a b
  have hcoeff : (M.beltramiCoeff hM : ℂ) = (conj a / a) * (L.beltramiCoeff hF : ℂ) := by
    rw [M.beltramiCoeff_def, hM_eq', mul_div_cancel_right₀ _ (M.complexCoeff_ne_zero hM)]
  refine ⟨hM, hcoeff, ?_⟩
  change ‖(M.beltramiCoeff hM : ℂ)‖ = ‖(L.beltramiCoeff hF : ℂ)‖
  rw [hcoeff, norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 ha), one_mul]

/-- The pointwise chart change law with each derivative measured using any positive
conformal multiple of the Euclidean target form. Both the phase law and the norm
comparison are independent of the two choices of metric scale. -/
theorem HasFDerivAt.bilinFormBeltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    let M := (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap
    let B := (c • innerₗ ℂ).compl₁₂ F.toLinearMap F.toLinearMap
    let C := (c' • innerₗ ℂ).compl₁₂ M M
    LinearMap.BilinForm.beltramiCoeff C = (conj a / a) * LinearMap.BilinForm.beltramiCoeff B ∧
      ‖LinearMap.BilinForm.beltramiCoeff C‖ = ‖LinearMap.BilinForm.beltramiCoeff B‖ := by
  obtain ⟨hM, hcoeff, hnorm⟩ := hf.beltramiCoeff_comp_hasDerivAt hψ hφ ha hb hF
  dsimp only
  rw [LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hM hc',
    LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hF hc]
  exact ⟨hcoeff, hnorm⟩
