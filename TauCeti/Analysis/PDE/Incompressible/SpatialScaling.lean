/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spatial dilations of the heat and Oseen operators

Scaling space by a positive factor changes the time in the heat and Oseen convolutions
by its square. The Oseen convolution also acquires a factor from its spatial derivative.
-/

public section

namespace TauCeti

open MeasureTheory ContinuousLinearMap Filter
open scoped Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {r t c : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Rescaling both space and time of the Oseen kernel gives its spatial homogeneity of
degree `-(dim E + 1)`. -/
theorem oseenKernel_sq_mul_smul (hr : 0 < r) (ht : 0 < t) (x : E) :
    oseenKernel (r ^ 2 * t) (r • x) =
      r⁻¹ ^ (Module.finrank ℝ E + 1) • oseenKernel t x := by
  rw [oseenKernel_eq_smul_oseenKernel_one (mul_pos (sq_pos_of_pos hr) ht),
    oseenKernel_eq_smul_oseenKernel_one ht, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le,
    mul_inv_rev, mul_pow, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, mul_comm, mul_smul]

private theorem convolution_comp_dilation {A B F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : A →L[ℝ] B →L[ℝ] F)
    {k k' : E → A} {f g : E → B} (hr : 0 < r) (a c : ℝ)
    (hk : ∀ z, k z = a • k' (r • z)) (hg : g =ᵐ[volume] fun z ↦ c • f (r • z)) (x : E) :
    (k ⋆[L] g) x = (a * c * (r ^ Module.finrank ℝ E)⁻¹) • (k' ⋆[L] f) (r • x) := by
  rw [convolution_congr L (EventuallyEq.refl (ae volume) k) hg, convolution_def, convolution_def]
  simp_rw [hk, L.map_smul₂, map_smul, smul_smul, smul_sub]
  rw [integral_smul]
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun z ↦ L (k' z) (f (r • x - z))) r (hR := hr.le)
  rw [h, smul_smul]

omit [Fact (1 ≤ q)] in
private theorem coeFn_zero_ae_eq_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : 0 < r) (c : ℝ) :
    ⇑(0 : Lp F q (volume : Measure E)) =ᵐ[volume] fun x ↦
      c • (0 : Lp F q (volume : Measure E)) (r • x) := by
  have h := Lp.coeFn_zero F q (volume : Measure E)
  filter_upwards [h, (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp h] with x hx hy
  change (0 : Lp F q (volume : Measure E)) (r • x) = 0 at hy
  simpa only [hy, smul_zero, Pi.zero_apply] using hx

/-- A spatial dilation of the data by `r` replaces heat time `t` by `r²t` in the
representative of the output. -/
theorem coeFn_heatConvolutionL_of_ae_eq_comp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hpq : p ≤ q) (hr : 0 < r)
    {f g : Lp F p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ c • f (r • x)) :
    heatConvolutionL hpq t g =ᵐ[volume] fun x ↦ c • heatConvolutionL hpq (r ^ 2 * t) f (r • x) := by
  by_cases ht : 0 < t
  swap
  · rw [heatConvolutionL_of_nonpos hpq (le_of_not_gt ht),
      heatConvolutionL_of_nonpos hpq
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ht))]
    exact coeFn_zero_ae_eq_comp_smul hr c
  have hk (z : E) : heatKernel t z = r ^ Module.finrank ℝ E • heatKernel (r ^ 2 * t) (r • z) := by
    rw [heatKernel_mul_eq_mul_heatKernel_smul (sq_nonneg r), Real.sqrt_sq hr.le,
      inv_smul_smul₀ hr.ne', smul_eq_mul, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  filter_upwards [coeFn_heatConvolutionL hpq ht g,
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp
      (coeFn_heatConvolutionL hpq (mul_pos (sq_pos_of_pos hr) ht) f)] with x hx hy
  rw [hx, convolution_comp_dilation (lsmul ℝ ℝ) hr _ c hk hg x]
  dsimp only [Function.comp_apply] at hy
  rw [hy]
  congr 1
  field_simp

/-- For the Oseen operator, spatial dilation of the data introduces one extra factor of
`r`, in addition to the time change `t ↦ r²t`. -/
theorem coeFn_oseenConvolutionL_of_ae_eq_comp_smul (hpq : p ≤ q) (hr : 0 < r)
    {f g : Lp (E →L[ℝ] E) p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ c • f (r • x)) :
    oseenConvolutionL hpq t g =ᵐ[volume] fun x ↦
      (c * r) • oseenConvolutionL hpq (r ^ 2 * t) f (r • x) := by
  by_cases ht : 0 < t
  swap
  · rw [oseenConvolutionL_of_nonpos hpq (le_of_not_gt ht),
      oseenConvolutionL_of_nonpos hpq
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ht))]
    exact coeFn_zero_ae_eq_comp_smul hr (c * r)
  have hk (z : E) : oseenKernel t z =
      r ^ (Module.finrank ℝ E + 1) • oseenKernel (r ^ 2 * t) (r • z) := by
    rw [oseenKernel_sq_mul_smul hr ht, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hr.ne')]
  filter_upwards [coeFn_oseenConvolutionL hpq ht g,
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp
      (coeFn_oseenConvolutionL hpq (mul_pos (sq_pos_of_pos hr) ht) f)] with x hx hy
  have he := convolution_comp_dilation (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E))
    (k := oseenKernel t) (k' := oseenKernel (r ^ 2 * t)) (g := (g : E → E →L[ℝ] E))
    (f := (f : E → E →L[ℝ] E)) hr _ c hk hg x
  rw [hx, he]
  dsimp only [Function.comp_apply] at hy
  rw [hy]
  congr 1
  rw [pow_succ]
  field_simp

end TauCeti
