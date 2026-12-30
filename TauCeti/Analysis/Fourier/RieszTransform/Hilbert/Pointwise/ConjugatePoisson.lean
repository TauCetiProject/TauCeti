/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Conjugate
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Conjugate Poisson integrals and truncated Hilbert transforms

For `f ∈ Lᵖ`, `1 ≤ p < ∞`, the conjugate Poisson integral `Q_y ∗ f` at height `y` and the Hilbert
transform `H^{(y)} f` truncated at `y` have the difference `o(1)` in `Lᵖ` as `y → 0⁺`. Indeed, the
difference of the kernels `Q_y(t)` and `(π t)⁻¹ 1_{|t| > y}` is `y⁻¹ ψ(t / y)` for an odd
integrable function `ψ`, and convolution with such dilations tends to `(∫ ψ) f = 0`.

## Main results

* `TauCeti.tendsto_eLpNorm_conjugatePoisson_sub_hilbertTruncated`: `‖Q_y ∗ f - H^{(y)} f‖_p → 0` as
  `y → 0⁺`, for `f ∈ Lᵖ` with values in a real normed space and `1 ≤ p < ∞`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Theorem 5.1.5, p. 318.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal

namespace TauCeti

/-- The difference of the conjugate Poisson kernel `Q_y` and the Hilbert kernel `(π t)⁻¹` cut off at
`|t| ≤ y`. -/
private noncomputable def conjugatePoissonSubHilbertKernel (y t : ℝ) : ℝ :=
  conjugatePoissonKernel y t - {t : ℝ | y < |t|}.indicator (fun t ↦ (Real.pi * t)⁻¹) t

private theorem conjugatePoissonSubHilbertKernel_neg (y t : ℝ) :
    conjugatePoissonSubHilbertKernel y (-t) = -conjugatePoissonSubHilbertKernel y t := by
  simp only [conjugatePoissonSubHilbertKernel, conjugatePoissonKernel_neg, indicator_apply,
    mem_ofPred_eq, abs_neg, mul_neg, inv_neg]
  split_ifs <;> ring

/-- The kernel at height `y` is the dilation by `y` of the kernel at height one. -/
private theorem inv_mul_conjugatePoissonSubHilbertKernel_one {y : ℝ} (hy : 0 < y) (t : ℝ) :
    y⁻¹ * conjugatePoissonSubHilbertKernel 1 (y⁻¹ * t) = conjugatePoissonSubHilbertKernel y t := by
  have hset : 1 < |y⁻¹ * t| ↔ y < |t| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hy), ← div_eq_inv_mul, one_lt_div hy]
  simp only [conjugatePoissonSubHilbertKernel, conjugatePoissonKernel_def, indicator_apply,
    mem_ofPred_eq, hset, mul_sub]
  congr 1
  · field_simp
  · split_ifs
    · field_simp
    · rw [mul_zero]

private theorem abs_conjugatePoissonSubHilbertKernel_one_le (t : ℝ) :
    |conjugatePoissonSubHilbertKernel 1 t| ≤ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  rw [conjugatePoissonSubHilbertKernel, conjugatePoissonKernel_def, indicator_apply]
  split_ifs with ht
  · have ht1 : 1 < |t| := ht
    have ht0 : t ≠ 0 := abs_pos.1 (one_pos.trans ht1)
    have h : Real.pi⁻¹ * (t / (t ^ 2 + 1 ^ 2)) - (Real.pi * t)⁻¹ =
        -(Real.pi⁻¹ * ((1 + t ^ 2)⁻¹ * t⁻¹)) := by
      field_simp
      ring
    rw [h, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos),
      abs_of_pos (inv_pos.2 h1), abs_inv]
    gcongr
    exact mul_le_of_le_one_right (inv_nonneg.2 h1.le) (inv_le_one_of_one_le₀ ht1.le)
  · have ht1 : |t| ≤ 1 := not_lt.1 ht
    rw [sub_zero, one_pow, add_comm, abs_mul, abs_div, abs_of_pos (inv_pos.2 Real.pi_pos),
      abs_of_pos h1, div_eq_inv_mul]
    gcongr
    exact mul_le_of_le_one_right (inv_nonneg.2 h1.le) ht1

private theorem integrable_conjugatePoissonSubHilbertKernel_one :
    Integrable (conjugatePoissonSubHilbertKernel 1) := by
  refine (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).mono' ?_
    (.of_forall abs_conjugatePoissonSubHilbertKernel_one_le)
  exact ((measurable_conjugatePoissonKernel 1).sub ((by fun_prop : Measurable _).indicator
    (measurableSet_lt measurable_const (by fun_prop)))).aestronglyMeasurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Conjugate Poisson integrals against truncations in `Lᵖ`.** For `f ∈ Lᵖ`, `1 ≤ p < ∞`, the
difference of the conjugate Poisson integral `∫ Q_y(x - t) f(t) dt` and the truncated Hilbert
transform `H^{(y)} f (x)` tends to `0` in `Lᵖ` as `y → 0⁺`. -/
theorem tendsto_eLpNorm_conjugatePoisson_sub_hilbertTruncated {f : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) :
    Tendsto (fun y ↦ eLpNorm (fun x ↦ (∫ t, conjugatePoissonKernel y (x - t) • f t) -
      hilbertTruncated f y x) p volume) (𝓝[>] 0) (𝓝 0) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [hilbertTruncated_def, integral_of_not_completeSpace hE]
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hψ := integrable_conjugatePoissonSubHilbertKernel_one
  have h := tendsto_eLpNorm_convolution_comp_inv_smul_sub hp' hψ hf
  rw [integral_eq_zero_of_odd (.of_forall (conjugatePoissonSubHilbertKernel_neg 1)), zero_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hker : (fun t : ℝ ↦ (y ^ Module.finrank ℝ ℝ)⁻¹ •
      conjugatePoissonSubHilbertKernel 1 (y⁻¹ • t)) = conjugatePoissonSubHilbertKernel y := by
    funext t
    rw [Module.finrank_self, pow_one, smul_eq_mul, smul_eq_mul,
      inv_mul_conjugatePoissonSubHilbertKernel_one hy]
  have hψy : Integrable (conjugatePoissonSubHilbertKernel y) :=
    hker ▸ hψ.inv_pow_finrank_smul_comp_inv_smul y
  rw [hker, sub_zero]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hψy.ae_convolution_exists_of_memLp (ContinuousLinearMap.lsmul ℝ ℝ) hf hp]
    with x hx
  have hH : Integrable fun t ↦
      {t : ℝ | y < |t|}.indicator (fun t ↦ (Real.pi * t)⁻¹) t • f (x - t) := by
    have := integrableOn_inv_sub_smul_iff_integrableOn_hilbertKernel.1
      (integrableOn_inv_sub_smul_of_memLp hp hp' hf x hy)
    simpa only [indicator_smul_left] using
      this.integrable_indicator (measurableSet_lt measurable_const (by fun_prop))
  have hx' : Integrable fun t ↦ conjugatePoissonSubHilbertKernel y t • f (x - t) := hx.integrable
  have hQ : ∫ t, conjugatePoissonKernel y (x - t) • f t =
      ∫ t, conjugatePoissonKernel y t • f (x - t) := by
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel]
  rw [convolution_def, hQ, hilbertTruncated_eq_integral_hilbertKernel,
    ← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  simp only [indicator_smul_left, ContinuousLinearMap.lsmul_apply]
  rw [eq_sub_iff_add_eq, ← integral_add hx' hH]
  simp only [conjugatePoissonSubHilbertKernel, ← add_smul, sub_add_cancel]

end TauCeti
