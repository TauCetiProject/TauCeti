/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
-- Proof-only: the heat kernel at time `1 / (4π²)` as the Gaussian kernel, `TauCeti.heatKernel`.
import TauCeti.Analysis.PDE.HeatKernel.Basic
-- Proof-only: approximate identities at Lebesgue values,
-- `TauCeti.tendsto_convolution_dilation_of_memLp`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.ApproximateIdentity

/-!
# Gaussian regularizations at Lebesgue values

On a finite-dimensional real inner product space `V` of dimension `n`, the Gaussian
regularizations of an integrable function `f : V → E` at `x` are

`∫ (π c)^(n/2) exp(-π² c ‖x - w‖²) f(w) dw`, for `c → ∞`.

This file shows that they converge to every *Lebesgue value* `v` of `f` at `x`, that is, every `v`
for which the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`. This extends
Mathlib's `Real.tendsto_integral_gaussian_smul'`, which treats points of continuity.

## Main results

* `MeasureTheory.Integrable.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub`: the
  Gaussian regularizations of an integrable function converge to its Lebesgue value at a point.

## References

The kernel is the heat kernel `TauCeti.heatKernel` at time `1 / (4π²)`, a radially decreasing
kernel of unit mass, and its regularizations are its `L¹`-normalized dilations by `c^(-1/2)`.
Hence `TauCeti.tendsto_convolution_dilation_of_memLp` applies. The Gaussian expression is the one
in Mathlib's `Real.tendsto_integral_gaussian_smul'`. See also T. Hytönen, J. van Neerven,
M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*, Section 2.4.
-/

public section

open MeasureTheory Filter Metric Module Real Topology
open scoped ENNReal

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The `L¹`-normalized dilation by `√c` of the heat kernel at time `1 / (4π²)` is the Gaussian
`(π c)^(n/2) exp(-π² c ‖y‖²)`. -/
private theorem sqrt_pow_mul_heatKernel_smul_eq {c : ℝ} (hc : 0 < c) (y : V) :
    √c ^ finrank ℝ V * TauCeti.heatKernel (4 * π ^ 2)⁻¹ (√c • y) =
      (π * c) ^ (finrank ℝ V / 2 : ℝ) * Real.exp (-π ^ 2 * c * ‖y‖ ^ 2) := by
  have h := TauCeti.heatKernel_mul_eq_mul_heatKernel_smul (s := (4 * π ^ 2)⁻¹)
    (inv_nonneg.2 hc.le) y
  rw [sqrt_inv, inv_inv] at h
  have h₁ : 4 * π * (c⁻¹ * (4 * π ^ 2)⁻¹) = (π * c)⁻¹ := by
    field_simp
  have h₂ : -‖y‖ ^ 2 / (4 * (c⁻¹ * (4 * π ^ 2)⁻¹)) = -π ^ 2 * c * ‖y‖ ^ 2 := by
    field_simp
  rw [← h, TauCeti.heatKernel_apply, h₁, h₂, inv_rpow (by positivity), ← rpow_neg (by positivity),
    neg_div, neg_neg]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {f : V → E}

/-- **Gaussian regularizations converge at Lebesgue values.** Let `f` be integrable and let `v`
be a Lebesgue value of `f` at `x`, that is, the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to
zero as `r → 0⁺`. Then the Gaussian regularizations of `f` at `x` tend to `v`. This extends
Mathlib's `Real.tendsto_integral_gaussian_smul'` from points of continuity to Lebesgue values. -/
theorem MeasureTheory.Integrable.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub
    (hf : Integrable f) {x : V} {v : E}
    (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun c : ℝ ↦
      ∫ w : V, ((π * c) ^ (finrank ℝ V / 2 : ℝ) * Real.exp (-π ^ 2 * c * ‖x - w‖ ^ 2)) • f w)
      atTop (𝓝 v) := by
  -- The heat kernel at time `t₀ = 1 / (4π²)` is its own radially decreasing majorant.
  set t₀ : ℝ := (4 * π ^ 2)⁻¹ with ht₀_def
  have ht₀ : 0 < t₀ := by positivity
  set ρ : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal ((4 * π * t₀) ^ (-(finrank ℝ V : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t₀)))
  have hρ : AntitoneOn ρ (Set.Ici 0) := fun s hs t _ hst ↦ by
    simp only [ρ]
    gcongr
  have hρK (y : V) : ρ ‖y‖ = ‖TauCeti.heatKernel t₀ y‖ₑ := by
    rw [Real.eNorm_of_nonneg (TauCeti.heatKernel_pos ht₀ y).le, TauCeti.heatKernel_apply]
  have hK := TauCeti.integrable_heatKernel (E := V) ht₀
  have hmass : ∫⁻ y : V, ρ ‖y‖ ≠ ∞ := by
    simpa only [hρK] using hK.hasFiniteIntegral.ne
  have A := TauCeti.tendsto_convolution_dilation_of_memLp (𝕜 := ℝ) hρ hmass
    hK.aestronglyMeasurable (.of_forall fun y ↦ (hρK y).ge) le_rfl
    (memLp_one_iff_integrable.2 hf) hv
  rw [TauCeti.integral_heatKernel ht₀, one_smul] at A
  -- Dilate by `ε = c^(-1/2)`; the dilated kernel is the Gaussian.
  have B : Tendsto (fun c : ℝ ↦ (√c)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_sqrt_atTop
  refine (A.comp B).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  simp only [Function.comp_apply, inv_pow, inv_inv, convolution_lsmul_swap, smul_eq_mul,
    ht₀_def, sqrt_pow_mul_heatKernel_smul_eq hc]
