/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.SpecialFunctions.Complex.Log.OneAddPow
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The central limit theorem for characteristic functions, rescaled

Mathlib's `ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow` states that the characteristic
function `ψ` of a real random variable with mean `0` and second moment `1` satisfies
`ψ(t / √n)ⁿ → exp (-t² / 2)`. Applied at `σ u`, this says that `ψ(σ u / √n)ⁿ` tends to the
characteristic function of the centred normal law of variance `σ²` at `u`; this is the form in
which the limit enters the Fourier-analytic proofs of local limit theorems, after the summands
`X - m` are written as `σ Z` for a standardized `Z`.

The rows of a triangular array have summands whose law varies with the row. If the variances
converge to `v` and the third absolute central moments stay bounded, the third-order Taylor bound
gives the same limit: with `φᵢ`, `mᵢ` the characteristic function and mean of the summands of row
`i` and `Nᵢ → ∞` their number, `(φᵢ(u / √Nᵢ) exp (-i u mᵢ / √Nᵢ))^Nᵢ → exp (-v u² / 2)`.

## Main results

* `TauCeti.Probability.tendsto_charFun_mul_div_sqrt_pow`: `ψ(σ u / √n)ⁿ` tends to
  `charFun (gaussianReal 0 σ²) u`.
* `TauCeti.Probability.tendsto_charFun_mul_exp_neg_pow_of_integral_abs_pow_three_le`: the version
  for triangular arrays with convergent variances and bounded third absolute central moments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The central limit theorem for characteristic functions, rescaled: if `Z` has mean `0` and
second moment `1` and `ψ` is the characteristic function of its law, then `ψ(σ u / √n)ⁿ` tends to
the characteristic function `exp (-σ² u² / 2)` of the centred normal law of variance `σ²`. -/
theorem tendsto_charFun_mul_div_sqrt_pow {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (h0 : P[Z] = 0)
    (h1 : P[Z ^ 2] = 1) (σ u : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map Z) (σ * (u / √n)) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 (σ ^ 2).toNNReal) u)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  convert tendsto_charFun_inv_sqrt_mul_pow hZ h0 h1 (σ * u) using 3 with n
  · ring_nf
  · push_cast
    ring_nf

/-- **The central limit theorem for characteristic functions of a triangular array.** Let `μ i`
be probability laws on `ℝ` with means `mᵢ`, variances converging to `v`, and third absolute
central moments eventually finite and at most `C`, and let `N i → ∞`. If `φᵢ` is the characteristic
function of `μ i`, then `(φᵢ(u / √Nᵢ) exp (-i (u / √Nᵢ) mᵢ))^Nᵢ` tends to the characteristic
function `exp (-v u² / 2)` of the centred normal law of variance `v`. -/
theorem tendsto_charFun_mul_exp_neg_pow_of_integral_abs_pow_three_le {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {v : ℝ≥0} (hvar : Tendsto (fun i ↦ Var[id; μ i]) l (𝓝 v))
    (hmem : ∀ᶠ i in l, MemLp id 3 (μ i)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ x, |x - ∫ y, y ∂μ i| ^ 3 ∂μ i ≤ C) (u : ℝ) :
    Tendsto (fun i ↦ (charFun (μ i) (u / √(N i)) *
      cexp (-(↑(u / √(N i)) * ∫ x, x ∂μ i) * I)) ^ N i) l (𝓝 (charFun (gaussianReal 0 v) u)) := by
  set χ : ι → ℂ := fun i ↦ charFun (μ i) (u / √(N i)) *
    cexp (-(↑(u / √(N i)) * ∫ x, x ∂μ i) * I)
  have hsqrt : Tendsto (fun i ↦ (√(N i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  -- The Taylor remainder, multiplied by `N`, is at most `|u|³ C / (6 √N)`.
  have hrem : Tendsto (fun i ↦ (N i : ℂ) * (χ i - (1 - ((u / √(N i) : ℝ) : ℂ) ^ 2 *
      Var[id; μ i] / 2))) l (𝓝 0) := by
    have hbound : Tendsto (fun i ↦ |u| ^ 3 * C / 6 * (√(N i : ℝ))⁻¹) l (𝓝 0) := by
      simpa using hsqrt.const_mul (|u| ^ 3 * C / 6)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hmem, hC, hN.eventually_ne_atTop 0] with i hi hCi hNi
    have hs : 0 < √(N i : ℝ) := Real.sqrt_pos.2 (by positivity)
    rw [norm_mul, Complex.norm_natCast]
    calc (N i : ℝ) * ‖χ i - (1 - ((u / √(N i) : ℝ) : ℂ) ^ 2 * Var[id; μ i] / 2)‖
        ≤ N i * (|u / √(N i)| ^ 3 * C / 6) := by
          gcongr
          exact (hi.norm_charFun_mul_exp_neg_sub_le_cube _).trans (by gcongr)
      _ = |u| ^ 3 * C / 6 * (√(N i : ℝ))⁻¹ := by
          nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg (N i))]
          rw [abs_div, abs_of_pos hs]
          field_simp
  have hmain : Tendsto (fun i ↦ (N i : ℂ) * (χ i - 1)) l (𝓝 (-(v * u ^ 2 / 2 : ℂ))) := by
    have h := hrem.sub (((continuous_ofReal.tendsto _).comp hvar).mul_const ((u : ℂ) ^ 2 / 2))
    rw [zero_sub, ← mul_div_assoc] at h
    refine h.congr' ((hN.eventually_ne_atTop 0).mono fun i hNi ↦ ?_)
    have hs : ((√(N i : ℝ) : ℝ) : ℂ) ^ 2 = N i := by
      rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast]
    have hN0 : (N i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hNi
    simp only [Function.comp_apply, ofReal_div, div_pow, hs]
    field_simp
    ring
  have h := Complex.tendsto_one_add_pow_exp_of_tendsto_mul hN hmain
  rw [charFun_gaussianReal]
  convert h using 2 with i
  · rw [add_sub_cancel]
  · push_cast
    ring_nf

end TauCeti.Probability
