/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Time

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.GaltonWatson.Process
import TauCeti.Probability.Moments.Convex

/-!
# The scaled crossing times of the Sierpiński gasket and their Laplace transforms

The simple random walk on the level-`n` graph of the gasket needs on average `5 ^ n` steps to go
from the corner `p₀` to `p₁` or `p₂`. This file studies the crossing time divided by `5 ^ n`, the
random variable `scaledCrossingTime n`, and the laws that can arise as its limit in distribution as
`n → ∞`. In Barlow's construction of the Brownian motion on the gasket, the limit is the law of the
time that this process needs for the same crossing.

At every level the scaled crossing time has mean `1`, and its second moment
`1 + (3/5) (1 - 5 ^ (-n))` stays below `8/5`. Its Laplace transform is
`Ψ^[n] (exp (-u / 5 ^ n))`, for `Ψ(s) = s² / (4 - 3 s)` the generating function of the
crossing-time law, so that the transforms `Φ_n` of two consecutive levels satisfy
`Φ_(n+1)(5 u) = Ψ(Φ_n(u))`.

Both facts pass to a limit in distribution `Z`. The bound on the second moments prevents a loss of
mean, so `E[Z] = 1`, and the Laplace transform `Φ(u) = E[exp (-u Z)]` satisfies the functional
equation `Φ(5 u) = Φ(u)² / (4 - 3 Φ(u))` for `u ≥ 0` and has right derivative `-1` at `0`.

The second moment of `Z` is read off this equation. As `E[Z] = 1` and `E[Z²] < ∞`, the expansion
`Φ(u) = 1 - u + E[Z²] u² / 2 + o(u²)` holds as `u → 0⁺`, and comparing the coefficients of `u²` on
the two sides gives `25 E[Z²] / 2 = 16 + 5 E[Z²] / 2`, so `E[Z²] = 8/5`.

## Main results

* `TauCeti.SierpinskiGasket.integral_scaledCrossingTime`,
  `TauCeti.SierpinskiGasket.integral_scaledCrossingTime_sq`: the first two moments.
* `TauCeti.SierpinskiGasket.eLpNorm_two_scaledCrossingTime_le`: a bound in `L²` for all levels.
* `TauCeti.SierpinskiGasket.integral_exp_neg_mul_scaledCrossingTime`: the Laplace transform at
  level `n` is an iterate of `Ψ`.
* `TauCeti.SierpinskiGasket.integral_exp_neg_five_mul_scaledCrossingTime_succ`: the relation
  between the Laplace transforms at consecutive levels.
* `MeasureTheory.TendstoInDistribution.integral_eq_one_of_scaledCrossingTime`: a limit in
  distribution of the scaled crossing times has mean `1`.
* `MeasureTheory.TendstoInDistribution.integral_exp_neg_five_mul_of_scaledCrossingTime`: the
  functional equation of its Laplace transform.
* `MeasureTheory.TendstoInDistribution.hasDerivWithinAt_integral_exp_neg_of_scaledCrossingTime`:
  the right derivative of its Laplace transform at `0`.
* `MeasureTheory.TendstoInDistribution.integral_sq_eq_of_scaledCrossingTime`,
  `MeasureTheory.TendstoInDistribution.variance_eq_of_scaledCrossingTime`: it has second moment
  `8/5` and variance `3/5`.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, (2.11).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace TauCeti.SierpinskiGasket

/-! ### Moments of the scaled crossing time -/

/-- The scaled crossing time, for the walk started at `p₀`, has a second moment. -/
theorem memLp_two_scaledCrossingTime (n : ℕ) :
    MemLp (scaledCrossingTime n) 2 (walkLaw n (cornerVertex n 0)) := by
  rw [funext (scaledCrossingTime_def n)]
  simpa only [div_eq_mul_inv] using (memLp_two_crossingTime n).mul_const (5 ^ n : ℝ)⁻¹

/-- The scaled crossing time, for the walk started at `p₀`, has mean `1`. -/
theorem integral_scaledCrossingTime (n : ℕ) :
    ∫ ω, scaledCrossingTime n ω ∂walkLaw n (cornerVertex n 0) = 1 := by
  simp_rw [scaledCrossingTime_def]
  rw [integral_div, integral_crossingTime, div_self (by positivity)]

/-- The scaled crossing time, for the walk started at `p₀`, has second moment
`1 + (3/5) (1 - 5 ^ (-n))`. -/
theorem integral_scaledCrossingTime_sq (n : ℕ) :
    ∫ ω, scaledCrossingTime n ω ^ 2 ∂walkLaw n (cornerVertex n 0) =
      1 + 3 / 5 * (1 - (5 ^ n)⁻¹) := by
  have h := variance_eq_sub (memLp_two_crossingTime n)
  rw [variance_crossingTime, integral_crossingTime] at h
  simp only [Pi.pow_apply] at h
  simp_rw [scaledCrossingTime_def, div_pow]
  rw [integral_div, sub_eq_iff_eq_add.1 h.symm, show (25 : ℝ) = 5 * 5 by norm_num, mul_pow]
  field_simp
  ring

/-- The scaled crossing times, for the walks started at `p₀`, are bounded in `L²` by `√(8/5)`. -/
theorem eLpNorm_two_scaledCrossingTime_le (n : ℕ) :
    eLpNorm (scaledCrossingTime n) 2 (walkLaw n (cornerVertex n 0)) ≤
      ENNReal.ofReal √(8 / 5) := by
  rw [(memLp_two_scaledCrossingTime n).eLpNorm_two_eq_ofReal_sqrt_integral]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  rw [integral_scaledCrossingTime_sq]
  have : (0 : ℝ) < (5 ^ n)⁻¹ := by positivity
  linarith

/-! ### Laplace transforms -/

/-- The Laplace transform of the scaled crossing time of level `n`, for the walk started at `p₀`, is
the `n`-th iterate of the generating function of the crossing-time law, at `exp (-u / 5 ^ n)`. -/
theorem integral_exp_neg_mul_scaledCrossingTime (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (-(u * scaledCrossingTime n ω)) ∂walkLaw n (cornerVertex n 0) =
      (pgf id crossingLaw)^[n] (Real.exp (-(u / 5 ^ n))) := by
  have hs : |Real.exp (-(u / 5 ^ n))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  have h := HasLaw.pgf_eq (hasLaw_untopD_crossingTime n) (Real.exp (-(u / 5 ^ n)))
  rw [Measure.pgf_gwKernel_pow_apply n 1 hs, pow_one, pgf_def] at h
  rw [← h]
  congr with ω
  rw [scaledCrossingTime_def, ← Real.exp_natCast_mul]
  ring_nf

/-- **Laplace transforms at consecutive levels.** The transform at `5 u` for level `n + 1` is the
image of the transform at `u` for level `n` under `Ψ(s) = s² / (4 - 3 s)`, the generating function
of the crossing-time law. -/
theorem integral_exp_neg_five_mul_scaledCrossingTime_succ (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (-(5 * u * scaledCrossingTime (n + 1) ω)) ∂walkLaw (n + 1)
        (cornerVertex (n + 1) 0) =
      (∫ ω, Real.exp (-(u * scaledCrossingTime n ω)) ∂walkLaw n (cornerVertex n 0)) ^ 2 /
        (4 - 3 * ∫ ω, Real.exp (-(u * scaledCrossingTime n ω)) ∂walkLaw n (cornerVertex n 0)) := by
  have hle : |∫ ω, Real.exp (-(u * scaledCrossingTime n ω)) ∂walkLaw n (cornerVertex n 0)| ≤ 1 := by
    rw [abs_of_nonneg (integral_nonneg fun ω ↦ (Real.exp_pos _).le)]
    exact TauCeti.MeasureTheory.integral_exp_neg_le_one_of_ae_nonneg
      (.of_forall fun ω ↦ mul_nonneg hu (scaledCrossingTime_nonneg n ω))
  rw [← pgf_crossingLaw (hle.trans_lt (by norm_num)),
    integral_exp_neg_mul_scaledCrossingTime n hu,
    integral_exp_neg_mul_scaledCrossingTime (n + 1) (by positivity),
    ← Function.iterate_succ_apply' (pgf id crossingLaw), pow_succ', mul_div_mul_left _ _ (by simp)]

end TauCeti.SierpinskiGasket

/-! ### Limits in distribution -/

namespace MeasureTheory.TendstoInDistribution

open TauCeti.SierpinskiGasket

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}

/-- A limit in distribution of the scaled crossing times is almost surely nonnegative. -/
theorem ae_nonneg_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    ∀ᵐ ω ∂P, 0 ≤ Z ω :=
  h.ae_mem_of_isClosed isClosed_Ici
    (.of_forall fun n ↦ .of_forall fun ω ↦ scaledCrossingTime_nonneg n ω)

/-- **The limit keeps the mean.** A limit in distribution of the scaled crossing times has mean
`1`. -/
theorem integral_eq_one_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    ∫ ω, Z ω ∂P = 1 := by
  -- The second moments are bounded, so the means converge to the mean of the limit.
  have hlim := h.tendsto_integral_comp_of_bound continuous_id one_lt_two
    (M := Real.toNNReal √(8 / 5)) (.of_forall fun n ↦ by
      simpa only [ENNReal.ofReal_ofNat, Function.id_comp, ENNReal.ofNNReal_toNNReal] using
        eLpNorm_two_scaledCrossingTime_le n)
  simp only [id_eq, integral_scaledCrossingTime] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **The functional equation of the Laplace transform.** Let `Z` be a limit in distribution of the
scaled crossing times. Its Laplace transform `Φ(u) = E[exp (-u Z)]` satisfies
`Φ(5 u) = Φ(u)² / (4 - 3 Φ(u))` for `u ≥ 0`. The right-hand side is `Ψ(Φ(u))`, for `Ψ` the
generating function of the crossing-time law. -/
theorem integral_exp_neg_five_mul_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (-(5 * u * Z ω)) ∂P =
      (∫ ω, Real.exp (-(u * Z ω)) ∂P) ^ 2 / (4 - 3 * ∫ ω, Real.exp (-(u * Z ω)) ∂P) := by
  -- The transforms of the scaled crossing times converge to that of the limit.
  have hlim {v : ℝ} (hv : 0 ≤ v) :
      Tendsto (fun n ↦ ∫ ω, Real.exp (-(v * scaledCrossingTime n ω)) ∂walkLaw n (cornerVertex n 0))
        atTop (𝓝 (∫ ω, Real.exp (-(v * Z ω)) ∂P)) := by
    refine h.tendsto_integral_comp_of_bound (G := fun x ↦ Real.exp (-(v * x))) (by fun_prop)
      one_lt_two (M := 1) (.of_forall fun n ↦ ?_)
    refine (eLpNorm_le_of_ae_bound (C := 1) (by fun_prop) (.of_forall fun ω ↦ ?_)).trans (by simp)
    simpa using mul_nonneg hv (scaledCrossingTime_nonneg n ω)
  have hle : ∫ ω, Real.exp (-(u * Z ω)) ∂P ≤ 1 :=
    TauCeti.MeasureTheory.integral_exp_neg_le_one_of_ae_nonneg <|
      h.ae_nonneg_of_scaledCrossingTime.mono fun ω hω ↦ mul_nonneg hu hω
  refine tendsto_nhds_unique ((hlim (by positivity : 0 ≤ 5 * u)).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, integral_exp_neg_five_mul_scaledCrossingTime_succ _ hu]
  exact ((hlim hu).pow 2).div (((hlim hu).const_mul 3).const_sub 4) (by linarith)

/-- The Laplace transform `u ↦ E[exp (-u Z)]` of a limit in distribution `Z` of the scaled crossing
times has right derivative `-1` at `0`. -/
theorem hasDerivWithinAt_integral_exp_neg_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    HasDerivWithinAt (fun u ↦ ∫ ω, Real.exp (-(u * Z ω)) ∂P) (-1) (Ici 0) 0 := by
  have hmean := h.integral_eq_one_of_scaledCrossingTime
  have hint : Integrable Z P := .of_integral_ne_zero (by simp [hmean])
  have hexp : Integrable (fun ω ↦ Real.exp (1 * -Z ω)) P := by
    simpa only [one_mul] using TauCeti.MeasureTheory.integrable_exp_neg_of_ae_nonneg
      h.aemeasurable_limit h.ae_nonneg_of_scaledCrossingTime
  have hderiv := TauCeti.hasDerivWithinAt_mgf_zero hint.fun_neg one_pos hexp
  simp only [integral_neg, hmean] at hderiv
  refine hderiv.congr_of_mem (fun u _ ↦ ?_) self_mem_Ici
  simp only [mgf, mul_neg]

/-- A limit in distribution of the scaled crossing times has a second moment. -/
theorem memLp_two_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    MemLp Z 2 P := by
  simpa using h.memLp_comp_of_bound continuous_id (p := 2) (M := Real.toNNReal √(8 / 5))
    (.of_forall fun n ↦ by
      simpa only [ENNReal.ofReal_ofNat, Function.id_comp, ENNReal.ofNNReal_toNNReal] using
        eLpNorm_two_scaledCrossingTime_le n)

/-- **The second moment of the scaling limit.** A limit in distribution of the scaled crossing times
has second moment `8/5`, the limit of their second moments. -/
theorem integral_sq_eq_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    ∫ ω, Z ω ^ 2 ∂P = 8 / 5 := by
  -- `a u = (Φ(u) - 1 + u) / u ^ 2` tends to half the second moment, for `Φ` the Laplace transform.
  set a : ℝ → ℝ := fun u ↦ ((∫ ω, Real.exp (-(u * Z ω)) ∂P) - 1 + u) / u ^ 2 with ha
  have hlim : Tendsto a (𝓝[>] 0) (𝓝 ((∫ ω, Z ω ^ 2 ∂P) / 2)) := by
    have hexp : Integrable (fun ω ↦ Real.exp (1 * -Z ω)) P := by
      simpa only [one_mul] using TauCeti.MeasureTheory.integrable_exp_neg_of_ae_nonneg
        h.aemeasurable_limit h.ae_nonneg_of_scaledCrossingTime
    simpa [ha, mgf, integral_neg, h.integral_eq_one_of_scaledCrossingTime] using
      h.memLp_two_of_scaledCrossingTime.neg.tendsto_mgf_sub_sub_div_sq_nhdsGT_zero one_pos hexp
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim5 : Tendsto (fun u ↦ a (5 * u)) (𝓝[>] 0) (𝓝 ((∫ ω, Z ω ^ 2 ∂P) / 2)) := by
    refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hu.const_mul 5, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with u hu0
    exact mul_pos (by norm_num) (mem_Ioi.1 hu0)
  -- The functional equation in terms of `a`, divided by `u ^ 2`.
  have heq : ∀ᶠ u in 𝓝[>] (0 : ℝ), 16 + 5 * a u - 25 * a (5 * u) =
      u * (75 * a (5 * u) + 17 * a u) - u ^ 2 * (75 * (a u * a (5 * u)) + a u ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with u hu0
    have hu0 : 0 < u := hu0
    have hΦ (v : ℝ) (hv : 0 < v) :
        ∫ ω, Real.exp (-(v * Z ω)) ∂P = 1 - v + a v * v ^ 2 := by
      rw [ha]
      field_simp
      ring
    have hle : ∫ ω, Real.exp (-(u * Z ω)) ∂P ≤ 1 :=
      TauCeti.MeasureTheory.integral_exp_neg_le_one_of_ae_nonneg <|
        h.ae_nonneg_of_scaledCrossingTime.mono fun ω hω ↦ mul_nonneg hu0.le hω
    have hfe := h.integral_exp_neg_five_mul_of_scaledCrossingTime hu0.le
    rw [eq_div_iff (by linarith), hΦ u hu0, hΦ (5 * u) (by positivity)] at hfe
    refine mul_left_cancel₀ (pow_pos hu0 2).ne' ?_
    linear_combination -hfe
  have hL := ((hlim.const_mul 5).const_add 16).sub (hlim5.const_mul 25)
  have hR := (hu.mul ((hlim5.const_mul 75).add (hlim.const_mul 17))).sub
    ((hu.pow 2).mul (((hlim.mul hlim5).const_mul 75).add (hlim.pow 2)))
  have := tendsto_nhds_unique (hL.congr' heq) hR
  linarith

/-- A limit in distribution of the scaled crossing times has variance `3/5`. -/
theorem variance_eq_of_scaledCrossingTime
    (h : TendstoInDistribution scaledCrossingTime atTop Z
      (fun n ↦ walkLaw n (cornerVertex n 0)) P) :
    Var[Z; P] = 3 / 5 := by
  rw [variance_eq_sub h.memLp_two_of_scaledCrossingTime, h.integral_eq_one_of_scaledCrossingTime]
  simp only [Pi.pow_apply, h.integral_sq_eq_of_scaledCrossingTime]
  norm_num

end MeasureTheory.TendstoInDistribution
