/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric Brownian motion with time-dependent coefficients

For a pre-Brownian motion `B`, an initial value `s`, and deterministic drift `μ` and
volatility `σ` with `σ` square integrable on every finite horizon, the process

`S_t = s * exp (∫₀ᵗ (μ_u - σ_u² / 2) du + ∫₀ᵗ σ_u dB_u)`

(`ProbabilityTheory.IsPreBrownianReal.timeDependentGeometricBrownianMotion`) is the explicit
solution of the linear stochastic differential equation `dS_t = μ_t S_t dt + σ_t S_t dB_t`.
Here `∫₀ᵗ σ dB` is the deterministic Wiener integral, a Gaussian `L²` class; the process uses
its chosen representative at each time. That `S` solves the differential equation requires
Itô calculus and is not proved here. For constant coefficients `S` agrees almost surely with
`TauCeti.Probability.geometricBrownianMotion` at every time, and that process is a strong solution
if `B` is progressive with almost surely continuous paths
(`TauCeti.Probability.IsFilteredPreBrownianReal.isStrongSolution_geometricBrownianMotion`).

For `s > 0`, `log S_t` is Gaussian with mean `log s + ∫₀ᵗ (μ - σ² / 2)` and variance
`∫₀ᵗ σ²`, so `S_t` is log-normal. Every real absolute moment is
`E|S_t|^q = |s|^q exp (q ∫₀ᵗ μ + q (q - 1) / 2 ∫₀ᵗ σ²)`, and it factors as
`E|ξ|^q` times the same exponential when the initial value `ξ` is random and known at time
zero. Relative to a filtration for which `B` is Brownian, the conditional expectation of
`S_t` at an earlier time `u` is `exp (∫ᵤᵗ μ) S_u`; with `μ` equal to a deterministic short rate
this is the martingale property of the discounted asset.

No moment of the initial value, positivity of `σ` or regularity of `μ` beyond integrability
is assumed. Since the Wiener integral is defined up to null sets and no completeness of the
filtration is assumed, adaptedness of the chosen representatives is not asserted.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.timeDependentGeometricBrownianMotion`: the process.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_log_timeDependentGeometricBrownianMotion`:
  the Gaussian law of `log S_t`.
* `ProbabilityTheory.IsPreBrownianReal.integral_abs_rpow_timeDependentGeometricBrownianMotion`:
  the absolute moments of every real order.
* `ProbabilityTheory.IsPreBrownianReal.timeDependentGeometricBrownianMotion_const_ae_eq`: agreement
  with geometric Brownian motion for constant coefficients.
* `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_timeDependentGeometricBrownianMotion`:
  `E[S_t | ℱ_u] = exp (∫ᵤᵗ μ) S_u`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_exp_wienerIntegral_toLp`: for `S ≤ T` and
  `u` square integrable on `(0, T]`, the conditional expectation of `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)`
  given `ℱ S` is `exp (∫₀ˢ u dB - ½ ∫₀ˢ u²)`.
* `IsFilteredPreBrownianReal.integral_abs_rpow_timeDependentGeometricBrownianMotion_random_initial`:
  absolute moments for an initial value known at time zero.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6, for linear stochastic differential equations.
* S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004,
  §4.4, for generalized geometric Brownian motion and Itô integrals of deterministic
  integrands.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {μ σ : ℝ≥0 → ℝ}

/-- The drift integral `∫₀ᵀ (μ - σ² / 2)` splits as `∫₀ᵀ μ - (∫₀ᵀ σ²) / 2`. -/
private theorem integral_sub_sq_div_two {T : ℝ≥0} (hμ : Integrable μ (timeMeasure T))
    (hσ : MemLp σ 2 (timeMeasure T)) :
    ∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure T =
      (∫ u, μ u ∂timeMeasure T) - (∫ u, σ u ^ 2 ∂timeMeasure T) / 2 := by
  rw [integral_sub hμ (hσ.integrable_sq.div_const 2), integral_div]

end TauCeti.Probability

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {s : ℝ} {μ σ : ℝ≥0 → ℝ}

/-- **Geometric Brownian motion with time-dependent coefficients.** For deterministic drift
`μ` and volatility `σ`, square integrable on every horizon, this is
`S_t = s * exp (∫₀ᵗ (μ_u - σ_u² / 2) du + ∫₀ᵗ σ_u dB_u)`, where `∫₀ᵗ σ dB` is the
chosen representative of the Wiener integral of `σ` on `(0,t]`. The drift integral is a
Bochner integral; results about its value assume that `μ` is integrable. -/
def timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s : ℝ) (μ σ : ℝ≥0 → ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s * exp ((∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t) + hB.wienerIntegral t ((hσ t).toLp σ) ω)

/-- The defining formula of `timeDependentGeometricBrownianMotion`. -/
theorem timeDependentGeometricBrownianMotion_def (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω =
      s * exp ((∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t) +
        hB.wienerIntegral t ((hσ t).toLp σ) ω) := (rfl)

/-- At each fixed time, the chosen representative of the process is measurable. -/
@[fun_prop]
theorem measurable_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    Measurable (hB.timeDependentGeometricBrownianMotion s μ σ hσ t) := by
  unfold timeDependentGeometricBrownianMotion
  exact measurable_const.mul (measurable_exp.comp
    (measurable_const.add (Lp.stronglyMeasurable _).measurable))

/-- The process is almost everywhere measurable for any sub-sigma-algebra making the
Brownian values up to the horizon almost everywhere measurable. -/
theorem aestronglyMeasurable_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (s : ℝ) (μ σ : ℝ≥0 → ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {t : ℝ≥0}
    (hBm : ∀ u ≤ t, AEStronglyMeasurable[m] (B u) P) :
    AEStronglyMeasurable[m] (hB.timeDependentGeometricBrownianMotion s μ σ hσ t) P := by
  unfold timeDependentGeometricBrownianMotion
  exact (continuous_const.mul (continuous_exp.comp (continuous_const.add continuous_id)))
    |>.comp_aestronglyMeasurable (hB.aestronglyMeasurable_wienerIntegral hm hBm _)

/-- Scaling the initial value scales the whole process. -/
theorem timeDependentGeometricBrownianMotion_mul_left (hB : IsPreBrownianReal B P) (c s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    hB.timeDependentGeometricBrownianMotion (c * s) μ σ hσ t ω =
      c * hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω := by
  simp only [timeDependentGeometricBrownianMotion_def, mul_assoc]

/-- A zero initial value gives the zero process. -/
@[simp]
theorem timeDependentGeometricBrownianMotion_zero_left (hB : IsPreBrownianReal B P)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    hB.timeDependentGeometricBrownianMotion 0 μ σ hσ t ω = 0 := by
  simp [timeDependentGeometricBrownianMotion_def]

/-- The process vanishes exactly when its initial value vanishes. -/
@[simp]
theorem timeDependentGeometricBrownianMotion_eq_zero_iff (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω = 0 ↔ s = 0 := by
  simp [timeDependentGeometricBrownianMotion_def, (exp_pos _).ne']

/-- The process is positive exactly when its initial value is positive. -/
@[simp]
theorem timeDependentGeometricBrownianMotion_pos_iff (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    0 < hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω ↔ 0 < s := by
  rw [timeDependentGeometricBrownianMotion_def, mul_pos_iff_of_pos_right (exp_pos _)]

/-- Taking absolute values replaces the initial value by its absolute value. -/
@[simp]
theorem abs_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    |hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω| =
      hB.timeDependentGeometricBrownianMotion |s| μ σ hσ t ω := by
  simp only [timeDependentGeometricBrownianMotion_def, abs_mul, abs_of_pos (exp_pos _)]

/-- For a positive initial value, the process is positive at every time and sample point. -/
theorem timeDependentGeometricBrownianMotion_pos (hB : IsPreBrownianReal B P) (hs : 0 < s)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    0 < hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω :=
  mul_pos hs (exp_pos _)

/-- The process starts almost surely at its initial value. -/
theorem ae_timeDependentGeometricBrownianMotion_zero (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) :
    ∀ᵐ ω ∂P, hB.timeDependentGeometricBrownianMotion s μ σ hσ 0 ω = s := by
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  rw [timeDependentGeometricBrownianMotion_def, wienerIntegral_zero, hω]
  simp

/-- From time `u` to time `t` the process is multiplied by the exponential of the increments
of the drift integral and of the Wiener integral. -/
theorem timeDependentGeometricBrownianMotion_eq_mul (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (u t : ℝ≥0) (ω : Ω) :
    hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω =
      hB.timeDependentGeometricBrownianMotion s μ σ hσ u ω *
        exp ((∫ v, (μ v - σ v ^ 2 / 2) ∂timeMeasure t) -
            (∫ v, (μ v - σ v ^ 2 / 2) ∂timeMeasure u) +
          (hB.wienerIntegral t ((hσ t).toLp σ) ω - hB.wienerIntegral u ((hσ u).toLp σ) ω)) := by
  rw [timeDependentGeometricBrownianMotion_def, timeDependentGeometricBrownianMotion_def,
    mul_assoc, ← exp_add]
  ring_nf

/-- Every real power of the process factors into a power of its initial value and an
exponential of an affine function of the Wiener integral, even for signed initial values. -/
theorem rpow_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s q : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω ^ q =
      s ^ q * exp (q * (∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t) +
        q * hB.wienerIntegral t ((hσ t).toLp σ) ω) := by
  rw [timeDependentGeometricBrownianMotion_def, mul_comm s,
    Real.mul_rpow_of_nonneg_left (exp_pos _).le, ← exp_mul, mul_comm _ q, mul_add, mul_comm]

/-- An absolute power of the process is `|s| ^ q` times an exponential of an affine function
of the Wiener integral. This holds for every initial value and every real exponent. -/
theorem abs_rpow_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s q : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) (ω : Ω) :
    |hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω| ^ q =
      |s| ^ q * exp (q * (∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t) +
        q * hB.wienerIntegral t ((hσ t).toLp σ) ω) := by
  rw [abs_timeDependentGeometricBrownianMotion, rpow_timeDependentGeometricBrownianMotion]

/-- **The Gaussian law of the logarithm.** For `s > 0`, `log S_t` is Gaussian with mean
`log s + ∫₀ᵗ (μ - σ² / 2)` and variance `∫₀ᵗ σ²`. -/
theorem hasLaw_log_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P)
    (hs : 0 < s) (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    HasLaw (fun ω ↦ log (hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω))
      (gaussianReal (log s + ∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t)
        (∫ u, σ u ^ 2 ∂timeMeasure t).toNNReal) P := by
  have hS : (fun ω ↦ log (hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω)) =
      (· + (log s + ∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t)) ∘
        hB.wienerIntegral t ((hσ t).toLp σ) := by
    ext ω
    rw [timeDependentGeometricBrownianMotion_def, log_mul hs.ne' (exp_pos _).ne', log_exp,
      Function.comp_apply]
    ring
  rw [hS]
  refine (HasLaw.comp ⟨by fun_prop, ?_⟩ (hB.hasLaw_wienerIntegral_toLp (hσ t)))
  rw [gaussianReal_map_add_const, zero_add]

/-- **The law of geometric Brownian motion with time-dependent coefficients.** For `s > 0`,
`S_t` is log-normal with log-mean `log s + ∫₀ᵗ (μ - σ² / 2)` and log-variance `∫₀ᵗ σ²`. -/
theorem hasLaw_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (hs : 0 < s)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    HasLaw (hB.timeDependentGeometricBrownianMotion s μ σ hσ t)
      (logNormalMeasure (log s + ∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t)
        (∫ u, σ u ^ 2 ∂timeMeasure t).toNNReal) P := by
  have hS : hB.timeDependentGeometricBrownianMotion s μ σ hσ t =
      exp ∘ fun ω ↦ log (hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω) := by
    ext ω
    rw [Function.comp_apply, exp_log (hB.timeDependentGeometricBrownianMotion_pos hs μ σ hσ t ω)]
  rw [hS, logNormalMeasure_map_exp]
  exact HasLaw.comp ⟨by fun_prop, rfl⟩
    (hB.hasLaw_log_timeDependentGeometricBrownianMotion hs μ σ hσ t)

/-- Every real power of the process is integrable, including for signed initial values. -/
theorem integrable_rpow_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P)
    (s q : ℝ) (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    Integrable (fun ω ↦ hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω ^ q) P := by
  simp_rw [rpow_timeDependentGeometricBrownianMotion, exp_add]
  exact ((hB.integrable_exp_mul_wienerIntegral t ((hσ t).toLp σ) q).const_mul _).const_mul _

/-- **Real moments of geometric Brownian motion with time-dependent coefficients.** The
formula holds for every real initial value and exponent, using real powers for signed values. -/
theorem integral_rpow_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P)
    (s q : ℝ) {μ σ : ℝ≥0 → ℝ} (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {t : ℝ≥0}
    (hμ : Integrable μ (timeMeasure t)) :
    ∫ ω, hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω ^ q ∂P =
      s ^ q * exp (q * (∫ u, μ u ∂timeMeasure t) +
        q * (q - 1) * (∫ u, σ u ^ 2 ∂timeMeasure t) / 2) := by
  simp_rw [rpow_timeDependentGeometricBrownianMotion, exp_add, integral_const_mul,
    hB.integral_exp_mul_wienerIntegral_toLp, ← exp_add, integral_sub_sq_div_two hμ (hσ t)]
  ring_nf

/-- Every real absolute power of the process is integrable. -/
theorem integrable_abs_rpow_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P)
    (s q : ℝ) (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    Integrable (fun ω ↦ |hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω| ^ q) P := by
  simpa only [abs_timeDependentGeometricBrownianMotion] using
    hB.integrable_rpow_timeDependentGeometricBrownianMotion |s| q μ σ hσ t

/-- **The moments of geometric Brownian motion with time-dependent coefficients.** For every
initial value and real exponent `q`,
`E|S_t|^q = |s|^q exp (q ∫₀ᵗ μ + q (q - 1) / 2 ∫₀ᵗ σ²)`. -/
theorem integral_abs_rpow_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P)
    (s q : ℝ) {μ σ : ℝ≥0 → ℝ} (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {t : ℝ≥0}
    (hμ : Integrable μ (timeMeasure t)) :
    ∫ ω, |hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω| ^ q ∂P =
      |s| ^ q * exp (q * (∫ u, μ u ∂timeMeasure t) +
        q * (q - 1) * (∫ u, σ u ^ 2 ∂timeMeasure t) / 2) := by
  simpa only [abs_timeDependentGeometricBrownianMotion] using
    hB.integral_rpow_timeDependentGeometricBrownianMotion |s| q hσ hμ

/-- The process is integrable at every time. -/
theorem integrable_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    Integrable (hB.timeDependentGeometricBrownianMotion s μ σ hσ t) P := by
  simpa only [rpow_one] using
    hB.integrable_rpow_timeDependentGeometricBrownianMotion s 1 μ σ hσ t

/-- **The mean of geometric Brownian motion with time-dependent coefficients.**
`E[S_t] = s exp (∫₀ᵗ μ)`. -/
theorem integral_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s : ℝ)
    {μ σ : ℝ≥0 → ℝ} (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {t : ℝ≥0}
    (hμ : Integrable μ (timeMeasure t)) :
    ∫ ω, hB.timeDependentGeometricBrownianMotion s μ σ hσ t ω ∂P =
      s * exp (∫ u, μ u ∂timeMeasure t) := by
  simpa using hB.integral_rpow_timeDependentGeometricBrownianMotion s 1 hσ hμ

/-- The process has finite moments of every finite order. -/
theorem memLp_timeDependentGeometricBrownianMotion (hB : IsPreBrownianReal B P) (s : ℝ)
    (μ σ : ℝ≥0 → ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (hB.timeDependentGeometricBrownianMotion s μ σ hσ t) p P := by
  have hm : AEStronglyMeasurable (hB.timeDependentGeometricBrownianMotion s μ σ hσ t) P :=
    (hB.integrable_timeDependentGeometricBrownianMotion s μ σ hσ t).aestronglyMeasurable
  by_cases hp0 : p = 0
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure
    exact hp0 ▸ memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩
  · apply (integrable_norm_rpow_iff hm hp0 hp).mp
    simpa only [Real.norm_eq_abs] using
      hB.integrable_abs_rpow_timeDependentGeometricBrownianMotion s p.toReal μ σ hσ t

/-- **Constant coefficients.** With constant drift `μ` and volatility `σ`, the process agrees
almost surely at each time with the geometric Brownian motion
`s * exp ((μ - σ² / 2) t + σ B_t)`. -/
theorem timeDependentGeometricBrownianMotion_const_ae_eq (hB : IsPreBrownianReal B P) (s μ σ : ℝ)
    (t : ℝ≥0) (hσ : ∀ t, MemLp (fun _ : ℝ≥0 ↦ σ) 2 (timeMeasure t) :=
      fun _ ↦ memLp_const _) :
    hB.timeDependentGeometricBrownianMotion s (fun _ ↦ μ) (fun _ ↦ σ) hσ t =ᵐ[P]
      geometricBrownianMotion s μ σ B t := by
  have hc : (hσ t).toLp (fun _ ↦ σ) = Lp.const 2 (timeMeasure t) σ := MemLp.toLp_const _ _ _
  filter_upwards [Lp.coeFn_smul σ (hB.toL2 t), hB.coeFn_toL2 t] with ω h₁ h₂
  rw [timeDependentGeometricBrownianMotion_def, geometricBrownianMotion_def, hc,
    wienerIntegral_const, h₁, Pi.smul_apply, h₂, integral_const, smul_eq_mul, smul_eq_mul]
  simp [measureReal_def, mul_comm]

/-- With zero volatility the process agrees almost surely with deterministic drift growth. -/
theorem timeDependentGeometricBrownianMotion_zero_volatility_ae_eq (hB : IsPreBrownianReal B P)
    (s : ℝ) (μ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (hσ : ∀ t, MemLp (fun _ : ℝ≥0 ↦ (0 : ℝ)) 2 (timeMeasure t) := fun _ ↦ memLp_const _) :
    hB.timeDependentGeometricBrownianMotion s μ (fun _ ↦ 0) hσ t =ᵐ[P]
      fun _ ↦ s * exp (∫ u, μ u ∂timeMeasure t) := by
  have hc : (hσ t).toLp (fun _ ↦ 0) = 0 := by
    apply Lp.ext
    exact (hσ t).coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 (timeMeasure t)).symm
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  rw [timeDependentGeometricBrownianMotion_def, hc, map_zero, hω]
  simp

/-- Changing coefficients almost everywhere on the horizon, or the Brownian version at each
time up to the horizon, preserves the process almost surely at that time. -/
theorem timeDependentGeometricBrownianMotion_congr (hB : IsPreBrownianReal B P)
    {B' : ℝ≥0 → Ω → ℝ} (hB' : IsPreBrownianReal B' P) (s : ℝ)
    {μ' σ' : ℝ≥0 → ℝ} (hσ : ∀ t, MemLp σ 2 (timeMeasure t))
    (hσ' : ∀ t, MemLp σ' 2 (timeMeasure t)) {t : ℝ≥0}
    (hμ : μ =ᵐ[timeMeasure t] μ') (hσσ' : σ =ᵐ[timeMeasure t] σ')
    (hBB' : ∀ u ≤ t, B u =ᵐ[P] B' u) :
    hB.timeDependentGeometricBrownianMotion s μ σ hσ t =ᵐ[P]
      hB'.timeDependentGeometricBrownianMotion s μ' σ' hσ' t := by
  have hi : (∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t) =
      ∫ u, (μ' u - σ' u ^ 2 / 2) ∂timeMeasure t :=
    integral_congr_ae (by
      filter_upwards [hμ, hσσ'] with u hμu hσu
      rw [hμu, hσu])
  have hf : (hσ t).toLp σ = (hσ' t).toLp σ' :=
    Lp.ext ((hσ t).coeFn_toLp.trans (hσσ'.trans (hσ' t).coeFn_toLp.symm))
  unfold timeDependentGeometricBrownianMotion
  rw [hi, hf, hB.wienerIntegral_congr hB' t hBB']

end ProbabilityTheory.IsPreBrownianReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {μ σ : ℝ≥0 → ℝ}

/-- At each time the process is almost everywhere measurable for the filtration. -/
theorem aestronglyMeasurable_timeDependentGeometricBrownianMotion
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ) (μ σ : ℝ≥0 → ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    AEStronglyMeasurable[ℱ t] (hW.timeDependentGeometricBrownianMotion s μ σ hσ t) P := by
  exact hW.toIsPreBrownianReal.aestronglyMeasurable_timeDependentGeometricBrownianMotion
    (ℱ.le t) s μ σ hσ
    (fun u hu ↦ ((hW.adapted u).mono (ℱ.mono hu) le_rfl).aestronglyMeasurable)

/-- With deterministic initial value, the process is independent of every random variable
known at time zero. -/
theorem indepFun_timeDependentGeometricBrownianMotion_of_measurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) {E : Type*} [MeasurableSpace E] {ξ : Ω → E}
    (hξ : Measurable[ℱ 0] ξ) (s : ℝ) (μ σ : ℝ≥0 → ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    IndepFun (hW.timeDependentGeometricBrownianMotion s μ σ hσ t) ξ P := by
  have hS := funext (hW.timeDependentGeometricBrownianMotion_def s μ σ hσ t)
  rw [hS]
  simpa only [Function.comp_def, id_eq] using
    (hW.indepFun_wienerIntegral_of_measurable_zero hξ t ((hσ t).toLp σ)).comp
      (φ := fun x ↦ s * exp ((∫ u, (μ u - σ u ^ 2 / 2) ∂timeMeasure t) + x))
      (ψ := id) (by fun_prop) measurable_id

/-- **Conditional real moments.** For `u ≤ t`, conditioning a real power of the process
multiplies its value at `u` by the deterministic growth factor for that power. -/
theorem condExp_rpow_timeDependentGeometricBrownianMotion (hW : IsFilteredPreBrownianReal ℱ W P)
    (s q : ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {u t : ℝ≥0} (hut : u ≤ t)
    (hμ : Integrable μ (timeMeasure t)) :
    P[fun ω ↦ hW.timeDependentGeometricBrownianMotion s μ σ hσ t ω ^ q | ℱ u] =ᵐ[P]
      fun ω ↦ exp (q * ((∫ v, μ v ∂timeMeasure t) - ∫ v, μ v ∂timeMeasure u) +
        q * (q - 1) * ((∫ v, σ v ^ 2 ∂timeMeasure t) - ∫ v, σ v ^ 2 ∂timeMeasure u) / 2) *
          hW.timeDependentGeometricBrownianMotion s μ σ hσ u ω ^ q := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set Φ : Ω → ℝ :=
    ⇑(hW.wienerIntegral t ((hσ t).toLp σ)) - ⇑(hW.wienerIntegral u ((hσ u).toLp σ)) with hΦ
  set c := (∫ v, (μ v - σ v ^ 2 / 2) ∂timeMeasure t) - ∫ v, (μ v - σ v ^ 2 / 2) ∂timeMeasure u
  set Y : Ω → ℝ := fun ω ↦ exp (q * c + q * Φ ω)
  -- The power at `t` factors into its value at `u` and an independent Gaussian exponential.
  have hsplit : (fun ω ↦ hW.timeDependentGeometricBrownianMotion s μ σ hσ t ω ^ q) =
      (fun ω ↦ hW.timeDependentGeometricBrownianMotion s μ σ hσ u ω ^ q) * Y := by
    funext ω
    simp only [IsPreBrownianReal.rpow_timeDependentGeometricBrownianMotion, Y, Pi.mul_apply]
    rw [mul_assoc, ← exp_add]
    congr 1
    congr 1
    dsimp [c, Φ]
    ring
  have hind := hW.indep_wienerIntegral_sub hut
    (((hσ t).coeFn_toLp.filter_mono (ae_mono (timeMeasure_mono hut))).trans
      (hσ u).coeFn_toLp.symm)
  have hY : Integrable Y P := by
    refine ((hW.integrable_exp_mul_wienerIntegral_toLp_sub hut (hσ t) (hσ u) q).const_mul
      (exp (q * c))).congr (ae_of_all _ fun ω ↦ ?_)
    simp [Y, hΦ, exp_add]
  obtain ⟨g, hg, hSg⟩ := hW.aestronglyMeasurable_timeDependentGeometricBrownianMotion s μ σ hσ u
  have hSu : AEStronglyMeasurable[ℱ u]
      (fun ω ↦ hW.timeDependentGeometricBrownianMotion s μ σ hσ u ω ^ q) P :=
    ⟨fun ω ↦ g ω ^ q, (hg.measurable.pow_const q).stronglyMeasurable,
      hSg.mono (fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ q) h)⟩
  -- The Wiener increment's exponential moment gives the conditional growth factor.
  have hintY : ∫ ω, Y ω ∂P = exp (q * ((∫ v, μ v ∂timeMeasure t) -
      ∫ v, μ v ∂timeMeasure u) + q * (q - 1) * ((∫ v, σ v ^ 2 ∂timeMeasure t) -
        ∫ v, σ v ^ 2 ∂timeMeasure u) / 2) := by
    simp_rw [Y, exp_add, integral_const_mul]
    simp only [hΦ, Pi.sub_apply]
    rw [hW.integral_exp_mul_wienerIntegral_toLp_sub hut (hσ t) (hσ u) q]
    simp only [c, integral_sub_sq_div_two hμ (hσ t),
      integral_sub_sq_div_two (hμ.mono_measure (timeMeasure_mono hut)) (hσ u)]
    simp_rw [← exp_add]
    congr 1
    ring
  have hΦmeas : Measurable Φ :=
    (Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable
  rw [hsplit]
  filter_upwards [condExp_mul_of_aestronglyMeasurable_left hSu
      (hsplit ▸ hW.integrable_rpow_timeDependentGeometricBrownianMotion s q μ σ hσ t) hY,
    condExp_indep_eq (f := Y) hΦmeas.comap_le (ℱ.le u)
      (measurable_exp.comp (measurable_const.add
        (measurable_const.mul (comap_measurable Φ)))).stronglyMeasurable hind] with ω h₁ h₂
  rw [h₁, Pi.mul_apply, h₂, hintY, mul_comm]

/-- **Conditional expectation of geometric Brownian motion with time-dependent coefficients.**
For a Brownian motion relative to `ℱ` and `u ≤ t`, `E[S_t | ℱ_u] = exp (∫ᵤᵗ μ) S_u`, with
`∫ᵤᵗ μ = ∫₀ᵗ μ - ∫₀ᵘ μ`. For `μ` a deterministic short rate this says that the asset
discounted by the money-market account is a martingale in conditional-expectation form. -/
theorem condExp_timeDependentGeometricBrownianMotion (hW : IsFilteredPreBrownianReal ℱ W P)
    (s : ℝ) (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {u t : ℝ≥0} (hut : u ≤ t)
    (hμ : Integrable μ (timeMeasure t)) :
    P[hW.timeDependentGeometricBrownianMotion s μ σ hσ t | ℱ u] =ᵐ[P]
      fun ω ↦ exp ((∫ v, μ v ∂timeMeasure t) - ∫ v, μ v ∂timeMeasure u) *
        hW.timeDependentGeometricBrownianMotion s μ σ hσ u ω := by
  simpa using hW.condExp_rpow_timeDependentGeometricBrownianMotion s 1 hσ hut hμ

/-- **The exponential martingale of a deterministic integrand.** For a Brownian motion `W`
relative to `ℱ`, times `S ≤ T` and a function `u` that is square integrable on `(0, T]`, the
conditional expectation of `exp (∫₀ᵀ u dW - ½ ∫₀ᵀ u²)` given `ℱ S` is
`exp (∫₀ˢ u dW - ½ ∫₀ˢ u²)`. For the velocity `u` of a Cameron–Martin shift this restricts the
Cameron–Martin density to a shorter horizon. -/
theorem condExp_exp_wienerIntegral_toLp (hW : IsFilteredPreBrownianReal ℱ W P) {S T : ℝ≥0}
    (hST : S ≤ T) {u : ℝ≥0 → ℝ} (hu : MemLp u 2 (timeMeasure T)) :
    P[fun ω ↦ exp (hW.wienerIntegral T (hu.toLp u) ω -
        (∫ s, u s ^ 2 ∂timeMeasure T) / 2) | ℱ S] =ᵐ[P]
      fun ω ↦ exp (hW.wienerIntegral S ((hu.mono_measure (timeMeasure_mono hST)).toLp u) ω -
        (∫ s, u s ^ 2 ∂timeMeasure S) / 2) := by
  -- The two sides are values of a driftless geometric Brownian motion with volatility `u`, cut off
  -- after `T` to be square integrable on every horizon.
  let σ : ℝ≥0 → ℝ := (Iic T).indicator u
  have hσ (t : ℝ≥0) : MemLp σ 2 (timeMeasure t) := hu.indicator_Iic_timeMeasure t
  have key {t : ℝ≥0} (ht : t ≤ T) : hW.timeDependentGeometricBrownianMotion 1 0 σ hσ t =
      fun ω ↦ exp (hW.wienerIntegral t ((hu.mono_measure (timeMeasure_mono ht)).toLp u) ω -
        (∫ s, u s ^ 2 ∂timeMeasure t) / 2) := by
    have hae : σ =ᵐ[timeMeasure t] u := by
      filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
      exact indicator_of_mem (hs.2.trans ht) u
    have hint : ∫ s, σ s ^ 2 ∂timeMeasure t = ∫ s, u s ^ 2 ∂timeMeasure t :=
      integral_congr_ae (hae.mono fun s hs ↦ by simp only [hs])
    ext ω
    rw [IsPreBrownianReal.timeDependentGeometricBrownianMotion_def,
      integral_sub_sq_div_two (integrable_zero _ _ _) (hσ t), hint,
      MemLp.toLp_congr (hσ t) (hu.mono_measure (timeMeasure_mono ht)) hae]
    simp [sub_eq_neg_add]
  simpa [key le_rfl, key hST] using
    hW.condExp_timeDependentGeometricBrownianMotion (μ := 0) 1 hσ hST (integrable_zero _ _ _)

private theorem indepFun_rpow_timeDependentGeometricBrownianMotion_one_of_measurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) (q : ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) :
    IndepFun (fun ω ↦ ξ ω ^ q)
      (fun ω ↦ hW.timeDependentGeometricBrownianMotion 1 μ σ hσ t ω ^ q) P := by
  simpa only [Function.comp_def] using
    (hW.indepFun_timeDependentGeometricBrownianMotion_of_measurable_zero
      hξ 1 μ σ hσ t).symm.comp (φ := fun x : ℝ ↦ x ^ q) (ψ := fun x : ℝ ↦ x ^ q)
        (by fun_prop) (by fun_prop)

/-- A real power of the process with a time-zero measurable random initial value is integrable
whenever that power of the initial value is integrable. No drift integrability is needed. -/
theorem integrable_rpow_timeDependentGeometricBrownianMotion_random_initial
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) (q : ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0)
    (hint : Integrable (fun ω ↦ ξ ω ^ q) P) :
    Integrable (fun ω ↦ hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω ^ q) P := by
  have hind := hW.indepFun_rpow_timeDependentGeometricBrownianMotion_one_of_measurable_zero
    (μ := μ) hξ q hσ t
  simpa only [Pi.mul_def,
    IsPreBrownianReal.rpow_timeDependentGeometricBrownianMotion, one_rpow, one_mul] using
    hind.integrable_mul hint (hW.integrable_rpow_timeDependentGeometricBrownianMotion 1 q μ σ hσ t)

/-- An absolute power with random initial value is integrable whenever the corresponding
absolute power of the initial value is integrable. -/
theorem integrable_abs_rpow_timeDependentGeometricBrownianMotion_random_initial
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) (q : ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0)
    (hint : Integrable (fun ω ↦ |ξ ω| ^ q) P) :
    Integrable (fun ω ↦ |hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω| ^ q) P := by
  simpa only [IsPreBrownianReal.abs_timeDependentGeometricBrownianMotion, Function.comp_def]
    using hW.integrable_rpow_timeDependentGeometricBrownianMotion_random_initial
      ((by fun_prop : Measurable fun x : ℝ ↦ |x|).comp hξ) q hσ t hint

/-- Finite `Lᵖ` membership of a time-zero measurable initial value is preserved by the process. -/
theorem memLp_timeDependentGeometricBrownianMotion_random_initial
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (hξp : MemLp ξ p P) :
    MemLp (fun ω ↦ hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω) p P := by
  have hm : AEStronglyMeasurable
      (fun ω ↦ hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω) P := by
    simp only [IsPreBrownianReal.timeDependentGeometricBrownianMotion_def]
    exact hξp.aestronglyMeasurable.mul
      ((continuous_exp.comp (continuous_const.add continuous_id)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))
  by_cases hp0 : p = 0
  · have := (hW.hasLaw_eval 0).isProbabilityMeasure
    exact hp0 ▸ memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩
  · apply (integrable_norm_rpow_iff hm hp0 hp).mp
    exact hW.integrable_abs_rpow_timeDependentGeometricBrownianMotion_random_initial
      hξ p.toReal hσ t (by simpa only [Real.norm_eq_abs] using
        (integrable_norm_rpow_iff hξp.aestronglyMeasurable hp0 hp).mpr hξp)

/-- **Real moments with a random initial value.** The deterministic growth factor multiplies
the real moment of the time-zero measurable initial value, for every real exponent. The Bochner
convention makes both sides zero when the initial power is not integrable. -/
theorem integral_rpow_timeDependentGeometricBrownianMotion_random_initial
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) (q : ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {t : ℝ≥0} (hμ : Integrable μ (timeMeasure t)) :
    ∫ ω, hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω ^ q ∂P =
      (∫ ω, ξ ω ^ q ∂P) * exp (q * (∫ u, μ u ∂timeMeasure t) +
        q * (q - 1) * (∫ u, σ u ^ 2 ∂timeMeasure t) / 2) := by
  have hind := hW.indepFun_rpow_timeDependentGeometricBrownianMotion_one_of_measurable_zero
    (μ := μ) hξ q hσ t
  have hsplit : (fun ω ↦ hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω ^ q) =
      (fun ω ↦ ξ ω ^ q) * (fun ω ↦ hW.timeDependentGeometricBrownianMotion 1 μ σ hσ t ω ^ q) := by
    simp only [IsPreBrownianReal.rpow_timeDependentGeometricBrownianMotion, one_rpow,
      one_mul, Pi.mul_def]
  rw [hsplit, hind.integral_mul_eq_mul_integral
    (((hξ.mono (ℱ.le 0) le_rfl).pow_const q).aestronglyMeasurable)
    (hW.integrable_rpow_timeDependentGeometricBrownianMotion 1 q μ σ hσ t).aestronglyMeasurable,
    hW.integral_rpow_timeDependentGeometricBrownianMotion 1 q hσ hμ, one_rpow, one_mul]

/-- **Moments with a random initial value.** For an initial value `ξ` known at time zero and
every real `q`, `E|S_t|^q = E|ξ|^q exp (q ∫₀ᵗ μ + q (q - 1) / 2 ∫₀ᵗ σ²)`. No moment of `ξ`
is assumed: both sides vanish when `|ξ|^q` is not integrable, by the convention of the
Bochner integral. -/
theorem integral_abs_rpow_timeDependentGeometricBrownianMotion_random_initial
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) (q : ℝ)
    (hσ : ∀ t, MemLp σ 2 (timeMeasure t)) {t : ℝ≥0} (hμ : Integrable μ (timeMeasure t)) :
    ∫ ω, |hW.timeDependentGeometricBrownianMotion (ξ ω) μ σ hσ t ω| ^ q ∂P =
      (∫ ω, |ξ ω| ^ q ∂P) * exp (q * (∫ u, μ u ∂timeMeasure t) +
        q * (q - 1) * (∫ u, σ u ^ 2 ∂timeMeasure t) / 2) := by
  simpa only [IsPreBrownianReal.abs_timeDependentGeometricBrownianMotion, Function.comp_def]
    using hW.integral_rpow_timeDependentGeometricBrownianMotion_random_initial
      ((by fun_prop : Measurable fun x : ℝ ↦ |x|).comp hξ) q hσ hμ

end TauCeti.Probability.IsFilteredPreBrownianReal
