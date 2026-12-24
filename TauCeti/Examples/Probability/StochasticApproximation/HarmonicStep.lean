/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.StochasticApproximation.IterateAverage
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Martingale.QuadraticSums

/-!
# Averaging fails to help at the harmonic steps `1 / (a (t + 1))`

The Polyak–Ruppert theorem asks for steps that decrease more slowly than `1 / t`: then
`√t (xbar t - x⋆)` is asymptotically normal with covariance `A⁻¹ S A⁻ᵀ`, where `S` is the noise
covariance. This file computes exactly what happens at the boundary exponent, for the steps
`γ t = c / (t + 1)` with `c a = 1` and a scalar `A = a`: averaging then doubles the second moment.

Take a real vector space `E` (an inner product space for the second moments), a scalar `a`, the
vector field `R θ = a (θ - x⋆)` and
the recursion

`x (t + 1) = x t - (c / (t + 1)) • (a • (x t - x⋆) + ξ t)`, with `c a = 1`.

The first step factor `1 - c a` vanishes, and the recursion telescopes: whatever the start,
`t (x t - x⋆) = -c ∑_{i < t} ξ i`, so the iterate is `x⋆` minus `c` times the running mean of the
noise (`TauCeti.Examples.StochasticApproximation.natCast_smul_sub_eq_neg_smul_sum`). Averaging these
running means weights `ξ i` by the harmonic difference `H_t - H_i`, and the averaged error is
`√t (xbar t - x⋆) = -(c / √t) ∑_{i < t} (H_t - H_i) ξ i`
(`TauCeti.Examples.StochasticApproximation.sqrt_smul_averagedIterate_sub_eq_sum_smul`).

For square-integrable martingale differences `ξ i` with `∫ ‖ξ i‖² = σ²` the terms are orthogonal,
and `∑_{i < t} (H_t - H_i)² = 2 t - H_t` (`TauCeti.sum_range_harmonic_sub_harmonic_sq`) gives

`∫ ‖√t (xbar t - x⋆)‖² = c² σ² (2 - H_t / t) → 2 c² σ² = 2 σ² / a²`,

twice `σ² / a²`, the trace of the Polyak–Ruppert limit covariance `A⁻¹ S A⁻ᵀ` for `A = a` and noise
covariance `S` of trace `σ²` (for `d = 1` the second moment is the variance, the noise being
centred). At `t = 10⁵` the factor `2 - H_t / t` is about `1.99988`.

## Main results

* `TauCeti.Examples.StochasticApproximation.integral_norm_sq_sqrt_smul_averagedIterate_sub`: the
  exact second moment `c² σ² (2 - H_t / t)` of the scaled averaged error.
* `TauCeti.Examples.StochasticApproximation.tendsto_integral_norm_sq_sqrt_smul_averagedIterate_sub`:
  it tends to `2 c² σ²`.

## References

* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, display (42)
  (the step condition that the steps `c / (t + 1)` violate).
* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace TauCeti.Examples.StochasticApproximation

variable {Ω E : Type*}

section Algebra

variable [AddCommGroup E] [Module ℝ E] {x ξ : ℕ → Ω → E} {a c : ℝ} {xstar : E}

/-- For the steps `c / (t + 1)` with `c a = 1` and the vector field `R θ = a • (θ - x⋆)`, the
recursion telescopes from any start: `t (x t - x⋆) = -c ∑_{i < t} ξ i`. -/
theorem natCast_smul_sub_eq_neg_smul_sum (hca : c * a = 1)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - (c / (t + 1)) • (a • (x t ω - xstar) + ξ t ω))
    (t : ℕ) (ω : Ω) : (t : ℝ) • (x t ω - xstar) = -c • ∑ i ∈ range t, ξ i ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : (t : ℝ) + 1 ≠ 0 := by positivity
    have hstep : x (t + 1) ω - xstar =
        (1 - c / (t + 1) * a) • (x t ω - xstar) - (c / (t + 1)) • ξ t ω := by
      rw [hx, sub_smul, one_smul, smul_add, smul_smul]
      abel
    have hk : ((t : ℝ) + 1) * (1 - c / (t + 1) * a) = t := by
      rw [div_mul_eq_mul_div, hca]
      field_simp
      ring
    rw [hstep, sum_range_succ, smul_add, ← ih, smul_sub, smul_smul, smul_smul, Nat.cast_succ, hk,
      mul_div_cancel₀ _ ht, neg_smul, sub_eq_add_neg]

/-- With the iterates telescoped, the errors `x (j + 1) - x⋆` sum to
`-c ∑_{i < t} (H_t - H_i) ξ i`: the noise `ξ i` enters the running means at every time `j ≥ i`
with weight `1 / (j + 1)`. -/
theorem sum_range_sub_eq_neg_smul_sum_harmonic_sub_smul (hca : c * a = 1)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - (c / (t + 1)) • (a • (x t ω - xstar) + ξ t ω))
    (t : ℕ) (ω : Ω) :
    ∑ j ∈ range t, (x (j + 1) ω - xstar) =
      -c • ∑ i ∈ range t, ((harmonic t : ℝ) - harmonic i) • ξ i ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlast : x (t + 1) ω - xstar = ((t + 1 : ℕ) : ℝ)⁻¹ • -c • ∑ i ∈ range (t + 1), ξ i ω := by
      rw [← natCast_smul_sub_eq_neg_smul_sum hca hx, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have hsplit : ∑ i ∈ range (t + 1), ((harmonic (t + 1) : ℝ) - harmonic i) • ξ i ω =
        ∑ i ∈ range t, ((harmonic t : ℝ) - harmonic i) • ξ i ω +
          ((t + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (t + 1), ξ i ω := by
      simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_sub_right_comm,
        add_smul, sum_add_distrib, smul_sum]
      rw [sum_range_succ, sub_self, zero_smul, add_zero]
    rw [sum_range_succ, ih, hlast, hsplit, smul_add, smul_comm (-c)]

/-- The scaled averaged error is a weighted sum of the noise:
`√t (xbar t - x⋆) = -(c / √t) ∑_{i < t} (H_t - H_i) ξ i`. -/
theorem sqrt_smul_averagedIterate_sub_eq_sum_smul (hca : c * a = 1)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - (c / (t + 1)) • (a • (x t ω - xstar) + ξ t ω))
    (t : ℕ) (ω : Ω) :
    √(t : ℝ) • (averagedIterate x t ω - xstar) =
      ∑ i ∈ range t, (-(c / √(t : ℝ)) * ((harmonic t : ℝ) - harmonic i)) • ξ i ω := by
  rw [sqrt_smul_averagedIterate_sub, sum_range_sub_eq_neg_smul_sum_harmonic_sub_smul hca hx,
    smul_sum, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

end Algebra

section SecondMoment

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {x ξ : ℕ → Ω → E}
  {a c : ℝ} {xstar : E} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ m₀} {σ2 : ℝ}

/-- With a common second moment `σ²`, a weighted sum of martingale differences has second moment
`σ² ∑_{i < t} (w i)²`. -/
private theorem integral_norm_sq_sum_range_smul
    (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) (hξ₂ : ∀ t, MemLp (ξ t) 2 P)
    (hcond : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) (hσ : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂P = σ2) (w : ℕ → ℝ)
    (t : ℕ) :
    ∫ ω, ‖∑ i ∈ range t, w i • ξ i ω‖ ^ 2 ∂P = σ2 * ∑ i ∈ range t, w i ^ 2 := by
  -- The partial sums of the noise form a martingale, and `w i • ξ i` is its `i`-th increment
  -- weighted by the deterministic height `w i`.
  have hM := TauCeti.MeasureTheory.martingale_sum_range hξ
    (fun i ↦ (hξ₂ i).integrable one_le_two) hcond
  have h := hM.integral_norm_sq_sum_bilin_sub (ContinuousLinearMap.lsmul ℝ ℝ) (τ := id) (n := t)
    (v := fun i _ ↦ w i) monotoneOn_id (fun _ _ ↦ aestronglyMeasurable_const)
    (fun i _ ↦ by simpa [sum_range_succ_sub_sum, Pi.smul_def] using (hξ₂ i).const_smul (w i))
  simp only [id, sum_range_succ_sub_sum, ContinuousLinearMap.lsmul_apply] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, hσ, mul_comm]

/-- **The second moment of the averaged iterate at the harmonic steps.** For the steps `c / (t + 1)`
with `c a = 1`, the vector field `R θ = a • (θ - x⋆)` and square-integrable martingale-difference
noise with `∫ ‖ξ i‖² = σ²`, the scaled averaged error has second moment
`∫ ‖√t (xbar t - x⋆)‖² = c² σ² (2 - H_t / t)` for every `t ≥ 1`, from any start. -/
theorem integral_norm_sq_sqrt_smul_averagedIterate_sub (hca : c * a = 1)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - (c / (t + 1)) • (a • (x t ω - xstar) + ξ t ω))
    (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) (hξ₂ : ∀ t, MemLp (ξ t) 2 P)
    (hcond : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) (hσ : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂P = σ2) {t : ℕ}
    (ht : t ≠ 0) :
    ∫ ω, ‖√(t : ℝ) • (averagedIterate x t ω - xstar)‖ ^ 2 ∂P =
      c ^ 2 * σ2 * (2 - harmonic t / t) := by
  have htpos : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht)
  simp_rw [sqrt_smul_averagedIterate_sub_eq_sum_smul hca hx]
  rw [integral_norm_sq_sum_range_smul hξ hξ₂ hcond hσ]
  simp_rw [mul_pow, neg_sq, div_pow, Real.sq_sqrt htpos.le]
  rw [← mul_sum]
  have hsq : ∑ i ∈ range t, ((harmonic t : ℝ) - harmonic i) ^ 2 = 2 * t - harmonic t := by
    exact_mod_cast congrArg (Rat.cast (K := ℝ)) (TauCeti.sum_range_harmonic_sub_harmonic_sq t)
  rw [hsq]
  field_simp

/-- **Averaging doubles the asymptotic variance at the harmonic steps.** For the steps `c / (t + 1)`
with `c a = 1`, the vector field `R θ = a • (θ - x⋆)` and square-integrable martingale-difference
noise with `∫ ‖ξ i‖² = σ²`, the second moment of `√t (xbar t - x⋆)` tends to `2 c² σ² = 2 σ² / a²`.
This is twice `σ² / a²`, the trace of the Polyak–Ruppert limit covariance `A⁻¹ S A⁻ᵀ` for `A = a`
and noise covariance `S` of trace `σ²`. -/
theorem tendsto_integral_norm_sq_sqrt_smul_averagedIterate_sub (hca : c * a = 1)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - (c / (t + 1)) • (a • (x t ω - xstar) + ξ t ω))
    (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) (hξ₂ : ∀ t, MemLp (ξ t) 2 P)
    (hcond : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) (hσ : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂P = σ2) :
    Tendsto (fun t : ℕ ↦ ∫ ω, ‖√(t : ℝ) • (averagedIterate x t ω - xstar)‖ ^ 2 ∂P) atTop
      (𝓝 (2 * c ^ 2 * σ2)) := by
  -- `H_t / t` is the Cesàro mean of `1 / (i + 1) → 0`.
  have hH : Tendsto (fun t : ℕ ↦ (harmonic t : ℝ) / t) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).cesaro
    refine h.congr fun t ↦ ?_
    rw [TauCeti.cast_harmonic_eq_sum_range, div_eq_inv_mul]
    simp
  have hlim := (tendsto_const_nhds (x := c ^ 2 * σ2)).mul
    ((tendsto_const_nhds (x := (2 : ℝ))).sub hH)
  rw [sub_zero, mul_comm _ (2 : ℝ), ← mul_assoc] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  rw [integral_norm_sq_sqrt_smul_averagedIterate_sub hca hx hξ hξ₂ hcond hσ ht]

end SecondMoment

end TauCeti.Examples.StochasticApproximation
