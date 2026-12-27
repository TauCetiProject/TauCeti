/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.JohnNirenberg
-- Proof-only: exponential averages from exponential tails.
import TauCeti.MeasureTheory.Integral.LayerCake.ExponentialTail
-- Proof-only: closed and open balls agree up to a null set for an additive Haar measure.
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exponential averages of functions of bounded mean oscillation on cubes

On `ℝⁿ = ι → ℝ` with the sup distance, balls are cubes. For a locally integrable `f` with
`‖f‖_{BMO} ≤ M`, the John–Nirenberg inequality on closed cubes
(`TauCeti.measure_lt_norm_sub_setAverage_closedBall_le`) gives the tail bound

`μ {x ∈ Q : ‖f x - f_Q‖ > s} ≤ 2 exp (-c s) μ Q`, `c = log 2 / (2ⁿ⁺¹ M)`,

on every open cube `Q`, since open and closed cubes differ by a null set
(`TauCeti.measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le`). Integrating this tail bound
by the layer-cake formula (`Filter.EventuallyLE.lintegral_exp_mul_le_of_measure_lt_le`) gives
`⨍_Q exp (ε ‖f - f_Q‖) ≤ 1 + 2ε / (c - ε)` for `0 ≤ ε < c`, so that

`⨍_Q exp (ε ‖f - f_Q‖) ≤ 2` whenever `3 · 2ⁿ⁺¹ ε M ≤ log 2`

(`TauCeti.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_bmoSeminorm_le`). In particular the
average is at most `2` when `48 · 6ⁿ · e · ε M ≤ 1`, the constant of Hytönen, van Neerven, Veraar
and Weis (`TauCeti.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_mul_le_one`). If the BMO
seminorm vanishes, every exponential average over a ball of positive finite measure equals `1`
(`TauCeti.setLAverage_exp_mul_norm_sub_setAverage_eq_one_of_bmoSeminorm_eq_zero`, in
`TauCeti.MeasureTheory.Function.BoundedMeanOscillation`).

For `ε > 0`, the normalization `⨍_Q exp (ε ‖f - f_Q‖) ≤ 2` says that on every cube `f - f_Q` has
Luxemburg norm at most `ε⁻¹` in the exponential Orlicz space with Young function `exp t - 1`, with
respect to the normalized measure, uniformly in `Q`.

## Main results

* `TauCeti.measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le`: the John–Nirenberg tail
  bound on open cubes for a function with `‖f‖_{BMO} ≤ M`.
* `TauCeti.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_bmoSeminorm_le`: the exponential
  average on every cube is at most `2` when `3 · 2ⁿ⁺¹ ε M ≤ log 2`.
* `TauCeti.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_mul_le_one`: the same under
  `48 · 6ⁿ · e · ε M ≤ 1`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 196–199.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] {f : (ι → ℝ) → E}

/-- **The John–Nirenberg inequality for functions of bounded mean oscillation on cubes.** On
`ℝⁿ = ι → ℝ` with the sup distance and an additive Haar measure `μ`, let `f` be locally
integrable with `‖f‖_{BMO} ≤ M`. Then on every cube `Q` (open ball) and for every `s`,

`μ {x ∈ Q : ‖f x - f_Q‖ > s} ≤ 2 exp (-(log 2) s / (2ⁿ⁺¹ M)) μ Q`. -/
theorem measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) (c : ι → ℝ) (r s : ℝ) :
    μ {x ∈ ball c r | s < ‖f x - ⨍ y in ball c r, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 1) * M)))) *
        μ (ball c r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hJN := measure_lt_norm_sub_setAverage_closedBall_le
    (hf.integrableOn_isCompact (isCompact_closedBall c r))
    (fun y ρ _ => (setLAverage_enorm_sub_setAverage_closedBall_le_bmoSeminorm f μ y ρ).trans hM) s
  rw [μ.restrict_closedBall_eq_restrict_ball_of_ne_zero c hr,
    measure_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero c r hr)] at hJN
  refine (measure_mono fun x hx => ?_).trans hJN
  exact ⟨ball_subset_closedBall hx.1, hx.2⟩

/-- **Exponential integrability of functions of bounded mean oscillation, normalized.** On
`ℝⁿ = ι → ℝ` with the sup distance and an additive Haar measure `μ`, let `f` be locally integrable
with `‖f‖_{BMO} ≤ M`. If `3 · 2ⁿ⁺¹ ε M ≤ log 2`, then on every cube `Q` (open ball),

`⨍_Q exp (ε ‖f - f_Q‖) ≤ 2`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_bmoSeminorm_le
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) {ε : ℝ}
    (hε : 3 * 2 ^ (Fintype.card ι + 1) * ε * M ≤ Real.log 2) (c : ι → ℝ) (r : ℝ) :
    ⨍⁻ x in ball c r, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in ball c r, f y ∂μ‖)) ∂μ ≤ 2 := by
  refine Filter.EventuallyLE.setLAverage_exp_mul_le_two_of_forall_measure_lt_le
    (A := 2 ^ (Fintype.card ι + 1) * M)
    (g := fun x => ‖f x - ⨍ y in ball c r, f y ∂μ‖)
    (ae_of_all _ fun _ => norm_nonneg _)
    (hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm.aemeasurable
    (hε.trans_eq' (by ring)) fun a ha hMa s _ => ?_
  lift a to ℝ≥0 using ha.le
  -- The John–Nirenberg inequality for the bound `M' = a / 2ⁿ⁺¹ ≥ M`.
  have hMM' : M ≤ a / 2 ^ (Fintype.card ι + 1) :=
    (le_div_iff₀' (by positivity)).2 (by exact_mod_cast hMa)
  have hrate : (2 : ℝ) ^ (Fintype.card ι + 1) * (a / 2 ^ (Fintype.card ι + 1) : ℝ≥0) = a := by
    push_cast
    field_simp
  have hJN := measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le hf
    (hM.trans (ENNReal.coe_le_coe.2 hMM')) c r s
  rwa [hrate] at hJN

/-- **Exponential integrability of functions of bounded mean oscillation**, with the constant of
Hytönen, van Neerven, Veraar and Weis. On `ℝⁿ = ι → ℝ` with the sup distance and an additive Haar
measure `μ`, let `f` be locally integrable with `‖f‖_{BMO} ≤ M`. If `48 · 6ⁿ · e · ε M ≤ 1`, then
on every cube `Q` (open ball),

`⨍_Q exp (ε ‖f - f_Q‖) ≤ 2`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_mul_le_one
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) {ε : ℝ}
    (hε : 48 * 6 ^ Fintype.card ι * Real.exp 1 * ε * M ≤ 1) (c : ι → ℝ) (r : ℝ) :
    ⨍⁻ x in ball c r, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in ball c r, f y ∂μ‖)) ∂μ ≤ 2 := by
  refine setLAverage_exp_mul_norm_sub_setAverage_ball_le_two_of_bmoSeminorm_le hf hM ?_ c r
  set n := Fintype.card ι
  rcases le_or_gt (ε * M) 0 with hεM | hεM
  · calc 3 * 2 ^ (n + 1) * ε * M = 3 * 2 ^ (n + 1) * (ε * M) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hεM
      _ ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  -- `3 · 2ⁿ⁺¹ = 6 · 2ⁿ ≤ 6 · 6ⁿ · e`, and `1 / 8 ≤ 1 - 2⁻¹ ≤ log 2`.
  have h26 : (2 : ℝ) ^ n ≤ 6 ^ n * Real.exp 1 :=
    (pow_le_pow_left₀ zero_le_two (by norm_num) n).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one))
  have hlog := Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ))
  calc 3 * 2 ^ (n + 1) * ε * M = 6 * 2 ^ n * (ε * M) := by ring
    _ ≤ 6 * (6 ^ n * Real.exp 1) * (ε * M) := by gcongr
    _ = 48 * 6 ^ n * Real.exp 1 * ε * M / 8 := by ring
    _ ≤ Real.log 2 := by linarith

end TauCeti
