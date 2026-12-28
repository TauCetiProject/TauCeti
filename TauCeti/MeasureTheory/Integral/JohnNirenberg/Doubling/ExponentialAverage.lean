/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.JohnNirenberg.Doubling
import TauCeti.MeasureTheory.Integral.LayerCake.ExponentialTail

/-!
# Exponential averages of functions of bounded mean oscillation on doubling spaces

Let `μ` be a doubling measure with constant `D` on a pseudometric Borel space `X`, and let `f` be an
almost everywhere strongly measurable function on `X`, with values in a real normed space, such that
`‖f‖_{BMO} ≤ M`. The geometric form of the John–Nirenberg inequality
(`TauCeti.IsDoubling.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow`) gives the exponential
tail bound

`μ {x ∈ B : ‖f x - f_B‖ > s} ≤ 2 exp (-c s) μ(B)`, `c = log 2 / (2 D³ (1 + D²) M)`,

on every ball `B`. Integrating it by the layer-cake formula gives `⨍_B exp (σ ‖f - f_B‖) ≤ 2` as
soon as `σ ≤ c / 3`. For cubes in `ℝⁿ` the same two results, with constants that depend on `n`, are
in `TauCeti.MeasureTheory.Integral.JohnNirenberg.ExponentialAverage`.

## Main results

* `TauCeti.IsDoubling.measure_lt_norm_sub_setAverage_ball_le`: the exponential tail bound.
* `TauCeti.IsDoubling.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two`: the exponential average
  over every ball is at most `2` when `6 D³ (1 + D²) σ M ≤ log 2`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* S. M. Buckley, *Inequalities of John–Nirenberg type in doubling spaces*, J. Anal. Math. **79**
  (1999), 215–240.
-/

public section

namespace TauCeti.IsDoubling

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0} {f : X → F}

/-- The exponential tail bound on every ball, for every `a` that is at least the level
`2 D³ (1 + D²) ‖f‖_{BMO}` of the geometric form. -/
private theorem measure_lt_norm_sub_setAverage_ball_le_of_mul_bmoSeminorm_le (hD : IsDoubling μ D)
    (hf : AEStronglyMeasurable f μ) {a : ℝ≥0}
    (ha : 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ ≤ a) (x₀ : X) (r₀ s : ℝ) :
    μ {x ∈ ball x₀ r₀ | s < ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) * μ (ball x₀ r₀) := by
  refine measure_lt_le_two_mul_exp_of_forall_measure_lt_le (fun N ↦ ?_) s
  refine (hD.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow hf x₀ r₀ N).trans'
    (measure_mono fun x hx ↦ ⟨hx.1, ?_⟩)
  calc (N : ℝ≥0∞) * (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ)
      ≤ N * a := by gcongr
    _ = ENNReal.ofReal (N * a) := by
        rw [ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ :=
        (ENNReal.ofReal_lt_ofReal_iff
          ((mul_nonneg N.cast_nonneg a.coe_nonneg).trans_lt hx.2)).2 hx.2
    _ = ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ₑ := ofReal_norm _

/-- **The John–Nirenberg inequality on doubling spaces.** Let `μ` be a doubling measure with
constant `D` on a pseudometric Borel space, and let `f` be almost everywhere strongly measurable
with values in a real normed space and `‖f‖_{BMO} ≤ M`. Then for every ball `B` and every `s`,

`μ {x ∈ B : ‖f x - f_B‖ > s} ≤ 2 exp (-(log 2) s / (2 D³ (1 + D²) M)) μ(B)`.

If `D³ M = 0`, the exponential is `1`, by the convention `s / 0 = 0`. -/
theorem measure_lt_norm_sub_setAverage_ball_le (hD : IsDoubling μ D)
    (hf : AEStronglyMeasurable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) (x₀ : X) (r₀ s : ℝ) :
    μ {x ∈ ball x₀ r₀ | s < ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 * D ^ 3 * (1 + D ^ 2) * M)))) *
        μ (ball x₀ r₀) := by
  have hcast : (2 * D ^ 3 * (1 + D ^ 2) * M : ℝ) = (2 * D ^ 3 * (1 + D ^ 2) * M : ℝ≥0) := by simp
  rw [hcast]
  refine measure_lt_norm_sub_setAverage_ball_le_of_mul_bmoSeminorm_le hD hf ?_ x₀ r₀ s
  push_cast
  gcongr

/-- **Exponential integrability of functions of bounded mean oscillation on doubling spaces.** Let
`μ` be a doubling measure with constant `D` on a pseudometric Borel space, and let `f` be almost
everywhere strongly measurable with values in a real normed space and `‖f‖_{BMO} ≤ M`. If
`6 D³ (1 + D²) σ M ≤ log 2`, then `⨍_B exp (σ ‖f - f_B‖) ≤ 2` for every ball `B`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_ball_le_two (hD : IsDoubling μ D)
    (hf : AEStronglyMeasurable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) {σ : ℝ}
    (hσ : 6 * D ^ 3 * (1 + D ^ 2) * σ * M ≤ Real.log 2) (x₀ : X) (r₀ : ℝ) :
    ⨍⁻ x in ball x₀ r₀, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖)) ∂μ ≤
      2 := by
  refine Filter.EventuallyLE.setLAverage_exp_mul_le_two_of_forall_measure_lt_le
    (A := 2 * D ^ 3 * (1 + D ^ 2) * M)
    (g := fun x ↦ ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖)
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hf.restrict.sub aestronglyMeasurable_const).norm.aemeasurable
    (hσ.trans_eq' (by ring)) fun a ha hMa s _ ↦ ?_
  lift a to ℝ≥0 using ha.le
  refine measure_lt_norm_sub_setAverage_ball_le_of_mul_bmoSeminorm_le hD hf ?_ x₀ r₀ s
  exact (mul_le_mul_right hM _).trans (by exact_mod_cast hMa)

end TauCeti.IsDoubling
