/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Power series with coefficients in `[0, ∞]`

For coefficients `a : ℕ → ℝ≥0∞`, the sum `F(t) = ∑ a_k t^k` is defined for every `t ∈ [0, ∞]`,
with values in `[0, ∞]`. It is monotone and left-continuous everywhere, and it is continuous on
`[0, T]` whenever `F(T) < ∞`. Here `T` may be the radius of convergence, if the series still
converges there. Below any point of convergence, the series `∑ k a_k t^k` converges too. These
facts describe the generating function of a weight sequence up to and including its radius of
convergence.

For finite coefficients the radius of convergence is Mathlib's
`FormalMultilinearSeries.radius` of the scalar series `FormalMultilinearSeries.ofScalars ℝ a`. The
sum is finite strictly below the radius and infinite strictly above it.

## Main results

* `ENNReal.monotone_tsum_mul_pow`: the sum is monotone.
* `ENNReal.tsum_mul_pow_ne_zero`: the sum does not vanish at `t ≠ 0` when some coefficient is
  nonzero.
* `ENNReal.tendsto_tsum_mul_pow_nhdsLT`: the sum is left-continuous.
* `ENNReal.continuousOn_tsum_mul_pow`: the sum is continuous on `[0, T]` when it is finite at `T`.
* `ENNReal.tsum_coe_mul_pow_ne_top_of_lt_radius`,
  `ENNReal.le_radius_of_tsum_coe_mul_pow_ne_top`: comparison with the radius of convergence.
* `ENNReal.tsum_natCast_mul_mul_pow_ne_top`: `∑ k a_k s^k < ∞` when `s < T` and the sum is finite
  at `T`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- A power series with coefficients in `[0, ∞]` is a monotone function on `[0, ∞]`. -/
theorem monotone_tsum_mul_pow (a : ℕ → ℝ≥0∞) : Monotone fun t : ℝ≥0∞ ↦ ∑' k, a k * t ^ k :=
  fun _ _ h ↦ _root_.tsum_le_tsum fun _ ↦ by gcongr

/-- A power series with coefficients in `[0, ∞]` does not vanish at `t ≠ 0` when one of its
coefficients is nonzero. -/
theorem tsum_mul_pow_ne_zero {a : ℕ → ℝ≥0∞} {t : ℝ≥0∞} {k : ℕ} (hk : a k ≠ 0) (ht : t ≠ 0) :
    ∑' j, a j * t ^ j ≠ 0 := fun h ↦ by
  simpa [hk, ht] using tsum_eq_zero_iff.1 h k

/-- A power series with coefficients in `[0, ∞]` is left-continuous at every point of `[0, ∞]`,
also where its sum is infinite. -/
theorem tendsto_tsum_mul_pow_nhdsLT (a : ℕ → ℝ≥0∞) (T : ℝ≥0∞) :
    Tendsto (fun t ↦ ∑' k, a k * t ^ k) (𝓝[<] T) (𝓝 (∑' k, a k * T ^ k)) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · refine lowerSemicontinuousWithinAt_tsum (fun k ↦ ?_) y hy
    exact ContinuousWithinAt.lowerSemicontinuousWithinAt <| ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_pow k).tendsto T |>.mono_left nhdsWithin_le_nhds)
      (Or.inl (pow_ne_zero k hT))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (monotone_tsum_mul_pow a (le_of_lt ht)).trans_lt hy

/-- A power series with coefficients in `[0, ∞]` that is finite at `T` is continuous on
`[0, T]`. -/
theorem continuousOn_tsum_mul_pow {a : ℕ → ℝ≥0∞} {T : ℝ≥0∞} (h : ∑' k, a k * T ^ k ≠ ∞) :
    ContinuousOn (fun t ↦ ∑' k, a k * t ^ k) (Iic T) := by
  intro t ht
  have hterm := _root_.ne_top_of_tsum_ne_top h
  simp only [ContinuousWithinAt, ← lintegral_count]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun k ↦ a k * T ^ k)
    (Eventually.of_forall fun _ ↦ measurable_of_countable _) ?_ (by rwa [lintegral_count]) ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ T)
    exact ae_of_all _ fun k ↦ by gcongr
  · refine ae_of_all _ fun k ↦ ?_
    by_cases ha : a k = ∞
    · -- an infinite coefficient forces `T = 0`, where the domain is a point
      have hT : T = 0 := by
        by_contra hT
        exact hterm k (by simp [ha, ENNReal.top_mul, hT])
      subst hT
      obtain rfl : t = 0 := nonpos_iff_eq_zero.1 ht
      rw [← bot_eq_zero, Iic_bot, nhdsWithin_singleton]
      exact tendsto_pure_nhds _ _
    · exact ((ENNReal.continuous_const_mul ha).comp (ENNReal.continuous_pow k)).continuousWithinAt

/-- A power series with finite nonnegative coefficients is finite strictly below its radius of
convergence. -/
theorem tsum_coe_mul_pow_ne_top_of_lt_radius {a : ℕ → ℝ≥0} {t : ℝ≥0∞}
    (ht : t < (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (a k : ℝ)).radius) :
    ∑' k, (a k : ℝ≥0∞) * t ^ k ≠ ∞ := by
  lift t to ℝ≥0 using ht.ne_top
  have h := FormalMultilinearSeries.summable_nnNorm_mul_pow _ ht
  simp only [← norm_toNNReal, FormalMultilinearSeries.ofScalars_norm] at h
  simpa using ENNReal.tsum_coe_ne_top_iff_summable.2 h

/-- A power series with finite nonnegative coefficients is infinite strictly above its radius of
convergence. -/
theorem le_radius_of_tsum_coe_mul_pow_ne_top {a : ℕ → ℝ≥0} {t : ℝ≥0∞}
    (h : ∑' k, (a k : ℝ≥0∞) * t ^ k ≠ ∞) :
    t ≤ (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (a k : ℝ)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hsum : Summable fun k ↦ a k * r ^ k := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa using ne_top_of_le_ne_top h (monotone_tsum_mul_pow (fun k ↦ (a k : ℝ≥0∞)) hr.le)
  refine FormalMultilinearSeries.le_radius_of_summable_nnNorm _ ?_
  simpa only [← norm_toNNReal, FormalMultilinearSeries.ofScalars_norm, NNReal.norm_eq,
    Real.toNNReal_coe] using hsum

/-- If the power series `∑ a_k t^k` with coefficients in `[0, ∞]` is finite at `T`, then
`∑ k a_k s^k` is finite for every `s < T`. -/
theorem tsum_natCast_mul_mul_pow_ne_top {a : ℕ → ℝ≥0∞} {s T : ℝ≥0∞} (hs : s < T)
    (h : ∑' k, a k * T ^ k ≠ ∞) : ∑' k : ℕ, k * a k * s ^ k ≠ ∞ := by
  have ha (k : ℕ) : a k ≠ ∞ := fun hk ↦
    _root_.ne_top_of_tsum_ne_top h k (by rw [hk, ENNReal.top_mul (pow_ne_zero k hs.ne_bot)])
  lift a to ℕ → ℝ≥0 using ha
  lift s to ℝ≥0 using hs.ne_top
  have hsum := FormalMultilinearSeries.summable_pow_mul_norm_mul_pow_of_lt_radius
    (fun k ↦ (a k : ℝ)) 1 (hs.trans_le (le_radius_of_tsum_coe_mul_pow_ne_top h))
  have := ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun k : ℕ ↦ k * a k * s ^ k)
  simpa using this.2 (by simpa using hsum)

end ENNReal
