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
* `ENNReal.tsum_mul_pow_eq_zero_add`: the constant term split off the series.
* `ENNReal.tsum_natCast_mul_mul_pow`: `∑ k a_k t^k` as `t` times the series of the derivative.
* `ENNReal.tsum_natCast_mul_mul_pow_add`: `∑ k a_k t^k + a_0` as the sum of the series and of `t^2`
  times the series with coefficients `(k + 1) a_{k+2}`.
* `ENNReal.tsum_mul_pow_ne_zero`: the sum does not vanish at `t ≠ 0` when some coefficient is
  nonzero.
* `ENNReal.tsum_factorial_mul_pow_eq_top`: the factorial series diverges at every nonzero argument.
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

/-- The generating series of the factorial weights is infinite at every nonzero argument. -/
theorem tsum_factorial_mul_pow_eq_top {s : ℝ≥0∞} (hs : s ≠ 0) :
    (∑' k : ℕ, (k.factorial : ℝ≥0∞) * s ^ k) = ∞ := by
  by_cases hst : s = ∞
  · subst s
    exact tsum_eq_top_of_eq_top ⟨1, by simp⟩
  · by_contra hΦ
    have hr : 0 < s.toReal := ENNReal.toReal_pos hs hst
    have ha := (by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using ENNReal.summable_toReal hΦ :
      Summable fun k : ℕ ↦ (k.factorial : ℝ) * s.toReal ^ k).tendsto_atTop_zero
    have hb := (Real.summable_pow_div_factorial (s.toReal)⁻¹).tendsto_atTop_zero
    -- The terms and their reciprocals would both tend to zero.
    have hone (n : ℕ) :
        (n.factorial : ℝ) * s.toReal ^ n * ((s.toReal)⁻¹ ^ n / n.factorial) = 1 := by
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hn, hr.ne']
      rw [one_div, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
    have hlim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [hone, mul_zero] using ha.mul hb
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- A power series with coefficients in `[0, ∞]` is its constant term plus `t` times the series of
the shifted coefficients. -/
theorem tsum_mul_pow_eq_zero_add (a : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    ∑' k, a k * t ^ k = a 0 + t * ∑' k, a (k + 1) * t ^ k := by
  rw [tsum_eq_zero_add' CompleteLattice.summable, pow_zero, mul_one, ← ENNReal.tsum_mul_left]
  simp only [pow_succ', mul_left_comm]

/-- The constant term of a power series with coefficients in `[0, ∞]` is at most its sum. -/
theorem apply_zero_le_tsum_mul_pow (a : ℕ → ℝ≥0∞) (t : ℝ≥0∞) : a 0 ≤ ∑' k, a k * t ^ k :=
  le_self_add.trans_eq (tsum_mul_pow_eq_zero_add a t).symm

/-- The series `∑ k a_k t^k` is `t` times the series `∑ (k + 1) a_{k+1} t^k` of the derivative of
`∑ a_k t^k`. -/
theorem tsum_natCast_mul_mul_pow (a : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    ∑' k : ℕ, k * a k * t ^ k = t * ∑' k : ℕ, (k + 1) * a (k + 1) * t ^ k := by
  simpa using tsum_mul_pow_eq_zero_add (fun k ↦ k * a k) t

/-- The identity `t F'(t) + a_0 = F(t) + t² f'(t)` for `F(t) = ∑ a_k t^k` and
`f(t) = ∑ a_{k+1} t^k`, where the derivatives stand for their series. It holds for every `t` in
`[0, ∞]`, both sides being possibly infinite. -/
theorem tsum_natCast_mul_mul_pow_add (a : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    ∑' k : ℕ, k * a k * t ^ k + a 0 =
      ∑' k, a k * t ^ k + t ^ 2 * ∑' k : ℕ, (k + 1) * a (k + 2) * t ^ k := by
  have hsplit : ∑' k : ℕ, (k + 1) * a (k + 1) * t ^ k =
      t * (∑' k : ℕ, (k + 1) * a (k + 2) * t ^ k) + ∑' k, a (k + 1) * t ^ k := by
    rw [← tsum_natCast_mul_mul_pow fun k ↦ a (k + 1), ← tsum_add]
    simp only [add_mul, one_mul]
  rw [tsum_natCast_mul_mul_pow, hsplit, tsum_mul_pow_eq_zero_add a]
  ring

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
