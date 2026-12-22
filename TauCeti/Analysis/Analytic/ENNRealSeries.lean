/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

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
* `ENNReal.tendsto_tsum_mul_pow_nhdsLT`: the sum is left-continuous.
* `ENNReal.continuousOn_tsum_mul_pow`: the sum is continuous on `[0, T]` when it is finite at `T`.
* `ENNReal.tsum_natCast_mul_mul_pow_ne_top`: `∑ k a_k s^k < ∞` when `s < T` and the sum is finite
  at `T`.
* `ENNReal.tsum_coe_mul_pow_ne_top_of_lt_radius`,
  `ENNReal.le_radius_of_tsum_coe_mul_pow_ne_top`: comparison with the radius of convergence.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- A power series with coefficients in `[0, ∞]` is a monotone function on `[0, ∞]`. -/
theorem monotone_tsum_mul_pow (a : ℕ → ℝ≥0∞) : Monotone fun t : ℝ≥0∞ ↦ ∑' k, a k * t ^ k :=
  fun _ _ h ↦ _root_.tsum_le_tsum fun _ ↦ by gcongr

/-- A power series with coefficients in `[0, ∞]` is left-continuous at every point of `[0, ∞]`,
also where its sum is infinite. -/
theorem tendsto_tsum_mul_pow_nhdsLT (a : ℕ → ℝ≥0∞) (T : ℝ≥0∞) :
    Tendsto (fun t ↦ ∑' k, a k * t ^ k) (𝓝[<] T) (𝓝 (∑' k, a k * T ^ k)) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT.bot_lt⟩
  have h := (monotone_tsum_mul_pow a).tendsto_nhdsLT T
  convert h using 2
  apply le_antisymm
  · rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hs : Tendsto (fun t ↦ ∑ k ∈ s, a k * t ^ k) (𝓝[<] T) (𝓝 (∑ k ∈ s, a k * T ^ k)) :=
      tendsto_finsetSum _ fun k _ ↦ ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_pow k).tendsto T |>.mono_left nhdsWithin_le_nhds)
        (Or.inl (pow_ne_zero k hT))
    exact le_of_tendsto_of_tendsto' hs h fun t ↦ _root_.sum_le_tsum s
  · refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact monotone_tsum_mul_pow a (le_of_lt ht)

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

/-- If the power series `∑ a_k t^k` with coefficients in `[0, ∞]` is finite at `T`, then
`∑ k a_k s^k` is finite for every `s < T`. -/
theorem tsum_natCast_mul_mul_pow_ne_top {a : ℕ → ℝ≥0∞} {s T : ℝ≥0∞} (hs : s < T)
    (h : ∑' k, a k * T ^ k ≠ ∞) : ∑' k : ℕ, k * a k * s ^ k ≠ ∞ := by
  obtain ⟨u, hsu, huT⟩ := exists_between hs
  have hu0 : u ≠ 0 := hsu.ne_bot
  have hut : u ≠ ∞ := huT.ne_top
  have hr : s / u < 1 := by
    rwa [ENNReal.div_lt_iff (Or.inl hu0) (Or.inl hut), one_mul]
  -- `k r^k ≤ ∑_{i < k} r^i ≤ (1 - r)⁻¹` for `r = s / u < 1`
  have hbound (k : ℕ) : (k : ℝ≥0∞) * (s / u) ^ k ≤ (1 - s / u)⁻¹ := by
    calc (k : ℝ≥0∞) * (s / u) ^ k = ∑ _i ∈ Finset.range k, (s / u) ^ k := by simp
      _ ≤ ∑ i ∈ Finset.range k, (s / u) ^ i :=
        Finset.sum_le_sum fun i hi ↦ pow_le_pow_right_of_le_one hr.le (Finset.mem_range.1 hi).le
      _ ≤ (1 - s / u)⁻¹ := (_root_.sum_le_tsum _).trans (ENNReal.tsum_geometric _).le
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
    (ne_top_of_le_ne_top h (monotone_tsum_mul_pow a huT.le))) ?_
  rw [← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun k ↦ ?_
  calc (k : ℝ≥0∞) * a k * s ^ k = k * (s / u) ^ k * (a k * u ^ k) := by
        nth_rw 1 [← ENNReal.div_mul_cancel hu0 hut (b := s)]
        ring
    _ ≤ (1 - s / u)⁻¹ * (a k * u ^ k) := by gcongr; exact hbound k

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

end ENNReal
