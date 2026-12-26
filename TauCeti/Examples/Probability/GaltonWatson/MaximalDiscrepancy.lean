/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.MaximalDiscrepancy
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic

/-!
# Examples: the maximal distance between the height process and the walk of a critical forest

Checks for `TauCeti.Probability.GaltonWatson.MaximalDiscrepancy`.

* For geometric offspring of parameter `½`, the variance is `2` and the constant `2 / σ²` is `1`, so
  the height process is compared with the walk above its running minimum itself.
* The bound by finitely many fixed times holds for every constant `c`, also when the height process
  is not close to `c (S - I)`. For `c = 0` it concerns the maximum of the height process.
* Closeness at fixed times is necessary for uniform closeness, as well as sufficient.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory TauCeti
open unitInterval (half)
open scoped NNReal Topology

namespace TauCeti.Examples.GaltonWatsonMaximalDiscrepancy

open GaltonWatsonLocalLimit

/-- Geometric offspring of parameter `½`: the bound over the vertices `k < 2 n`, for the constant
`2 / σ² = 1`. -/
example (h : ∀ t : ℝ≥0, TendstoInMeasure (infinitePi fun _ : ℕ ↦ geometricMeasure half)
      (fun (n : ℕ) x ↦ (forestHeight x ⌊t * n⌋₊ -
        2 / Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] * (forestWalk x ⌊t * n⌋₊ -
          (range (⌊t * n⌋₊ + 1)).inf' nonempty_range_add_one (forestWalk x))) / √n) atTop 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ geometricMeasure half)
      {x | ∃ k : ℕ, k < 2 * n ∧ ε * √n < |(forestHeight x k : ℝ) -
        (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_infinitePi_exists_lt_abs_forestHeight_sub offspringMean_geometricMeasure_half
      (memLp_two_of_variance_ne_zero .of_discrete
        (by rw [variance_geometricMeasure_half]; exact two_ne_zero)) h 2 hε) (fun _ ↦ zero_le)
    fun n ↦ measure_mono fun x ⟨k, hk, hlt⟩ ↦ ⟨k, by exact_mod_cast hk.le, ?_⟩
  simpa only [variance_geometricMeasure_half, div_self (two_ne_zero' ℝ), one_mul] using hlt

/-- Up to `δ`, the probability that the maximum of the height process exceeds `ε √n` is bounded by
the sum over finitely many fixed times of the probabilities that its value exceeds `(ε / 2) √n`. -/
example {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ s : Finset ℝ≥0, ∀ n : ℕ,
    (infinitePi fun _ : ℕ ↦ geometricMeasure half).real
        {x | ∃ k : ℕ, k ≤ (1 : ℝ) * n ∧ ε * √n < forestHeight x k} ≤
      δ + ∑ t ∈ s, (infinitePi fun _ : ℕ ↦ geometricMeasure half).real
        {x | ε / 2 * √n < forestHeight x ⌊t * n⌋₊} := by
  simpa only [zero_mul, sub_zero, Nat.abs_cast] using
    exists_finset_infinitePi_real_exists_lt_abs_forestHeight_sub_le
      offspringMean_geometricMeasure_half (memLp_two_of_variance_ne_zero .of_discrete
        (by rw [variance_geometricMeasure_half]; exact two_ne_zero)) 0 1 hε hδ

/-- Uniform closeness implies closeness at fixed times, for every offspring law. -/
example {ν : Measure ℕ} [IsProbabilityMeasure ν] {c : ℝ}
    (h : ∀ A ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν)
      {x | ∃ k : ℕ, k ≤ A * n ∧ ε * √n < |forestHeight x k - c *
        (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|})
      atTop (𝓝 0)) (t : ℝ≥0) :
    TendstoInMeasure (infinitePi fun _ : ℕ ↦ ν)
      (fun (n : ℕ) x ↦ (forestHeight x ⌊t * n⌋₊ - c * (forestWalk x ⌊t * n⌋₊ -
        (range (⌊t * n⌋₊ + 1)).inf' nonempty_range_add_one (forestWalk x))) / √n) atTop 0 := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (h t (ε / 2) (half_pos hε)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  refine measure_mono fun x hx ↦
    ⟨⌊t * n⌋₊, by exact_mod_cast Nat.floor_le (zero_le (a := t * n)), ?_⟩
  rw [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_div, Real.norm_eq_abs,
    Real.norm_of_nonneg hsqrt.le, le_div_iff₀ hsqrt] at hx
  exact (mul_lt_mul_of_pos_right (half_lt_self hε) hsqrt).trans_le hx

end TauCeti.Examples.GaltonWatsonMaximalDiscrepancy
