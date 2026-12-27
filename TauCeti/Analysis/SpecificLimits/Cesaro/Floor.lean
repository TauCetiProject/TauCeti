/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FloorStep

/-!
# Averages of arrays as integrals over macroscopic positions

The average `N⁻¹ ∑_{j < N} f j` is the integral over `u ∈ [0, 1]` of the entry of `f` at the
position `⌊N u⌋`. For an array `f i j`, `j < N i`, of bounded entries this reduces the limit of
the row averages to the limits of the entries at the positions `⌊N i u⌋` with `u` fixed: if these
tend to `g u` for almost every `u ∈ (0, 1)`, then the averages tend to `∫ u in 0..1, g u`. The
convergence at a fixed macroscopic position `u` is often much easier to establish than any uniform
statement over the row, since the finitely many, or proportionally few, first entries are
invisible.

In probability this computes limit laws at a uniformly sampled index.

## Main results

* `TauCeti.inv_smul_sum_range_eq_integral_floor`: an average as an integral over `[0, 1]`.
* `TauCeti.tendsto_inv_smul_sum_range_of_tendsto_floor`: convergence of the averages of an array
  from convergence at almost every macroscopic position.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Averages as integrals.** The average of the first `N` terms of a sequence is the integral
over `u ∈ [0, 1]` of its term at the position `⌊N u⌋`. -/
theorem inv_smul_sum_range_eq_integral_floor (f : ℕ → E) {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ)⁻¹ • ∑ j ∈ range N, f j = ∫ u in (0 : ℝ)..1, f ⌊N * u⌋₊ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simpa [hN', div_inv_eq_mul, mul_comm] using (intervalIntegral_floor_div f (N : ℝ)⁻¹ N).symm

/-- **Averages of bounded arrays.** Let the rows `f i j`, `j < N i`, be eventually bounded by a
common constant. If for almost every `u ∈ (0, 1)` the entries at the positions `⌊N i u⌋` tend to
`g u`, then the row averages tend to `∫ u in 0..1, g u`. -/
theorem tendsto_inv_smul_sum_range_of_tendsto_floor {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N : ι → ℕ} {f : ι → ℕ → E} {g : ℝ → E} {C : ℝ}
    (hN : ∀ᶠ i in l, N i ≠ 0) (hC : ∀ᶠ i in l, ∀ j < N i, ‖f i j‖ ≤ C)
    (hf : ∀ᵐ u : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ f i ⌊N i * u⌋₊) l (𝓝 (g u))) :
    Tendsto (fun i ↦ (N i : ℝ)⁻¹ • ∑ j ∈ range (N i), f i j) l (𝓝 (∫ u in (0 : ℝ)..1, g u)) := by
  refine Tendsto.congr' (hN.mono fun i hi ↦ (inv_smul_sum_range_eq_integral_floor (f i) hi).symm) ?_
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (.of_forall fun i ↦ ?_) ?_ (integrable_const C) hf
  · exact ((StronglyMeasurable.of_discrete (f := f i)).comp_measurable
      (Nat.measurable_floor.comp (measurable_const_mul _))).aestronglyMeasurable
  · filter_upwards [hN, hC] with i hi hCi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine hCi _ ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hu.1.le)).2 ?_)
    exact mul_lt_of_lt_one_right (by positivity) hu.2

end TauCeti
