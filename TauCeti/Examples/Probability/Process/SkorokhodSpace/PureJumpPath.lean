/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.CountingPath
public import TauCeti.Probability.Process.SkorokhodSpace.PureJumpPath
import Mathlib.Data.NNRat.Encodable
import TauCeti.Topology.Algebra.InfiniteSum.Extend

/-!
# Checks: càdlàg paths with infinitely many jumps in a bounded interval

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.PureJumpPath`,
and the finiteness of the set of large jumps, `TauCeti.Cadlag.finite_setOf_jumpSize_gt`:

* the path `x = ∑_{k ≥ 2} 2^{-k} 1_{[1 - 1 / k, ∞)}` (`accumulatingJumps`) has a jump of size
  `2^{-k}` at each time `1 - 1 / k`, and no other jump. These times accumulate at `1` from the left.
  The path is continuous at `1`, where its value is `1 / 2`, and only finitely many of its jumps are
  larger than any given `ε > 0`;
* the jumps of a càdlàg path at the times `1 - 1 / k` cannot all be larger than some `ε > 0`;
* some nondecreasing real path jumps exactly at the positive rational times, which are dense.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12, p. 122,
  for the finiteness of the set of jumps larger than `ε`.
-/

open Filter Function Set Topology TauCeti.Cadlag
open TauCeti.Examples.SkorokhodCountingPath (time time_pos time_lt_one time_injective
  infinite_range_time_inter_Iio)
open scoped NNReal

public section

namespace TauCeti.Examples.SkorokhodPureJumpPath

section AccumulatingJumps

/-- The path `∑_{k ≥ 2} 2^{-k} 1_{[1 - 1 / k, ∞)}`, whose jump at the time `1 - 1 / k` is
`2^{-k}`. -/
noncomputable def accumulatingJumps : Cadlag ℝ :=
  pureJumpPath (extend time (fun n ↦ (1 / 2) ^ (n + 2)) 0) fun _ ↦
    (time_injective.injOn.summable_subtype_extend_zero _).2
      (((summable_nat_add_iff 2).2 summable_geometric_two).subtype _)

/-- The value of the path at time `t` is `∑_{k ≥ 2} 2^{-k} 1_{[1 - 1 / k, ∞)}(t)`. -/
theorem accumulatingJumps_apply (t : ℝ≥0) :
    accumulatingJumps t = ∑' n, (Ici (time n)).indicator (fun _ ↦ (1 / 2) ^ (n + 2)) t := by
  rw [accumulatingJumps, pureJumpPath_apply, time_injective.injOn.tsum_subtype_extend_zero]
  exact (tsum_subtype (time ⁻¹' Iic t) fun n ↦ (1 / 2 : ℝ) ^ (n + 2)).trans
    (tsum_congr fun n ↦ by simp [indicator])

/-- The path has a jump of size `2^{-k}` at the time `1 - 1 / k`. -/
theorem jumpSize_accumulatingJumps_time (n : ℕ) :
    accumulatingJumps.jumpSize (time n) = (1 / 2) ^ (n + 2) := by
  simp [accumulatingJumps, (time_pos n).ne', time_injective.extend_apply]

/-- The jump times of the path are the times `1 - 1 / k`. -/
theorem setOf_jumpSize_accumulatingJumps_pos :
    {t | 0 < accumulatingJumps.jumpSize t} = range time := by
  refine Subset.antisymm (fun t ht ↦ by_contra fun h ↦ ?_) ?_
  · simp [accumulatingJumps, extend_apply' _ _ _ h] at ht
  · rintro _ ⟨n, rfl⟩
    simp only [mem_ofPred_eq, jumpSize_accumulatingJumps_time]
    positivity

/-- The path has infinitely many jumps before time `1`. -/
example : ({t | 0 < accumulatingJumps.jumpSize t} ∩ Iio 1).Infinite := by
  rw [setOf_jumpSize_accumulatingJumps_pos]
  exact infinite_range_time_inter_Iio

/-- The path is continuous at time `1`, where its jump times accumulate. -/
example : ContinuousAt accumulatingJumps 1 := by
  by_contra h
  obtain ⟨n, hn⟩ := setOf_jumpSize_accumulatingJumps_pos.subset ((jumpSize_pos_iff _ _).2 h)
  exact (time_lt_one n).ne hn

/-- The value of the path at time `1` is `1 / 2`. -/
example : accumulatingJumps 1 = 1 / 2 := by
  simp only [accumulatingJumps_apply, mem_Ici, (time_lt_one _).le, indicator_of_mem, pow_add]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

/-- Only finitely many jumps of the path are larger than a given `ε > 0`. -/
example {ε : ℝ} (hε : 0 < ε) : {t | ε < accumulatingJumps.jumpSize t}.Finite := by
  refine (accumulatingJumps.finite_setOf_jumpSize_gt 1 hε).1.subset fun t ht ↦ ⟨?_, ht⟩
  obtain ⟨n, rfl⟩ := setOf_jumpSize_accumulatingJumps_pos.subset (hε.trans ht)
  exact (time_lt_one n).le

/-- The jumps at the times `1 - 1 / k` cannot all be larger than some `ε > 0`. -/
example {E : Type*} [PseudoMetricSpace E] (x : Cadlag E) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, x.jumpSize (time n) ≤ ε := by
  by_contra! h
  exact infinite_range_of_injective time_injective <|
    (x.finite_setOf_jumpSize_gt 1 hε).1.subset <|
      range_subset_iff.2 fun n ↦ ⟨(time_lt_one n).le, h n⟩

end AccumulatingJumps

/-- Some nondecreasing real càdlàg path jumps exactly at the positive rational times. -/
example : ∃ x : Cadlag ℝ, Monotone x ∧
    ∀ t, ¬ContinuousAt x t ↔ t ≠ 0 ∧ ∃ q : ℚ≥0, (q : ℝ≥0) = t := by
  obtain ⟨x, hx, hA⟩ := ((countable_range ((↑) : ℚ≥0 → ℝ≥0)).mono
    sdiff_subset).exists_monotone_setOf_jumpSize_pos_eq (notMem_sdiff_of_mem (mem_singleton 0))
  refine ⟨x, hx, fun t ↦ ?_⟩
  rw [← jumpSize_pos_iff]
  exact (Set.ext_iff.1 hA t).trans (by simp [and_comm])

end TauCeti.Examples.SkorokhodPureJumpPath
