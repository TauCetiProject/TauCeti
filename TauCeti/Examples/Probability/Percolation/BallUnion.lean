/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Cluster
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Worked examples: unions of balls and percolation

Two configurations of unit balls, one that does not connect and one that percolates.

* `TauCeti.two_notMem_originCluster`: in `ℝ`, the balls of radius `1` centred at `0` and `2` are
  tangent. They are open, so they do not meet, and `2` is not in the cluster of the origin. With
  closed balls the union would be an interval.
* `TauCeti.percolates_sum_dirac_zsmul`: in a real normed space, unit balls centred at the integer
  multiples of a unit vector cover a line, so they percolate.
-/

public section

open MeasureTheory Measure Set Metric

namespace TauCeti

/-- The open unit balls of `ℝ` centred at `0` and `2` are tangent, and `2` is not in the cluster of
the origin. -/
theorem two_notMem_originCluster :
    (2 : ℝ) ∉ (dirac ((0 : ℝ), (1 : ℝ)) + dirac ((2 : ℝ), (1 : ℝ))).originCluster := by
  intro h
  rw [originCluster_def] at h
  have h0 := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  -- The component is an interval containing `0` and `2`, hence the uncovered point `1`.
  have h1 := connectedComponentIn_subset _ _ (isPreconnected_connectedComponentIn.Icc_subset
    (mem_connectedComponentIn h0) h (show (1 : ℝ) ∈ Icc 0 2 by norm_num))
  norm_num [ballUnion_add, Real.dist_eq] at h1

/-- Unit balls centred at the integer multiples of a unit vector percolate. -/
theorem percolates_sum_dirac_zsmul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {v : E} (hv : ‖v‖ = 1) :
    (sum fun k : ℤ ↦ dirac ((k : ℝ) • v, (1 : ℝ))).Percolates := by
  have hline : range (fun t : ℝ ↦ t • v) ⊆
      (sum fun k : ℤ ↦ dirac ((k : ℝ) • v, (1 : ℝ))).originCluster := by
    rw [originCluster_def]
    refine (isPreconnected_range (by fun_prop)).subset_connectedComponentIn ⟨0, zero_smul ℝ v⟩ ?_
    rintro _ ⟨t, rfl⟩
    rw [ballUnion_sum]
    refine mem_iUnion.2 ⟨round t, ?_⟩
    rw [mem_ballUnion_iff, dirac_apply_of_mem]
    · exact one_ne_zero
    · simp only [mem_ofPred_eq, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
      exact (abs_sub_round t).trans_lt (by norm_num)
  rw [percolates_iff]
  intro hb
  obtain ⟨C, hC⟩ := (hb.subset hline).exists_norm_le
  have := hC _ ⟨|C| + 1, rfl⟩
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

/-- The measurability of the percolation event applies to Euclidean space. -/
example (d : ℕ) : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | μ.Percolates} :=
  measurableSet_setOf_percolates

end TauCeti
