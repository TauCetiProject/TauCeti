/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Box-counting dimension in finite-dimensional normed spaces

A bounded subset of a real seminormed space of finite dimension `n` is covered by a constant
multiple of `ε ^ (-n)` balls of radius `ε ≤ 1`, by the volumetric bound
`TauCeti.coveringNumber_le_of_subset_closedBall`. Its box-counting dimensions are therefore at most
`n`.

## Main results

* `Bornology.IsBounded.upperBoxDim_le_finrank`: a bounded set has upper box-counting dimension at
  most the dimension of the space.
* `NNReal.upperBoxDim_le_one_of_isBounded`: a bounded set of nonnegative reals has upper
  box-counting dimension at most one.
-/

public section

open Filter Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

/-- A bounded subset of a finite-dimensional real seminormed space has upper box-counting dimension
at most the dimension of the space. -/
theorem Bornology.IsBounded.upperBoxDim_le_finrank {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ finrank ℝ E := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall 0
  have hr' : A ⊆ closedBall (0 : E) (r.toNNReal : ℝ) :=
    hr.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal r))
  rw [← ENNReal.coe_natCast]
  refine upperBoxDim_le_of_eventually_le_mul (C := (1 + 2 * r.toNNReal) ^ finrank ℝ E)
    (by finiteness) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have h1 : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := ENNReal.one_le_inv.2 (by exact_mod_cast hε.2)
  calc (coveringNumber ε A : ℝ≥0∞)
      ≤ (1 + 2 * r.toNNReal / ε) ^ finrank ℝ E := coveringNumber_le_of_subset_closedBall hr'
    _ ≤ (1 + 2 * r.toNNReal) ^ finrank ℝ E * (ε : ℝ≥0∞)⁻¹ ^ ((finrank ℝ E : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_natCast, ENNReal.rpow_natCast, ← mul_pow, add_mul, one_mul, div_eq_mul_inv]
        gcongr

/-- A bounded set of nonnegative real numbers has upper box-counting dimension at most one. -/
theorem NNReal.upperBoxDim_le_one_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ 1 := by
  rw [← NNReal.isometry_coe.upperBoxDim_image]
  simpa using (NNReal.isometry_coe.lipschitzWith.isBounded_image hA).upperBoxDim_le_finrank
