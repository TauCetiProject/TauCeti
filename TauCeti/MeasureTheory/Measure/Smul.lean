/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Order, positivity and trims of scalar multiples of measures

If `a μ ≤ b μ` for a nonzero measure `μ` and a positive scalar `a`, then `b` is positive.
Restricting a measure to a sub-σ-algebra commutes with scalar multiplication.

## Main results

* `MeasureTheory.Measure.le_smul_of_forall_lt_le_smul`: domination by every larger scalar
  gives domination by the limiting positive scalar.
* `MeasureTheory.Measure.pos_of_smul_le_smul`: if `a μ ≤ b μ` for a nonzero measure `μ`, with
  `a > 0`, then `b > 0`.
* `MeasureTheory.Measure.trim_smul`: `(c • μ).trim hm = c • μ.trim hm`.
-/

public section

open Filter Set
open scoped Topology
open scoped ENNReal NNReal

namespace MeasureTheory

namespace Measure

/-- If `a μ ≤ b μ` for a nonzero measure `μ`, with `a > 0`, then `b > 0`. -/
theorem pos_of_smul_le_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : ℝ≥0∞}
    (ha : 0 < a) (h : a • μ ≤ b • μ) (hμ : μ ≠ 0) : 0 < b := by
  refine pos_iff_ne_zero.2 fun h0 => hμ ?_
  rw [h0, zero_smul, Measure.nonpos_iff_eq_zero'] at h
  exact (Measure.ennreal_smul_eq_zero.mp h).resolve_left ha.ne'

/-- Domination by every larger positive scalar implies domination by the scalar itself. -/
theorem le_smul_of_forall_lt_le_smul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {c : ℝ≥0} (hc : 0 < c) (h : ∀ d > c, μ ≤ d • ν) : μ ≤ c • ν := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hlim : Tendsto (fun d : ℝ≥0 ↦ (d : ℝ≥0∞) * ν A) (𝓝[>] c) (𝓝 ((c : ℝ≥0∞) * ν A)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| (ENNReal.continuousAt_mul_const
      (Or.inr (by exact_mod_cast hc.ne'))).comp ENNReal.continuous_coe.continuousAt
  refine ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono fun d hd ↦ ?_
  have hle := Measure.le_iff.1 (h d hd) A hA
  rw [smul_apply] at hle
  exact hle

/-- Trimming a measure to a sub-σ-algebra commutes with scalar multiplication. -/
theorem trim_smul {α R : Type*} {m m0 : MeasurableSpace α} [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (μ : Measure[m0] α) (hm : m ≤ m0) :
    (c • μ).trim hm = c • μ.trim hm :=
  @Measure.ext _ m _ _ fun s hs ↦ by simp [trim_measurableSet_eq hm hs]

end Measure

end MeasureTheory
