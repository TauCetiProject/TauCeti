/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Lebesgue measure on the line as a sum over translated cells

The translates `[a + q L, a + (q + 1) L)`, `q : ℤ`, of a half-open cell of length `L > 0`
partition the line, so Lebesgue measure is the sum of its restrictions to them. This lets an
integral over the line be computed cell by cell, for instance over the top cells of a dyadic grid.

## Main results

* `TauCeti.volume_eq_sum_restrict_Ico_add_zsmul`: Lebesgue measure on the line is the sum of
  its restrictions to the translated cells.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Lebesgue measure on the line is the sum of its restrictions to the translates of a
half-open cell of positive length. -/
theorem volume_eq_sum_restrict_Ico_add_zsmul (a : ℝ) {L : ℝ} (hL : 0 < L) :
    (volume : Measure ℝ) =
      Measure.sum fun q : ℤ ↦ volume.restrict (Ico (a + q • L) (a + q • L + L)) := by
  have hcells (q : ℤ) : Ico (a + q • L) (a + q • L + L) = Ico (a + q • L) (a + (q + 1) • L) := by
    rw [add_smul, one_smul, add_assoc]
  simp_rw [hcells]
  rw [← Measure.restrict_iUnion (pairwise_disjoint_Ico_add_zsmul a L) fun _ ↦ measurableSet_Ico,
    iUnion_Ico_add_zsmul hL, Measure.restrict_univ]

end TauCeti
