/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Measurability of the inclusion between balls

In a real normed space, the pairs `(c, r)` of a centre and a radius such that `ball c r` contains a
given ball form a measurable set. When the space is nontrivial and the given ball `ball x s` is
nonempty, these are the pairs with `s + dist x c ≤ r`.

## Main statements

* `TauCeti.measurableSet_setOf_ball_subset_ball`: the measurability of the inclusion of a fixed
  ball in `ball c r`, as a condition on `(c, r)`.
-/

public section

open MeasureTheory Set Metric

namespace TauCeti

/-- The pairs `(c, r)` such that `ball c r` contains the fixed ball `ball x s` form a measurable
set. -/
theorem measurableSet_setOf_ball_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (x : E) (s : ℝ) :
    MeasurableSet {p : E × ℝ | ball x s ⊆ ball p.1 p.2} := by
  rcases le_or_gt s 0 with hs | hs
  · simp [ball_eq_empty.2 hs]
  have hd : Measurable fun p : E × ℝ ↦ dist x p.1 :=
    (continuous_const.dist continuous_id).measurable.comp measurable_fst
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h (p : E × ℝ) : ball x s ⊆ ball p.1 p.2 ↔ dist x p.1 < p.2 :=
      ⟨fun h ↦ h (mem_ball_self hs), fun h y _ ↦ Subsingleton.elim x y ▸ h⟩
    simp only [h]
    exact measurableSet_lt hd measurable_snd
  · simp only [ball_subset_ball_iff hs]
    exact measurableSet_le (hd.const_add s) measurable_snd

end TauCeti
