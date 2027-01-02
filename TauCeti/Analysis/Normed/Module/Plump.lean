/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Topology.MetricSpace.Plump

/-!
# The ratio of plump sets in normed spaces

In a nontrivial real normed space a ball of radius `r ≥ 0` has diameter `2 r`, so a ball contained
in another one has the smaller radius. Hence a nonempty set that is plump up to some positive scale
has ratio at most one. In a general pseudometric space the ratio can be larger, since a ball of
large radius may be contained in one of small radius.

## Main statements

* `Set.IsPlump.le_one`: the ratio of a nonempty set that is plump up to a positive scale is at most
  one, in a nontrivial real normed space.
-/

public section

open Metric Set

/-- In a nontrivial normed space the ratio of a nonempty set that is plump up to a scale `R > 0` is
at most one. -/
theorem Set.IsPlump.le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {s : Set E} {R δ : ℝ} (hs : s.IsPlump R δ) (hR : 0 < R) (hne : s.Nonempty) : δ ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hs.exists_ball_subset hx hR le_rfl
  by_contra! hδ
  have h := diam_mono (hy.trans inter_subset_left) isBounded_ball
  rw [diam_ball_eq y (by positivity), diam_ball_eq x hR.le] at h
  nlinarith
