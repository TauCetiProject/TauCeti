/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.MetricSpace.Plump

import TauCeti.MeasureTheory.Covering.Besicovitch

/-!
# Haar measure of plump sets

In a finite-dimensional real normed space with an additive Haar measure, a set `s` that is plump up
to some scale `R > 0` with some ratio `δ > 0` agrees with its interior up to a null set. Indeed the
small balls provided by plumpness lie in the interior, so `s \ interior s` is porous, and porous
sets are null. In particular plump sets are null-measurable, although the definition imposes no
measurability.

## Main statements

* `Set.IsPlump.interior_ae_eq`: a plump set is almost everywhere equal to its interior.
* `Set.IsPlump.nullMeasurableSet`: plump sets are null-measurable.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Set.IsPlump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E} {R δ : ℝ}

/-- A set that is plump up to a scale `R > 0` with ratio `δ > 0` agrees with its interior up to a
null set for an additive Haar measure. -/
theorem interior_ae_eq (hs : s.IsPlump R δ) (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R)
    (hδ : 0 < δ) : interior s =ᵐ[μ] s := by
  refine ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 interior_subset], ?_⟩
  refine TauCeti.measure_eq_zero_of_forall_exists_ball_subset_closedBall_sdiff μ fun x hx ↦
    ⟨δ, hδ, Eventually.frequently ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  obtain ⟨y, hy⟩ := hs.exists_ball_subset hx.1 hr.1 hr.2
  exact ⟨y, fun z hz ↦ ⟨ball_subset_closedBall (hy hz).1, fun h ↦
    h.2 (interior_maximal (hy.trans inter_subset_right) isOpen_ball hz)⟩⟩

/-- A set that is plump up to a scale `R > 0` with ratio `δ > 0` is null-measurable for an additive
Haar measure. -/
theorem nullMeasurableSet (hs : s.IsPlump R δ) (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R)
    (hδ : 0 < δ) : NullMeasurableSet s μ :=
  isOpen_interior.measurableSet.nullMeasurableSet.congr (hs.interior_ae_eq μ hR hδ)

end Set.IsPlump
