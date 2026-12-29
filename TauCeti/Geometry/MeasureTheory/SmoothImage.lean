/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Images of embedded manifolds have locally finite Hausdorff measure

Let `f : M → N` be a map of manifolds which is a topological embedding and is `C¹` at a point `a`,
where `M` has dimension `d`, possibly with boundary or corners. Then the image `f(M)`, read in the
chart of `N` at `f a`, has finite `d`-dimensional Hausdorff measure near `f a`
(`ContMDiffAt.exists_mem_nhds_hausdorffMeasure_image_extChartAt_lt_top`). In charts `f` is Lipschitz
near `a`, and every point of `f(M)` near `f a` is the image of a point near `a`.

The local finiteness of the area of a closed set is the hypothesis under which pseudoholomorphic
discs through a given point are constructed whose preimage of the set is compact and countable, see
`TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Disc`.
-/

public section

open Metric Module Set Topology
open scoped ContDiff Manifold MeasureTheory

variable {F H' M E H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- **The image of an embedding has finite Hausdorff measure near a point where it is `C¹`.** Let
`f : M → N` induce the topology of `M`, a manifold modelled on a finite-dimensional space `F`,
possibly with boundary or corners, and let `f` be `C¹` at `a`. Then `f a` has a neighbourhood `U`
such that the image of `f(M) ∩ U` in the extended chart at `f a` has finite `(dim F)`-dimensional
Hausdorff measure. -/
theorem ContMDiffAt.exists_mem_nhds_hausdorffMeasure_image_extChartAt_lt_top {f : M → N} {a : M}
    (hf : ContMDiffAt I' I 1 f a) (hfi : IsInducing f) :
    ∃ U ∈ 𝓝 (f a), μH[finrank ℝ F] (extChartAt I (f a) '' (range f ∩ U)) < ⊤ := by
  borelize F
  -- The coordinate expression `g` of `f` is Lipschitz on the part of the model in a ball
  -- about the coordinates of `a`.
  obtain ⟨-, hg⟩ := contMDiffAt_iff.1 hf
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith I'.convex_range
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhdsWithin_iff.1 ht
  -- The points of `f(M)` near `f a` are images of points with coordinates in this ball.
  have hV : (extChartAt I' a).source ∩ extChartAt I' a ⁻¹' ball (extChartAt I' a a) δ ∈ 𝓝 a :=
    Filter.inter_mem (extChartAt_source_mem_nhds a)
      ((continuousAt_extChartAt a).preimage_mem_nhds (ball_mem_nhds _ hδ))
  rw [hfi.nhds_eq_comap] at hV
  obtain ⟨U, hU, hUV⟩ := hV
  refine ⟨U, hU, (MeasureTheory.measure_mono ?_).trans_lt
    ((hK.mono hδt).hausdorffMeasure_image_lt_top (isBounded_ball.subset inter_subset_left))⟩
  rintro _ ⟨_, ⟨⟨b, rfl⟩, hb⟩, rfl⟩
  obtain ⟨hbs, hbδ⟩ := hUV hb
  exact ⟨_, ⟨hbδ, mem_range_self _⟩,
    by simp only [Function.comp_apply, (extChartAt I' a).left_inv hbs]⟩
