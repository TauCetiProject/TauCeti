/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace

/-!
# Finite bundle atlases up to the boundary of the chart images

Let `A` be a finite bundle atlas of a fibre bundle `V` over a manifold `M`. The closure of the chart
image `A.image i` is a compact subset of the open set of points `y` of the target of chart `i` with
`(A.chart i).symm y` in the base set of the trivialization `A.triv i`. The readings of sections and
the bundle charts of the total space are therefore defined and regular up to the boundary of the
chart images. This file records these facts.

## Main results

* `TauCeti.FiniteBundleAtlas.compactSpace_closure_image`: the closures of the chart images are
  compact spaces.
* `TauCeti.FiniteBundleAtlas.continuousOn_coord_closure`: the readings of a continuous section are
  continuous on the closures of the chart images.
* `TauCeti.FiniteBundleAtlas.totalSpaceChart_coord`,
  `TauCeti.FiniteBundleAtlas.continuousOn_totalSpaceChart`,
  `TauCeti.FiniteBundleAtlas.contMDiffAt_totalSpaceChart`: the bundle charts carry the readings of
  sections back to the sections, and are continuous and smooth, on the larger open sets.
-/

public section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.FiniteBundleAtlas

section Continuous

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (A : FiniteBundleAtlas E M F V)

/-- The closure of a chart image is compact. -/
instance compactSpace_closure_image [T2Space E] (i : Fin A.n) :
    CompactSpace (closure (A.image i : Set E)) :=
  isCompact_iff_compactSpace.1 (A.isCompact_closure_image i)

/-- The chart expressions of a continuous section are continuous on the closure of the chart
image. -/
theorem continuousOn_coord_closure [T2Space E] {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (i : Fin A.n) :
    ContinuousOn (A.coord i s) (closure (A.image i : Set E)) := by
  have hsub := A.closure_image_subset_target_inter_preimage_baseSet i
  refine (continuous_snd.comp_continuousOn ((A.triv i).continuousOn.comp
    (hs.comp_continuousOn ((A.chart i).continuousOn_symm.mono fun y hy ↦ (hsub hy).1))
      fun y hy ↦ ?_)).congr fun y _ ↦ A.coord_def i s y
  exact (A.triv i).mem_source.2 (hsub hy).2

variable [∀ x, Zero (V x)]

/-- The bundle chart `i` carries the reading of a section at `y` back to the section, at every `y`
over which `V` is trivialized in chart `i`. -/
theorem totalSpaceChart_coord {i : Fin A.n} (s : ∀ x, V x) {y : E}
    (hy : (A.chart i).symm y ∈ (A.triv i).baseSet) :
    A.totalSpaceChart i (y, A.coord i s y) = ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩ := by
  rw [totalSpaceChart_def, A.coord_def, (A.triv i).symm_apply_apply_mk hy]

/-- The bundle chart `i` is continuous over the part of the target of chart `i` over which `V` is
trivialized. -/
theorem continuousOn_totalSpaceChart (i : Fin A.n) :
    ContinuousOn (A.totalSpaceChart i)
      (((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) ×ˢ univ) := by
  have h : ContinuousOn (fun z : E × F ↦ ((A.chart i).symm z.1, z.2))
      (((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) ×ˢ univ) :=
    ((A.chart i).continuousOn_symm.comp continuousOn_fst
      (mapsTo_fst_prod.mono_right inter_subset_left)).prodMk continuousOn_snd
  exact ((A.triv i).toOpenPartialHomeomorph.continuousOn_symm.comp h fun z hz ↦
    (A.triv i).mem_target.2 hz.1.2).congr fun z hz ↦
      (A.totalSpaceChart_def i z).trans ((A.triv i).mk_symm hz.1.2 z.2)

end Continuous

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- The bundle chart `i` of a `C^n` vector bundle is `C^n` at the points over the part of the target
of chart `i` over which `V` is trivialized. -/
theorem contMDiffAt_totalSpaceChart {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [ContMDiffVectorBundle n F V 𝓘(ℝ, E)] {i : Fin A.n} {z : E × F}
    (hz : z.1 ∈ (A.chart i).target) (hzb : (A.chart i).symm z.1 ∈ (A.triv i).baseSet) :
    ContMDiffAt 𝓘(ℝ, E × F) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (A.totalSpaceChart i) z := by
  have h₁ : ContMDiffAt 𝓘(ℝ, E × F) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      (fun z : E × F ↦ ((A.chart i).symm z.1, z.2)) z :=
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := n) (x := A.center i)).contMDiffAt
      ((A.chart i).open_target.mem_nhds hz)).comp _ contDiff_fst.contMDiff.contMDiffAt).prodMk
        contDiff_snd.contMDiff.contMDiffAt
  have h₂ := (((A.triv i).contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := n)).contMDiffAt
    ((A.triv i).open_target.mem_nhds ((A.triv i).mem_target.2 hzb))).comp z h₁
  refine h₂.congr_of_eventuallyEq ?_
  have ho := (((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).prod
    (isOpen_univ (X := F))).mem_nhds (x := z) ⟨⟨hz, hzb⟩, mem_univ _⟩
  filter_upwards [ho] with z' hz'
  exact (A.totalSpaceChart_def i z').trans ((A.triv i).mk_symm hz'.1.2 z'.2)

end Smooth

end TauCeti.FiniteBundleAtlas
