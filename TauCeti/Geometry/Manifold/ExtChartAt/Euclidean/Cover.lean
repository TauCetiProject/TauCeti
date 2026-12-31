/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans

/-!
# Countably many charts with values in a Euclidean space

A second countable `C^n` manifold without boundary, modelled on a finite-dimensional real normed
space, is covered by the domains of countably many `C^n` charts with values in a Euclidean space
(`TauCeti.Manifold.exists_countable_euclidean_charts`). The charts are open partial homeomorphisms,
so that measure-theoretic statements on the manifold can be checked in Euclidean space.
-/

public section

open Function Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless] (n : ℕ∞ω)
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N] [IsManifold J n N]

/-- A second countable manifold without boundary is covered by countably many `C^n` charts with
values in a Euclidean space. -/
theorem exists_countable_euclidean_charts [SecondCountableTopology N] :
    ∃ (t : Set N) (e : t → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (finrank ℝ F)))),
      t.Countable ∧ (∀ i, ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) n (e i)
        (e i).source) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) J n (e i).symm (e i).target) ∧
      ⋃ i, (e i).source = univ := by
  let L : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := toEuclidean
  let e (x : N) := (chartAt G x).extendTrans J L.toHomeomorph
  have hsource (x : N) : (e x).source = (chartAt G x).source :=
    OpenPartialHomeomorph.extendTrans_source _ _ _
  obtain ⟨t, htc, ht⟩ := _root_.countable_cover_nhds fun x : N ↦
    (e x).open_source.mem_nhds (hsource x ▸ mem_chart_source G x)
  refine ⟨t, fun i ↦ e i, htc, fun i ↦ ?_, fun i ↦ ?_, by rwa [iUnion_coe_set]⟩
  · rw [hsource, OpenPartialHomeomorph.coe_extendTrans]
    exact L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (x := (i : N)))
  · rw [OpenPartialHomeomorph.coe_extendTrans_symm, OpenPartialHomeomorph.extendTrans_target']
    exact (contMDiffOn_extChartAt_symm (i : N)).comp
      L.symm.contDiff.contMDiff.contMDiffOn fun _ hv ↦ hv

end TauCeti.Manifold
