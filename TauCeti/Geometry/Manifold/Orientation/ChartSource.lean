/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Orientations of chart sources

Every manifold without boundary is covered by orientable open sets: the source of a preferred chart,
as an open subset, carries the orientation pulled back from the model space along the chart. So
notions that are defined on oriented manifolds can be tested locally on any manifold.
-/

public section

open TopologicalSpace
open scoped Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [I.Boundaryless]

/-- The source of a preferred chart, as an open subset, is orientable: it carries the orientation
pulled back from the model space along the chart. -/
theorem nonempty_orientation_chartAt_source {n : ℕ} (hn : Module.finrank ℝ E = n) (c : M) :
    Nonempty (Orientation I (⟨(chartAt H c).source, (chartAt H c).open_source⟩ : Opens M)
      (Fin n)) := by
  let U : Opens M := ⟨(chartAt H c).source, (chartAt H c).open_source⟩
  have hf (x : U) :
      IsLocalDiffeomorphAt I 𝓘(ℝ, E) 1 (extChartAt I c ∘ (Subtype.val : U → M)) x := by
    have hx : (x : M) ∈ (extChartPartialDiffeomorph I 1 c).source := by
      rw [extChartPartialDiffeomorph_source_of_boundaryless, extChartAt_source]
      exact x.property
    have h := (extChartPartialDiffeomorph I 1 c).isLocalDiffeomorphAt I 𝓘(ℝ, E) 1 hx
    rw [coe_extChartPartialDiffeomorph] at h
    exact IsLocalDiffeomorphAt.comp (hg := h) (hf := isLocalDiffeomorph_subtype_val (n := 1) x)
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ E := by simp [hn]
  exact ⟨(Orientation.model (I := 𝓘(ℝ, E))
    (Module.finBasisOfFinrankEq ℝ E hn).orientation hcard).pullback
      (fun x ↦ (hf x).contMDiffAt) (fun x ↦ (hf x).isInvertible_mfderiv one_ne_zero) hcard⟩

end TauCeti.Manifold
