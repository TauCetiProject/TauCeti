/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Coordinates of a section near a point

A section of a `C^n` vector bundle which is `C^n` near a point `x` has a `C^n` coordinate near `x`
in the trivialization at `x` (`Bundle.eventually_contMDiffAt_trivializationAt`): at every point
of the base set, Mathlib's `Bundle.Trivialization.contMDiffAt_section_iff` reads the smoothness of
a section off its coordinate in any atlas trivialization.
-/

public section

open Bundle Filter
open scoped Manifold Topology

namespace Bundle

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {n : WithTop ℕ∞} [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]

/-- A section `C^n` near `x` has a `C^n` coordinate near `x` in the trivialization at `x`. -/
theorem eventually_contMDiffAt_trivializationAt {s : ∀ x, E x} {x : B}
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F z (s z)) y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt IB 𝓘(𝕜, F) n (fun z ↦ (trivializationAt F E x ⟨z, s z⟩).2) y := by
  filter_upwards [hs, (trivializationAt F E x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E x)] with y hy hyb
  exact ((trivializationAt F E x).contMDiffAt_section_iff hyb).1 hy

end Bundle
