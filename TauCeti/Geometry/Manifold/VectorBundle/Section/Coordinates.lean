/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Reconstructing sections in a vector-bundle frame

A field of model vectors determines a section through the inverse of an atlas trivialization.
The section has the regularity of that field on the frame domain. For Hom bundles, this is
the inverse coordinate conjugation, with no algebraic condition on the field. Conversely, the
coordinates of a section in the preferred trivialization at a point have the regularity of the
section there (`ContMDiffAt.contMDiffAt_continuousLinearMapAt_trivializationAt`), and a section
`C^n` near the point has `C^n` coordinates near it
(`Bundle.eventually_contMDiffAt_trivializationAt`).
-/

public noncomputable section

open Bundle Set Filter Topology
open scoped ContDiff Manifold

namespace Bundle.Trivialization

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [e.IsLinear 𝕜]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle n F V I] [MemTrivializationAtlas e]

/-- A reconstructed section has the regularity of its coordinates on the frame domain. -/
theorem contMDiffOn_sectionFromCoordinates (A : M → F)
    (hA : ContMDiffOn I 𝓘(𝕜, F) n A e.baseSet) :
    ContMDiffOn I (I.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F x (sectionFromCoordinates (𝕜 := 𝕜) e A x)) e.baseSet := by
  intro x hx
  apply ((e.contMDiffAt_section_iff hx).2 ?_).contMDiffWithinAt
  refine (hA.contMDiffAt (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hy,
    continuousLinearMapAt_sectionFromCoordinates (𝕜 := 𝕜) e A hy]

/-- A globally covering frame reconstructs a global section of the same regularity. -/
theorem contMDiff_sectionFromCoordinates (he : e.baseSet = univ) (A : M → F)
    (hA : ContMDiff I 𝓘(𝕜, F) n A) :
    ContMDiff I (I.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F x (sectionFromCoordinates (𝕜 := 𝕜) e A x)) := by
  rw [← contMDiffOn_univ, ← he]
  exact contMDiffOn_sectionFromCoordinates (𝕜 := 𝕜) e A hA.contMDiffOn

end Bundle.Trivialization

/-- **The coordinates of a `C^n` section are `C^n`.** If a section `s` is `C^n` at `x₀`, then its
coordinates `x ↦ tₓ (s x)` in the preferred trivialization `t` at `x₀`, read through the linear
maps of `t` over any field `R`, are `C^n` at `x₀`. -/
theorem ContMDiffAt.contMDiffAt_continuousLinearMapAt_trivializationAt {𝕜 M F : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    {n : ℕ∞ω} {R : Type*} [NontriviallyNormedField R] [NormedSpace R F] [∀ x, Module R (V x)]
    [VectorBundle R F V] {s : ∀ x, V x} {x₀ : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀) :
    ContMDiffAt I 𝓘(𝕜, F) n
      (fun x ↦ (trivializationAt F V x₀).continuousLinearMapAt R x (s x)) x₀ := by
  refine ((contMDiffAt_section_iff x₀).1 hs).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  exact (trivializationAt F V x₀).continuousLinearMapAt_apply_of_mem R hx _

/-- A section `C^n` near `x` has a `C^n` coordinate near `x` in the trivialization at `x`. -/
theorem Bundle.eventually_contMDiffAt_trivializationAt {𝕜 B F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E] {EB HB : Type*}
    [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB] [ChartedSpace HB B]
    {IB : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] {s : ∀ x, E x}
    {x : B}
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F z (s z)) y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt IB 𝓘(𝕜, F) n (fun z ↦ (trivializationAt F E x ⟨z, s z⟩).2) y := by
  filter_upwards [hs, (trivializationAt F E x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E x)] with y hy hyb
  exact ((trivializationAt F E x).contMDiffAt_section_iff hyb).1 hy
