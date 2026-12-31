/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Sections of the hom bundle as maps of total spaces

A section `A` of the hom bundle `Hom(V, W)` over a manifold `M` gives the map `(x, v) ↦ (x, A x v)`
from the total space of `V` to that of `W`. If the section is `C^n`, so is this map
(`TauCeti.contMDiff_totalSpace_of_contMDiff_hom`). The two descriptions of a `C^n` bundle map are
used by different constructions: sections of the hom bundle act on distributional sections, while
maps of total spaces act on smooth sections and on bundle tests.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle G W] [VectorBundle 𝕜 G W] {n : ℕ∞ω}

/-- A `C^n` section `A` of the hom bundle `Hom(V, W)` gives a `C^n` map `(x, v) ↦ (x, A x v)` of
the total spaces. -/
theorem contMDiff_totalSpace_of_contMDiff_hom {A : ∀ x, V x →L[𝕜] W x}
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ V x →L[𝕜] W x) x (A x))) :
    ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, G)) n
      (fun p : TotalSpace F V ↦ (⟨p.proj, (A p.proj).toLinearMap p.snd⟩ : TotalSpace G W)) := by
  -- The fibre component of the total space is a section along the projection.
  have hid : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F (E := V) p.proj p.snd) := contMDiff_id
  exact (hA.comp (contMDiff_proj _)).clm_bundle_apply hid

end TauCeti
