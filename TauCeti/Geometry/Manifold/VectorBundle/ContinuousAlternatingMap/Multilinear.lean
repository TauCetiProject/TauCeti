/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Alternating-map sections as multilinear-map sections

Let `V` and `W` be vector bundles over a manifold `M` and `ι` a finite index type. Every continuous
alternating map `V x [⋀^ι]→L[𝕜] W x` is in particular a continuous multilinear map, so a section
`A` of the bundle of continuous alternating maps is also a section of the bundle of continuous
multilinear maps `(V x)^ι → W x`. This file compares the regularity of the two.

Reading an alternating map in the trivializations commutes with forgetting that it is alternating
(`ContinuousMultilinearMap.inCoordinates_toContinuousMultilinearMap`). Since the inclusion is
continuous linear on the model fibres, a differentiable or `C^n` alternating section is a
differentiable or `C^n` multilinear section (`MDifferentiableAt.toContinuousMultilinearMap_bundle`,
`ContMDiffAt.toContinuousMultilinearMap_bundle`). Conversely, the alternatization of a continuous
multilinear map (`ContinuousMultilinearMap.alternatizationL`) multiplies an alternating map by
`(card ι)!`, so when `(card ι)!` is invertible in `𝕜`, as in characteristic zero, the coordinates of
the alternating section are recovered linearly from those of the multilinear one, and the two are
differentiable and `C^n` at the same points
(`TauCeti.mdifferentiableAt_toContinuousMultilinearMap_bundle_iff`,
`TauCeti.contMDiffAt_toContinuousMultilinearMap_bundle_iff`).

This lets constructions on the bundle of continuous multilinear maps, such as the connection it
inherits from connections on `V` and `W`, be restricted to alternating maps.
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {ι : Type*}

/-- Reading an alternating map in coordinates commutes with forgetting that it is alternating. -/
@[simp] theorem ContinuousMultilinearMap.inCoordinates_toContinuousMultilinearMap (x₀ x y₀ y : M)
    (ϕ : V x [⋀^ι]→L[𝕜] W y) :
    ContinuousMultilinearMap.inCoordinates F G x₀ x y₀ y ϕ.toContinuousMultilinearMap =
      (ContinuousAlternatingMap.inCoordinates F G x₀ x y₀ y ϕ).toContinuousMultilinearMap :=
  (rfl)

variable [Fintype ι] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  {n : WithTop ℕ∞} {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}

/-- A differentiable section of the bundle of continuous alternating maps is differentiable as a
section of the bundle of continuous multilinear maps. -/
theorem MDifferentiableAt.toContinuousMultilinearMap_bundle
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G))
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V z) (W z)) y
        (A y).toContinuousMultilinearMap) x := by
  rw [mdifferentiableAt_continuousAlternatingMap_bundle] at hA
  rw [TauCeti.mdifferentiableAt_continuousMultilinearMap_bundle]
  refine ⟨hA.1, ?_⟩
  simp only [ContinuousMultilinearMap.inCoordinates_toContinuousMultilinearMap]
  exact ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜).contMDiff.mdifferentiable
    one_ne_zero _).comp x hA.2

/-- A `C^n` section of the bundle of continuous alternating maps is `C^n` as a section of the
bundle of continuous multilinear maps. -/
theorem ContMDiffAt.toContinuousMultilinearMap_bundle
    (hA : ContMDiffAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G)) n
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)) n
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V z) (W z)) y
        (A y).toContinuousMultilinearMap) x := by
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hA
  rw [TauCeti.contMDiffAt_continuousMultilinearMap_bundle]
  refine ⟨hA.1, ?_⟩
  simp only [ContinuousMultilinearMap.inCoordinates_toContinuousMultilinearMap]
  exact (ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜).contMDiff.contMDiffAt.comp x
    hA.2

namespace TauCeti

/-- The alternatization of an alternating map, as a multilinear map, is `(card ι)!` times it. -/
private theorem alternatizationL_toContinuousMultilinearMap [DecidableEq ι]
    (ϕ : F [⋀^ι]→L[𝕜] G) :
    ContinuousMultilinearMap.alternatizationL ϕ.toContinuousMultilinearMap =
      (Fintype.card ι).factorial • ϕ := by
  ext v
  rw [ContinuousMultilinearMap.alternatizationL_apply,
    ← ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap]

/-- When `(card ι)!` is invertible in `𝕜`, a section of the bundle of continuous alternating maps
is differentiable at a point exactly when it is differentiable there as a section of the bundle of
continuous multilinear maps. The coordinates of the section are recovered from their multilinear
image by the alternatization, which multiplies alternating maps by `(card ι)!`. -/
theorem mdifferentiableAt_toContinuousMultilinearMap_bundle_iff
    (hι : ((Fintype.card ι).factorial : 𝕜) ≠ 0) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G))
        (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
          (E := fun z ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V z) (W z)) y
          (A y).toContinuousMultilinearMap) x ↔
      MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
        (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x := by
  classical
  refine ⟨fun h ↦ ?_, MDifferentiableAt.toContinuousMultilinearMap_bundle⟩
  rw [TauCeti.mdifferentiableAt_continuousMultilinearMap_bundle] at h
  rw [mdifferentiableAt_continuousAlternatingMap_bundle]
  refine ⟨h.1, ?_⟩
  simp only [ContinuousMultilinearMap.inCoordinates_toContinuousMultilinearMap] at h
  refine ((((Fintype.card ι).factorial : 𝕜)⁻¹ •
    ContinuousMultilinearMap.alternatizationL (𝕜 := 𝕜) (E := F) (F := G) (ι := ι)).contMDiff
      |>.mdifferentiable one_ne_zero _ |>.comp x h.2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [comp_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [alternatizationL_toContinuousMultilinearMap, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hι]

/-- When `(card ι)!` is invertible in `𝕜`, a section of the bundle of continuous alternating maps
is `C^n` at a point exactly when it is `C^n` there as a section of the bundle of continuous
multilinear maps. The coordinates of the section are recovered from their multilinear image by the
alternatization, which multiplies alternating maps by `(card ι)!`. -/
theorem contMDiffAt_toContinuousMultilinearMap_bundle_iff
    (hι : ((Fintype.card ι).factorial : 𝕜) ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)) n
        (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
          (E := fun z ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V z) (W z)) y
          (A y).toContinuousMultilinearMap) x ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G)) n
        (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x := by
  classical
  refine ⟨fun h ↦ ?_, ContMDiffAt.toContinuousMultilinearMap_bundle⟩
  rw [TauCeti.contMDiffAt_continuousMultilinearMap_bundle] at h
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨h.1, ?_⟩
  simp only [ContinuousMultilinearMap.inCoordinates_toContinuousMultilinearMap] at h
  refine ((((Fintype.card ι).factorial : 𝕜)⁻¹ •
    ContinuousMultilinearMap.alternatizationL (𝕜 := 𝕜) (E := F) (F := G) (ι := ι)).contMDiff
      |>.contMDiffAt.comp x h.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [comp_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [alternatizationL_toContinuousMultilinearMap, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hι]

end TauCeti
