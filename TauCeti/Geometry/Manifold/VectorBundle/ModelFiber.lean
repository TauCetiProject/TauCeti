/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ModelFiber
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Smooth changes of the model fibre of a vector bundle

Changing the model fibre by a fixed continuous linear equivalence preserves the smooth
coordinate changes and the smoothness and differentiability of sections. It also preserves
smoothness of an operator with values in tangent-Hom sections, with the same pointwise values.
-/

public noncomputable section

open Bundle Set Topology Filter
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 B H X F G : Type*}
  [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace H] [ChartedSpace H B]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {I : ModelWithCorners 𝕜 X H}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
  [TopologicalSpace (TotalSpace G V)]
  (L : F ≃L[𝕜] G) (hi : IsInducing fun p : TotalSpace G V ↦ TotalSpace.mk' F p.proj p.snd)

/-- The atlas obtained by a constant model-fibre change retains smooth transitions. -/
theorem _root_.ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv :
    let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    let : VectorBundle 𝕜 G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    ContMDiffVectorBundle n G V I := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let : VectorBundle 𝕜 G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  refine ContMDiffVectorBundle.mk ?_
  intro e e' he he'
  have ha := FiberBundle.trivializationAtlas_ofModelFiberHomeomorph F L.toHomeomorph hi
  obtain ⟨t, ht, rfl⟩ := ha ▸ he.out
  obtain ⟨t', ht', rfl⟩ := ha ▸ he'.out
  have : MemTrivializationAtlas t := ⟨ht⟩
  have : MemTrivializationAtlas t' := ⟨ht'⟩
  have hs := contMDiffOn_coordChangeL (IB := I) (n := n) t t'
  have hc := (L.arrowCongr L).toContinuousLinearMap.contMDiff (n := n)
  simp only [Trivialization.transModelFiber_baseSet]
  refine (hc.comp_contMDiffOn hs).congr ?_
  intro b _
  rw [Trivialization.coordChangeL_transModelFiber]
  ext v
  simp [ContinuousLinearEquiv.arrowCongr_apply]

variable {Y K : Type*} [TopologicalSpace Y] [TopologicalSpace K] [ChartedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {J : ModelWithCorners 𝕜 Z K}

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Differentiability in the transported bundle atlas is equivalent to that in the original. -/
theorem mdifferentiableAt_modelFiber_section_iff {f : Y → B} {s : ∀ y, V (f y)} {y : Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    MDifferentiableAt J (I.prod 𝓘(𝕜, G)) (fun z ↦ TotalSpace.mk' G (f z) (s z)) y ↔
      MDifferentiableAt J (I.prod 𝓘(𝕜, F)) (fun z ↦ TotalSpace.mk' F (f z) (s z)) y := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  change MDifferentiableAt J (I.prod 𝓘(𝕜, G)) (fun z ↦ TotalSpace.mk' G (f z) (s z)) y ↔
      MDifferentiableAt J (I.prod 𝓘(𝕜, F)) (fun z ↦ TotalSpace.mk' F (f z) (s z)) y
  rw [mdifferentiableAt_totalSpace, mdifferentiableAt_totalSpace]
  simp only [FiberBundle.trivializationAt_ofModelFiberHomeomorph,
    Trivialization.transModelFiber_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (L.symm.toContinuousLinearMap.mdifferentiableAt.comp y h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (L.symm_apply_apply _).symm)
  · exact L.toContinuousLinearMap.mdifferentiableAt.comp y h

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Smoothness in the transported bundle atlas is equivalent to that in the original. -/
theorem contMDiff_modelFiber_section_iff {f : Y → B} {s : ∀ y, V (f y)} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    ContMDiff J (I.prod 𝓘(𝕜, G)) n (fun y ↦ TotalSpace.mk' G (f y) (s y)) ↔
      ContMDiff J (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (f y) (s y)) := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  change ContMDiff J (I.prod 𝓘(𝕜, G)) n (fun y ↦ TotalSpace.mk' G (f y) (s y)) ↔
      ContMDiff J (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (f y) (s y))
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨hf, hc⟩ := contMDiffAt_totalSpace_iff.mp (h y)
    simp only [FiberBundle.trivializationAt_ofModelFiberHomeomorph,
      Trivialization.transModelFiber_apply,
      ContinuousLinearEquiv.coe_toHomeomorph] at hc
    refine contMDiffAt_totalSpace_iff.mpr ⟨hf, ?_⟩
    exact (L.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp y hc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (L.symm_apply_apply _).symm)
  · obtain ⟨hf, hc⟩ := contMDiffAt_totalSpace_iff.mp (h y)
    refine contMDiffAt_totalSpace_iff.mpr ⟨hf, ?_⟩
    simp only [FiberBundle.trivializationAt_ofModelFiberHomeomorph,
      Trivialization.transModelFiber_apply,
      ContinuousLinearEquiv.coe_toHomeomorph]
    exact L.toContinuousLinearMap.contMDiff.contMDiffAt.comp y hc

end TauCeti

section TangentHom

variable {𝕜 B H X F G : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace H] [ChartedSpace H B]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {I : ModelWithCorners 𝕜 X H}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [TopologicalSpace (TotalSpace G V)]
  (L : F ≃L[𝕜] G) (hi : IsInducing fun p : TotalSpace G V ↦ TotalSpace.mk' F p.proj p.snd)

open TauCeti in
/-- The same operator remains smooth when the model fibre of its coefficient bundle changes
by a fixed continuous linear equivalence. -/
theorem ContMDiffCovariantDerivativeOn.ofModelFiberContinuousLinearEquiv
    [IsManifold I 1 B] {n : ℕ∞ω}
    (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[𝕜] V x)
    (hD : ContMDiffCovariantDerivativeOn (I := I) F n D univ) :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI : VectorBundle 𝕜 G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    ContMDiffCovariantDerivativeOn (I := I) G n D univ := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let : VectorBundle 𝕜 G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  change ContMDiffCovariantDerivativeOn (I := I) G n D univ
  refine ⟨fun {s} hs ↦ contMDiffOn_univ.mpr ?_⟩
  have hs' := (contMDiff_modelFiber_section_iff (n := n + 1) L hi).mp (contMDiffOn_univ.mp hs)
  have ha := contMDiffOn_univ.mp (hD.contMDiff hs'.contMDiffOn)
  intro x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have hcoord := ((contMDiffAt_hom_bundle _).mp (ha x)).2
  -- In the preferred charts the value changes by postcomposition with the model equivalence.
  apply ((contMDiffAt_const (c := L.toContinuousLinearMap)).clm_comp hcoord).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x)] with y hy
  have hyG : y ∈ (trivializationAt G V x).baseSet := by
    simpa only [FiberBundle.trivializationAt_ofModelFiberHomeomorph,
      Trivialization.transModelFiber_baseSet] using hy
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 (trivializationAt G V x) hyG,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 (trivializationAt F V x) hy]
  simp only [FiberBundle.trivializationAt_ofModelFiberHomeomorph,
    Trivialization.transModelFiber_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  rfl

end TangentHom
