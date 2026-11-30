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
coordinate changes. A section along a map has the same regularity in either model, including
within an arbitrary subset at a point, on a subset, and globally. The same operator with values
in the tangent Hom bundle retains its smoothness on its original set, with the same pointwise
values.
-/

public noncomputable section

open Bundle Set Topology Filter
open scoped Manifold ContDiff

section SectionRegularity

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
theorem ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv :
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
/-- Differentiability within a set agrees in the transported and original bundle atlases. -/
theorem mdifferentiableWithinAt_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} {u : Set Y} {y : Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, G)) (fun z ↦ TotalSpace.mk' G (f z) (s z)) u y ↔
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F)) (fun z ↦ TotalSpace.mk' F (f z) (s z)) u y := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  rw [mdifferentiableWithinAt_totalSpace, mdifferentiableWithinAt_totalSpace]
  simp only [FiberBundle.trivializationAt_ofModelFiberContinuousLinearEquiv_snd L hi]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (L.symm.toContinuousLinearMap.mdifferentiableAt.comp_mdifferentiableWithinAt y h).congr
      (fun z _ ↦ (L.symm_apply_apply _).symm) (L.symm_apply_apply _).symm
  · exact L.toContinuousLinearMap.mdifferentiableAt.comp_mdifferentiableWithinAt y h

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Differentiability at a point agrees in the transported and original bundle atlases. -/
theorem mdifferentiableAt_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} {y : Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    MDifferentiableAt J (I.prod 𝓘(𝕜, G)) (fun z ↦ TotalSpace.mk' G (f z) (s z)) y ↔
      MDifferentiableAt J (I.prod 𝓘(𝕜, F)) (fun z ↦ TotalSpace.mk' F (f z) (s z)) y := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  rw [← mdifferentiableWithinAt_univ, ← mdifferentiableWithinAt_univ]
  exact mdifferentiableWithinAt_modelFiber_section_iff L hi

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Differentiability on a set agrees in the transported and original bundle atlases. -/
theorem mdifferentiableOn_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} {u : Set Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    MDifferentiableOn J (I.prod 𝓘(𝕜, G)) (fun z ↦ TotalSpace.mk' G (f z) (s z)) u ↔
      MDifferentiableOn J (I.prod 𝓘(𝕜, F)) (fun z ↦ TotalSpace.mk' F (f z) (s z)) u := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  exact forall_congr' fun y ↦ forall_congr' fun _ ↦
    mdifferentiableWithinAt_modelFiber_section_iff L hi

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Differentiability globally agrees in the transported and original bundle atlases. -/
theorem mdifferentiable_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    MDifferentiable J (I.prod 𝓘(𝕜, G)) (fun z ↦ TotalSpace.mk' G (f z) (s z)) ↔
      MDifferentiable J (I.prod 𝓘(𝕜, F)) (fun z ↦ TotalSpace.mk' F (f z) (s z)) := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  exact forall_congr' fun y ↦ mdifferentiableAt_modelFiber_section_iff L hi

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Smoothness within a set agrees in the transported and original bundle atlases. -/
theorem contMDiffWithinAt_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} {u : Set Y} {y : Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    ContMDiffWithinAt J (I.prod 𝓘(𝕜, G)) n (fun z ↦ TotalSpace.mk' G (f z) (s z)) u y ↔
      ContMDiffWithinAt J (I.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F (f z) (s z)) u y := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  rw [contMDiffWithinAt_totalSpace_iff, contMDiffWithinAt_totalSpace_iff]
  simp only [FiberBundle.trivializationAt_ofModelFiberContinuousLinearEquiv_snd L hi]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (L.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp_contMDiffWithinAt y h).congr
      (fun z _ ↦ (L.symm_apply_apply _).symm) (L.symm_apply_apply _).symm
  · exact L.toContinuousLinearMap.contMDiff.contMDiffAt.comp_contMDiffWithinAt y h

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Smoothness at a point agrees in the transported and original bundle atlases. -/
theorem contMDiffAt_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} {y : Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    ContMDiffAt J (I.prod 𝓘(𝕜, G)) n (fun z ↦ TotalSpace.mk' G (f z) (s z)) y ↔
      ContMDiffAt J (I.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F (f z) (s z)) y := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  rw [← contMDiffWithinAt_univ, ← contMDiffWithinAt_univ]
  exact contMDiffWithinAt_modelFiber_section_iff L hi

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Smoothness on a set agrees in the transported and original bundle atlases. -/
theorem contMDiffOn_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} {u : Set Y} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    ContMDiffOn J (I.prod 𝓘(𝕜, G)) n (fun z ↦ TotalSpace.mk' G (f z) (s z)) u ↔
      ContMDiffOn J (I.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F (f z) (s z)) u := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  exact forall_congr' fun y ↦ forall_congr' fun _ ↦
    contMDiffWithinAt_modelFiber_section_iff L hi

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I] in
/-- Smoothness globally agrees in the transported and original bundle atlases. -/
theorem contMDiff_modelFiber_section_iff
    {f : Y → B} {s : ∀ y, V (f y)} :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    ContMDiff J (I.prod 𝓘(𝕜, G)) n (fun z ↦ TotalSpace.mk' G (f z) (s z)) ↔
      ContMDiff J (I.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F (f z) (s z)) := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  exact forall_congr' fun y ↦ contMDiffAt_modelFiber_section_iff L hi

end SectionRegularity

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

/-- The same operator remains smooth when the model fibre of its coefficient bundle changes
by a fixed continuous linear equivalence. -/
theorem ContMDiffCovariantDerivativeOn.ofModelFiberContinuousLinearEquiv
    [IsManifold I 1 B] {n : ℕ∞ω} {u : Set B}
    (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[𝕜] V x)
    (hD : ContMDiffCovariantDerivativeOn (I := I) F n D u) :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI : VectorBundle 𝕜 G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    ContMDiffCovariantDerivativeOn (I := I) G n D u := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let : VectorBundle 𝕜 G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  refine ⟨fun {s} hs x hx ↦ ?_⟩
  have hs' := (contMDiffOn_modelFiber_section_iff (n := n + 1) L hi).mp hs
  have hcoord := ((contMDiffWithinAt_hom_bundle _).mp (hD.contMDiff hs' x hx)).2
  refine (contMDiffWithinAt_hom_bundle _).mpr ⟨contMDiffWithinAt_id, ?_⟩
  have hL : ContMDiffWithinAt I 𝓘(𝕜, F →L[𝕜] G) n (fun _ ↦ L.toContinuousLinearMap) u x :=
    contMDiffWithinAt_const
  refine (hL.clm_comp hcoord).congr_of_eventuallyEq_of_mem ?_ hx
  apply Filter.Eventually.of_forall
  intro y
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  -- Rewriting a chart must also transport the proof that it is fibrewise linear.
  have congrChart (t t' : Trivialization G (π G V)) [t.IsLinear 𝕜] [t'.IsLinear 𝕜]
      (h : t = t') : t.continuousLinearMapAt 𝕜 y = t'.continuousLinearMapAt 𝕜 y := by
    subst t'
    rfl
  have h := (congrChart _ _ (FiberBundle.trivializationAt_ofModelFiberHomeomorph
    F L.toHomeomorph hi x)).trans
    ((trivializationAt F V x).continuousLinearMapAt_transModelFiber L hi y)
  exact DFunLike.congr_fun h _

end TangentHom
