/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology

/-!
# `Cⁿ` almost complex structures in the algebra of endomorphism fields

The `Cⁿ` almost complex structures on `M` are the square roots of `-1` in the algebra
`TauCeti.EndomorphismField I n M` of `Cⁿ` tangent endomorphism fields
(`TauCeti.ContMDiffAlmostComplexStructure.mem_range_toEndomorphism`). This file gives them the
`Cⁿ` topology induced from that algebra, and defines the spaces of their variations: the
endomorphism fields `Y` anticommuting with a structure `J`, and those which are moreover
infinitesimally symplectic for a nondegenerate two-form `σ`. These are closed subspaces of the
algebra, and tameness is an open condition on a compact manifold.

The topology is a scoped instance, available after
`open scoped TauCeti.ContMDiffAlmostComplexStructure`.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.topology`: the `Cⁿ` topology on `Cⁿ` almost complex
  structures.
* `TauCeti.ContMDiffAlmostComplexStructure.tangentSpace`: the variations of `J`, the endomorphism
  fields anticommuting with `J`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatibleTangentSpace`: those which are moreover
  skew-adjoint for `σ`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.inChart_toEndomorphism`: the endomorphism field of a
  structure, read in a chart, is the structure read in the chart.
* `TauCeti.ContMDiffAlmostComplexStructure.isEmbedding_toEndomorphism`: the topology is induced
  from the endomorphism fields.
* `TauCeti.ContMDiffAlmostComplexStructure.isClosed_tangentSpace`,
  `TauCeti.ContMDiffAlmostComplexStructure.isClosed_compatibleTangentSpace`: the variations form
  closed subspaces.
* `TauCeti.ContMDiffAlmostComplexStructure.mem_compatibleTangentSpace_iff_apply_add_apply_eq_zero`:
  for a `J` leaving `σ` invariant, the symmetry condition is equivalent to
  `σ(Y v, J w) + σ(J v, Y w) = 0`.
* `TauCeti.ContMDiffAlmostComplexStructure.isOpen_setOf_tames`: tameness is open on a compact
  manifold.
-/

public section

noncomputable section

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.EndomorphismField

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}

namespace ContMDiffAlmostComplexStructure

/-- The endomorphism field of an almost complex structure, read in a chart, is the structure read in
the chart. -/
@[simp]
theorem inChart_toEndomorphism (J : ContMDiffAlmostComplexStructure I n M) (x : M) :
    EndomorphismField.inChart J.toEndomorphism x = J.inChart x :=
  funext fun z ↦ by rw [EndomorphismField.inChart_def, J.inChart_def]

/-- The trivialization of `End(TM)` around `x`. -/
private abbrev frame (x : M) :=
  trivializationAt (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x

/-- The base set of the trivialization of `End(TM)` around `x`. -/
private abbrev frameOpens (x : M) : Opens M :=
  ⟨(frame (I := I) x).baseSet, (frame x).open_baseSet⟩

/-- The `Cⁿ` topology on `Cⁿ` almost complex structures: the topology
`TauCeti.ContMDiffAlmostComplexStructure.frameTopology` in the atlas trivializations of `End(TM)`,
induced from `TauCeti.EndomorphismField.topology`. -/
@[instance_reducible]
def topology : TopologicalSpace (ContMDiffAlmostComplexStructure I n M) :=
  frameTopology (n := n) (frame (I := I)) frameOpens fun _ ↦ subset_rfl

scoped[TauCeti.ContMDiffAlmostComplexStructure] attribute [instance]
  TauCeti.ContMDiffAlmostComplexStructure.topology

/-- The topology of `TauCeti.ContMDiffAlmostComplexStructure.topology` is that of the frame system
of the trivializations of `End(TM)` around the points of `M`. For a locally compact model any
covering frame system can be used
(`TauCeti.ContMDiffAlmostComplexStructure.topology_eq_frameTopology`). -/
theorem topology_eq_frameTopology_trivializationAt :
    topology (I := I) (n := n) (M := M) = frameTopology (n := n)
      (fun x : M ↦ trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x)
      (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).open_baseSet⟩)
      fun _ ↦ subset_rfl :=
  (rfl)

/-- The endomorphism field is an embedding. -/
theorem isEmbedding_toEndomorphism :
    IsEmbedding
      (toEndomorphism : ContMDiffAlmostComplexStructure I n M → EndomorphismField I n M) := by
  have h := isEmbedding_toEndomorphism_frameTopology (n := n) (frame (I := I) (M := M)) frameOpens
    fun _ ↦ subset_rfl
  rwa [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h

/-- The topology of `TauCeti.ContMDiffAlmostComplexStructure.topology` is that of any covering frame
system. -/
theorem topology_eq_frameTopology [LocallyCompactSpace E] {ι : Type*}
    (e : ι → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i) :
    topology (I := I) (n := n) (M := M) =
      ContMDiffAlmostComplexStructure.frameTopology e U hU :=
  frameTopology_eq_of_covers _ _ _ (EndomorphismField.exists_mem_baseSet_trivializationAt I) e U hU
    hcover

/-- `J² = -1` in the ring of endomorphism fields. -/
@[simp]
theorem toEndomorphism_mul_toEndomorphism (J : ContMDiffAlmostComplexStructure I n M) :
    J.toEndomorphism * J.toEndomorphism = -1 :=
  ContMDiffSection.ext fun x ↦ by
    rw [EndomorphismField.mul_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      EndomorphismField.one_apply, J.toEndomorphism_mul_self]

/-- Every square root of `-1` in the ring of endomorphism fields is an almost complex structure. -/
theorem mem_range_toEndomorphism {s : EndomorphismField I n M} :
    s ∈ range (toEndomorphism : ContMDiffAlmostComplexStructure I n M → _) ↔ s * s = -1 := by
  refine ⟨?_, fun h ↦ ⟨⟨s, fun x ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨J, rfl⟩
    exact J.toEndomorphism_mul_toEndomorphism
  · have hx : (s * s) x = (-1 : EndomorphismField I n M) x := by rw [h]
    rwa [EndomorphismField.mul_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      EndomorphismField.one_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] at hx

/-! ### The variations of an almost complex structure -/

/-- **The variations of an almost complex structure `J`**: the `Cⁿ` tangent endomorphism fields `Y`
with `Y J + J Y = 0`. Pointwise they lie in the tangent spaces
`TauCeti.AlmostComplexStructure.tangentSpace` (`mem_tangentSpace_iff_forall`), and they form the
tangent space at `J` of the manifolds of tame structures
(`TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_tames`). -/
def tangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    Submodule ℝ (EndomorphismField I n M) :=
  LinearMap.ker (LinearMap.mulRight ℝ J.toEndomorphism + LinearMap.mulLeft ℝ J.toEndomorphism)

/-- The variations of `J` are the endomorphism fields anticommuting with `J`. -/
@[simp]
theorem mem_tangentSpace {J : ContMDiffAlmostComplexStructure I n M} {Y : EndomorphismField I n M} :
    Y ∈ J.tangentSpace ↔ Y * J.toEndomorphism = -(J.toEndomorphism * Y) := by
  simp [tangentSpace, add_eq_zero_iff_eq_neg]

/-- The variations of `J` are the endomorphism fields whose values are tangent to the complex
structures of the tangent spaces. -/
theorem mem_tangentSpace_iff_forall {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} :
    Y ∈ J.tangentSpace ↔ ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace := by
  simp only [mem_tangentSpace, AlmostComplexStructure.mem_tangentSpace_iff_apply,
    almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe, ContMDiffSection.ext_iff,
    ContinuousLinearMap.ext_iff, EndomorphismField.mul_apply, ContMDiffSection.coe_neg,
    Pi.neg_apply, mul_apply_eq_comp, neg_apply]

/-- The variations of `J` are stable under composition with `J`. -/
theorem mul_mem_tangentSpace {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} (hY : Y ∈ J.tangentSpace) :
    J.toEndomorphism * Y ∈ J.tangentSpace := by
  rw [mem_tangentSpace] at hY ⊢
  rw [mul_assoc, hY, mul_neg]

/-- The variations of `J` form a closed subspace. -/
theorem isClosed_tangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    IsClosed (J.tangentSpace : Set (EndomorphismField I n M)) := by
  have h := isClosed_setOf_forall_mem_tangentSpace_contMDiffSection_frameTopology (m := n)
    _ _ (fun _ ↦ subset_rfl) J (EndomorphismField.exists_mem_baseSet_trivializationAt I)
  rw [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h
  convert h using 1
  exact Set.ext fun _ ↦ mem_tangentSpace_iff_forall

section Form

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- **The variations of `J` among compatible structures**: the `Cⁿ` tangent endomorphism fields
`Y` with `Y J + J Y = 0` and `σ(Y v, w) + σ(v, Y w) = 0`, the field version of
`TauCeti.SymplecticForm.compatibleTangentSpace`. They form the tangent space at `J` of the manifolds
of compatible structures (`TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_compatible`). -/
def compatibleTangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    Submodule ℝ (EndomorphismField I n M) where
  carrier := {Y | ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
    (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)}
  add_mem' hY hZ x := by
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContinuousLinearMap.toLinearMap_add]
    exact Submodule.add_mem _ (hY x) (hZ x)
  zero_mem' x := by
    rw [ContMDiffSection.coe_zero, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero]
    exact Submodule.zero_mem _
  smul_mem' c _ hY x := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul]
    exact Submodule.smul_mem _ c (hY x)

/-- The compatible variations of `J` are the fields whose values lie in the compatible tangent
spaces of the complex structures of the tangent spaces. -/
@[simp]
theorem mem_compatibleTangentSpace {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} :
    Y ∈ compatibleTangentSpace hσ J ↔ ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x) := Iff.rfl

/-- A variation among compatible structures is a variation. -/
theorem compatibleTangentSpace_le_tangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    compatibleTangentSpace hσ J ≤ J.tangentSpace := fun _ hY ↦
  mem_tangentSpace_iff_forall.2 fun x ↦
    SymplecticForm.compatibleTangentSpace_le_tangentSpace (mem_compatibleTangentSpace hσ |>.1 hY x)

/-- **The symmetry condition in terms of `J`.** For a `J` leaving `σ` invariant,
in particular for a compatible `J`, a variation `Y` of `J` is a variation among compatible
structures exactly when `σ(Y v, J w) + σ(J v, Y w) = 0`. -/
theorem mem_compatibleTangentSpace_iff_apply_add_apply_eq_zero
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x))
    {Y : EndomorphismField I n M} (hY : Y ∈ J.tangentSpace) :
    Y ∈ compatibleTangentSpace hσ J ↔ ∀ x (v w : TangentSpace I x),
      hσ.symplecticFormAt x (Y x v) (J x w) + hσ.symplecticFormAt x (J x v) (Y x w) = 0 := by
  rw [mem_compatibleTangentSpace]
  refine forall_congr' fun x ↦ ?_
  rw [SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint
    (mem_tangentSpace_iff_forall.1 hY x)]
  simp only [LinearMap.IsSelfAdjoint, LinearMap.IsAdjointPair,
    SymplecticForm.associatedBilinForm_apply]
  refine forall₂_congr fun v w ↦ ?_
  -- By invariance `σ(J v, Y w) = -σ(v, J Y w)`.
  have h := (hJ x).apply_apply_eq_neg v (Y x w)
  simp only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe] at h ⊢
  rw [h, add_neg_eq_zero]

/-- For a `J` leaving `σ` invariant, the variations among compatible structures are
stable under composition with `J`. -/
theorem mul_mem_compatibleTangentSpace {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x))
    {Y : EndomorphismField I n M} (hY : Y ∈ compatibleTangentSpace hσ J) :
    J.toEndomorphism * Y ∈ compatibleTangentSpace hσ J := by
  rw [mem_compatibleTangentSpace] at hY ⊢
  intro x
  have hmul : ((J.toEndomorphism * Y) x : Module.End ℝ (TangentSpace I x)) =
      (J.almostComplexStructureAt x).toLinearMap * (Y x : Module.End ℝ (TangentSpace I x)) := by
    simp only [almostComplexStructureAt_toLinearMap, EndomorphismField.mul_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_comp, Module.End.mul_eq_comp]
  obtain ⟨hT, hS⟩ := (hJ x).mul_mem_tangentSpace_and_isSelfAdjoint (hY x)
  rw [hmul]
  exact (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hT).2 hS

end Form

/-- The variations of `J` among compatible structures form a closed subspace. -/
theorem isClosed_compatibleTangentSpace {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (J : ContMDiffAlmostComplexStructure I n M) :
    IsClosed (compatibleTangentSpace hσ J : Set (EndomorphismField I n M)) := by
  have h := hσ.isClosed_setOf_forall_mem_compatibleTangentSpace_contMDiffSection_frameTopology
    (frame (I := I)) frameOpens (fun _ ↦ subset_rfl) (m := n) J
    (EndomorphismField.exists_mem_baseSet_trivializationAt I)
  rwa [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- **Tameness is open** in the `Cⁿ` topology on a compact manifold. -/
theorem isOpen_setOf_tames {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    IsOpen {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  have h := hσ.isOpen_setOf_tames_frameTopology (frame (I := I)) frameOpens (fun _ ↦ subset_rfl)
    (n := n) (EndomorphismField.exists_mem_baseSet_trivializationAt I)
  rwa [← topology_eq_frameTopology_trivializationAt] at h

end ContMDiffAlmostComplexStructure

end TauCeti
