/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.Algebra.ConstMulAction.ComponentStabilizer

/-!
# Connected components of the total space of a principal bundle

Let `P → B` be a principal `G`-bundle whose base `B` and structure group `G` are real manifolds,
with charted total space `TauCeti.ManifoldTotalSpace G P` on which `G` acts on the right,
`x ↦ x · g`, continuously when multiplication of `G` is
(`TauCeti.PrincipalBundle.instContinuousSMul`). Each right translation permutes the connected
components, and the **component stabilizer** of a point `x₀` (`TauCeti.componentStabilizer`) is
the subgroup of the `g ∈ G` whose right translation preserves the component of `x₀`. It contains
the identity component `G⁰` (`TauCeti.connectedComponent_one_subset_componentStabilizer`). For the
trivial bundle `B × G` over a connected base it is `G⁰`; for a connected covering space, viewed as
a bundle with discrete structure group, it is the whole group.

Over a preconnected base, the right translates of the component of `x₀` cover the total space:
every point is carried into that component by the right action of some element of `G`
(`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`). Indeed, the set of points with
this property is a union of connected components, hence open and closed since the total space is
locally connected, and it is invariant under the right action, so it is the preimage of an open
and closed subset of the base. Together with the component stabilizer, this describes the
components of the total space: they are the translates of the component of `x₀`, two translates
`x₀ · g` and `x₀ · h` lying in the same component exactly when `h g⁻¹` lies in the component
stabilizer. Functions on the total space which are constant on components and equivariant for the
right action are thus determined by their value at `x₀`, which is what the description of the
ineffective kernel of the gauge action in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel` uses. Conversely, a
function `F` on `G` which is invariant under right multiplication by the component stabilizer
defines a locally constant function `y ↦ F(b)` on the total space, for any `b` carrying `y` into
the component of `x₀`
(`TauCeti.PrincipalBundle.exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent`).
The charted total space of a fibre bundle of manifolds is locally connected
(`TauCeti.ManifoldTotalSpace.locallyConnectedSpace` in
`TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected`), so these results apply to it.

## Main results

* `TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`: over a preconnected base, every
  point of the total space has a right translate in the component of `x₀`.
* `TauCeti.PrincipalBundle.componentStabilizer_eq_top_iff`: over a preconnected base, the component
  stabilizer is the whole group exactly when the total space is connected.
* `TauCeti.PrincipalBundle.exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent`:
  a function on `G` invariant under the component stabilizer of `x₀` defines a locally constant
  function on the total space.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter II, §7 (reduction of a principal bundle over a connected base to a connected
  component of its total space).
-/

public section

open Bundle MulOpposite
open scoped Manifold Topology

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TopologicalSpace B] [TopologicalSpace G]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] [ContinuousMul G]

/-- **The right translates of one component cover the total space**, over a preconnected base
and for a locally connected total space, such as the total space of a principal bundle of
manifolds (`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`): every point `y` has a
right translate `y · g` in the connected component of `x₀`. The set of such points is a union of
components, hence open and closed, and it is invariant under the right action; so it is the
preimage of an open and closed subset of the base, which contains the base point of `x₀` and is
therefore everything. -/
theorem exists_op_smul_mem_connectedComponent [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] (x₀ y : ManifoldTotalSpace G P) :
    ∃ g : G, op g • y ∈ connectedComponent x₀ := by
  let f : ManifoldTotalSpace G P → Prop := fun y ↦ ∃ g : G, op g • y ∈ connectedComponent x₀
  -- `f` is constant on components: a translate of a point of the component of `z` lies in the
  -- component of the same translate of `z`.
  have hcomp {y z : ManifoldTotalSpace G P} (hy : y ∈ connectedComponent z) : f z → f y :=
    fun ⟨g, hg⟩ ↦ ⟨g, connectedComponent_eq hg ▸ smul_mem_connectedComponent hy (op g)⟩
  have hlc : IsLocallyConstant f := IsLocallyConstant.of_constant_on_connected_components
    fun _ _ hz ↦ propext ⟨hcomp (connectedComponent_eq_iff_mem.1 (connectedComponent_eq hz)),
      hcomp hz⟩
  -- `f` is invariant under the right action, so constant along the fibres.
  have hfib (y z : ManifoldTotalSpace G P)
      (h : ManifoldTotalSpace.proj G P y = ManifoldTotalSpace.proj G P z) : f y = f z := by
    obtain ⟨k, rfl⟩ := exists_op_smul_eq_of_proj_eq h
    refine propext ⟨fun ⟨g, hg⟩ ↦ ⟨k⁻¹ * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨k * g, ?_⟩⟩
    · simpa [smul_smul, ← op_mul] using hg
    · simpa [smul_smul, ← op_mul] using hg
  have hx₀ : f x₀ := ⟨1, by simpa using mem_connectedComponent⟩
  exact (ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq hlc hfib y x₀).mpr hx₀

/-- **The component stabilizer is the whole group exactly when the total space is connected**,
over a preconnected base and for a locally connected total space. If every `g` preserves the
component of `x₀`, then a point `y` with a translate `y · g` in that component lies in it itself,
since `y = (y · g) · g⁻¹`; and every point has such a translate
(`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`). -/
theorem componentStabilizer_eq_top_iff [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] (x₀ : ManifoldTotalSpace G P) :
    componentStabilizer G x₀ = ⊤ ↔ PreconnectedSpace (ManifoldTotalSpace G P) := by
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ componentStabilizer_eq_top x₀⟩
  have hall : connectedComponent x₀ = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨g, hg⟩ := exists_op_smul_mem_connectedComponent x₀ y
    have hinv := mem_componentStabilizer_iff.1 (h ▸ Subgroup.mem_top g⁻¹ :
      g⁻¹ ∈ componentStabilizer G x₀)
    simpa [smul_smul, ← op_mul] using (smul_mem_connectedComponent_iff hg (op g⁻¹)).2 hinv
  rw [← hall]
  exact isPreconnected_connectedComponent

/-- **A function on `G` invariant under the component stabilizer of `x₀` defines a locally constant
function on the total space**, over a preconnected base and for a locally connected total space.
If `F(b) = F(b')` whenever `b⁻¹ b'` lies in the component stabilizer of `x₀`, there is a locally
constant `f` with `f(y) = F(b)` whenever `y · b` lies in the component of `x₀`. Every point `y` has
such a right translate (`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`), two
choices of `b` differ by an element of the component stabilizer, and `f` is constant on the open
set of points carried into the component of `x₀` by the same `b`. -/
theorem exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] {α : Type*} {x₀ : ManifoldTotalSpace G P}
    {F : G → α} (hF : ∀ b b', b⁻¹ * b' ∈ componentStabilizer G x₀ → F b = F b') :
    ∃ f : ManifoldTotalSpace G P → α, IsLocallyConstant f ∧
      ∀ y b, op b • y ∈ connectedComponent x₀ → f y = F b := by
  choose a ha using fun y ↦ exists_op_smul_mem_connectedComponent x₀ y
  -- The value `F(b)` does not depend on the element `b` carrying `y` into the component of `x₀`.
  have key {y : ManifoldTotalSpace G P} {b : G} (hb : op b • y ∈ connectedComponent x₀) :
      F (a y) = F b :=
    hF _ _ (mem_componentStabilizer_of_mem_connectedComponent (ha y)
      (by simpa [smul_smul, ← op_mul] using hb))
  refine ⟨fun y ↦ F (a y), (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ ?_, fun _ _ ↦ key⟩
  exact Filter.eventually_of_mem ((isOpen_connectedComponent.preimage
    (continuous_const_smul (op (a y)))).mem_nhds (ha y)) fun _ hz ↦ key hz

end PrincipalBundle

end TauCeti
