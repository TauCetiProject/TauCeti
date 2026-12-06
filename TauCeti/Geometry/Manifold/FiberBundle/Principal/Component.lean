/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# Connected components of the total space of a principal bundle

Let `P → B` be a principal `G`-bundle whose base `B` and structure group `G` are real manifolds,
with charted total space `TauCeti.ManifoldTotalSpace G P` on which `G` acts on the right,
`x ↦ x · g`. Each right translation is a homeomorphism of the total space, so it permutes the
connected components. The **component stabilizer** of a point `x₀`
(`TauCeti.PrincipalBundle.componentStabilizer`) is the subgroup of the `g ∈ G` whose right
translation carries `x₀` into its own connected component, equivalently preserves that component
(`TauCeti.PrincipalBundle.op_smul_mem_connectedComponent_iff`).

It contains the identity component `G⁰`, since the orbit map `g ↦ x₀ · g` is continuous
(`TauCeti.PrincipalBundle.connectedComponent_one_subset_componentStabilizer`), and it is all of
`G` when the total space is preconnected
(`TauCeti.PrincipalBundle.componentStabilizer_eq_top`). For the trivial bundle `B × G` over a
connected base it is `G⁰`; for a connected covering space, viewed as a bundle with discrete
structure group, it is the whole group.

Over a preconnected base, the right translates of the component of `x₀` cover the total space:
every point is carried into that component by the right action of some element of `G`
(`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`). Indeed, the set of points with
this property is a union of connected components, hence open and closed since the total space is
locally connected, and it is invariant under the right action, so it is the preimage of an open
and closed subset of the base. Together with the component stabilizer, this describes the
components of the total space: they are the translates of the component of `x₀`, two translates
`x₀ · g` and `x₀ · h` lying in the same component exactly when `g⁻¹ h` lies in the component
stabilizer. Functions on the total space which are constant on components and equivariant for the
right action are thus determined by their value at `x₀`, which is what the description of the
locally constant gauge functions in `TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge` uses.

## Main definitions

* `TauCeti.PrincipalBundle.componentStabilizer`: the subgroup of the `g ∈ G` with `x₀ · g` in the
  connected component of `x₀`.

## Main results

* `TauCeti.PrincipalBundle.connectedComponent_one_subset_componentStabilizer`: the identity
  component of `G` lies in the component stabilizer.
* `TauCeti.PrincipalBundle.mem_componentStabilizer_of_mem_connectedComponent`: if `w` and `w · g`
  both lie in the component of `x₀`, then `g` lies in the component stabilizer of `x₀`.
* `TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`: over a preconnected base, every
  point of the total space has a right translate in the component of `x₀`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter II, §7 (reduction of a principal bundle over a connected base to a connected
  component of its total space).
-/

public section

noncomputable section

open Bundle Function MulOpposite Set
open scoped Manifold Topology

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TopologicalSpace B] [TopologicalSpace G]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] [ContinuousMul G]

omit [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [PrincipalBundle G P] [ContinuousMul G] in
/-- The right action on the charted total space is the right action on the total space, read
through the identity homeomorphism. -/
private theorem op_smul_eq_homeomorph (g : G) (x : ManifoldTotalSpace G P) :
    op g • x =
      ManifoldTotalSpace.homeomorph G P (op g • (ManifoldTotalSpace.homeomorph G P).symm x) := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [Homeomorph.symm_apply_apply, ManifoldTotalSpace.smul_homeomorph]
  rfl

/-- **The right action on the charted total space is jointly continuous**, since the right action on
the total space is. -/
theorem continuous_op_smul :
    Continuous fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1 :=
  ((ManifoldTotalSpace.homeomorph G P).continuous.comp ((continuous_op.comp continuous_snd).smul
    ((ManifoldTotalSpace.homeomorph G P).symm.continuous.comp continuous_fst))).congr
    fun p ↦ (op_smul_eq_homeomorph p.2 p.1).symm

/-- Right translation carries the connected component of a point into the connected component of
its translate. -/
theorem op_smul_mem_connectedComponent {x y : ManifoldTotalSpace G P}
    (h : y ∈ connectedComponent x) (g : G) : op g • y ∈ connectedComponent (op g • x) :=
  (continuous_op_smul.comp (continuous_id.prodMk continuous_const)).image_connectedComponent_subset
    (f := fun y ↦ op g • y) x (mem_image_of_mem _ h)

/-- **Right translation preserves the component of `x₀` as soon as it carries one of its points
into it.** -/
theorem op_smul_mem_connectedComponent_iff {x₀ y : ManifoldTotalSpace G P}
    (hy : y ∈ connectedComponent x₀) (g : G) :
    op g • y ∈ connectedComponent x₀ ↔ op g • x₀ ∈ connectedComponent x₀ := by
  have hy' := op_smul_mem_connectedComponent hy g
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [connectedComponent_eq h, ← connectedComponent_eq hy']
    exact mem_connectedComponent
  · rwa [connectedComponent_eq h]

variable (G P) in
/-- The **component stabilizer** of a point `x₀` of the total space of a principal bundle: the
subgroup of the `g ∈ G` such that `x₀ · g` lies in the connected component of `x₀`, that is, whose
right translation preserves this component. -/
def componentStabilizer (x₀ : ManifoldTotalSpace G P) : Subgroup G where
  carrier := {g | op g • x₀ ∈ connectedComponent x₀}
  one_mem' := by simpa using mem_connectedComponent
  mul_mem' {g h} hg hh := by
    rw [mem_ofPred_eq, op_mul, mul_smul]
    exact (op_smul_mem_connectedComponent_iff hg h).2 hh
  inv_mem' {g} hg := by
    have h := op_smul_mem_connectedComponent
      (connectedComponent_eq_iff_mem.1 (connectedComponent_eq hg)) (g⁻¹)
    rwa [← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul] at h

/-- Membership in the component stabilizer: `x₀ · g` lies in the connected component of `x₀`. -/
@[simp]
theorem mem_componentStabilizer_iff {x₀ : ManifoldTotalSpace G P} {g : G} :
    g ∈ componentStabilizer G P x₀ ↔ op g • x₀ ∈ connectedComponent x₀ :=
  Iff.rfl

/-- **The component stabilizer is detected at any point of the component**: if `w` and `w · g`
both lie in the connected component of `x₀`, then `g` lies in the component stabilizer of `x₀`. -/
theorem mem_componentStabilizer_of_mem_connectedComponent {x₀ w : ManifoldTotalSpace G P}
    (hw : w ∈ connectedComponent x₀) {g : G} (hg : op g • w ∈ connectedComponent x₀) :
    g ∈ componentStabilizer G P x₀ :=
  (op_smul_mem_connectedComponent_iff hw g).1 hg

/-- **The identity component of `G` stabilizes every component of the total space**: the orbit
map `g ↦ x₀ · g` is continuous, so it carries the connected set `G⁰` into the component of
`x₀ · 1 = x₀`. -/
theorem connectedComponent_one_subset_componentStabilizer (x₀ : ManifoldTotalSpace G P) :
    connectedComponent (1 : G) ⊆ componentStabilizer G P x₀ := by
  intro g hg
  have hcont : Continuous fun g : G ↦ op g • x₀ :=
    continuous_op_smul.comp (continuous_const.prodMk continuous_id)
  simpa using hcont.image_connectedComponent_subset 1 (mem_image_of_mem _ hg)

/-- **Over a preconnected total space the component stabilizer is the whole group.** -/
@[simp]
theorem componentStabilizer_eq_top [PreconnectedSpace (ManifoldTotalSpace G P)]
    (x₀ : ManifoldTotalSpace G P) : componentStabilizer G P x₀ = ⊤ :=
  eq_top_iff.2 fun g _ ↦ by
    simp [PreconnectedSpace.connectedComponent_eq_univ]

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
  -- `f` is constant on components: a translate of a point of the component of `y` lies in the
  -- component of the same translate of `y`.
  have hcomp {y z : ManifoldTotalSpace G P} (hz : z ∈ connectedComponent y) : f z → f y :=
    fun ⟨g, hg⟩ ↦ ⟨g, by
      rw [connectedComponent_eq hg]
      exact op_smul_mem_connectedComponent
        (connectedComponent_eq_iff_mem.1 (connectedComponent_eq hz)) g⟩
  have hlc : IsLocallyConstant f := IsLocallyConstant.of_constant_on_connected_components
    fun _ _ hz ↦ propext
      ⟨hcomp hz, hcomp (connectedComponent_eq_iff_mem.1 (connectedComponent_eq hz))⟩
  -- `f` is invariant under the right action, so constant along the fibres.
  have hfib (y z : ManifoldTotalSpace G P)
      (h : ManifoldTotalSpace.proj G P y = ManifoldTotalSpace.proj G P z) : f y = f z := by
    obtain ⟨k, rfl⟩ := exists_op_smul_eq_of_proj_eq h
    refine propext ⟨fun ⟨g, hg⟩ ↦ ⟨k⁻¹ * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨k * g, ?_⟩⟩
    · rwa [← mul_smul, ← op_mul, mul_inv_cancel_left]
    · rwa [op_mul, mul_smul]
  have hx₀ : f x₀ := ⟨1, by simpa using mem_connectedComponent⟩
  exact (ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq hlc hfib y x₀).mpr hx₀

end TauCeti.PrincipalBundle
