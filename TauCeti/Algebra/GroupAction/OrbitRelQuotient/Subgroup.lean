/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Orbit spaces of subgroups

For a subgroup `K` of a group `G` acting on `X`, every `K`-orbit lies in a `G`-orbit, so the
inequality of orbit relations `MulAction.orbitRel_subgroup_le` gives a projection
`Setoid.map_of_le : X ⧸ K → X ⧸ G`. This file identifies it with the map of orbit spaces
`MulActionHom.orbitRelQuotientMap` induced by the identity of `X`, which is equivariant along the
inclusion `K → G`, so that general results about induced maps of orbit spaces apply to it.

For subgroups `H ≤ K` of `G`, the orbits of `H` are those of `H.subgroupOf K`, the group `H` seen as
a subgroup of `K`. The resulting identification of orbit spaces carries statements about a group and
a subgroup over to two subgroups `H ≤ K` of `G`. In particular `K ⧸ H` acts on `X ⧸ H` when `H` is
normal in `K`. For a normal subgroup `N` of `G` with `N ≤ H`, the orbits of `H` can also be read off
on `X ⧸ N`, as the orbits of the image of `H` in `G ⧸ N`.

## Main declarations

* `Setoid.map_of_le_orbitRel_subgroup_le`: the projection `X ⧸ K → X ⧸ G` is the map of orbit
  spaces induced by the identity of `X`.
* `TauCeti.MulAction.orbitRelQuotientSubgroupOfEquiv`: for `H ≤ K`, the orbit space of
  `H.subgroupOf K` is that of `H`, compatibly with the projections to the orbit space of `K`
  (`TauCeti.MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm`).
* `TauCeti.MulAction.orbitRelQuotientSubgroupOfMulAction`: for `H ≤ K` with `H` normal in `K`, the
  action of `K ⧸ H` on the space of `H`-orbits by translating representatives
  (`TauCeti.MulAction.orbitRelQuotientSubgroupOf_smul_mk`). The identification with the orbit space
  of `H.subgroupOf K` is equivariant (`TauCeti.MulAction.orbitRelQuotientSubgroupOfEquiv_smul`).
* `TauCeti.MulAction.map_of_le_eq_map_of_le_iff_mem_orbit`,
  `TauCeti.MulAction.isCancelSMul_orbitRelQuotientSubgroupOf`: for `H ≤ K` with `H` normal in `K`,
  the orbits of `K ⧸ H` on `X ⧸ H` are the fibres of `X ⧸ H → X ⧸ K`, and the action is free if
  `H` contains the stabilizers in `K` of all points of `X`. So each fibre is then a torsor under
  `K ⧸ H`.
* `Subgroup.mk_mem_orbit_map_mk'_iff`: two `N`-orbits lie in one orbit of the image of `H` in
  `G ⧸ N` exactly when their representatives lie in one `H`-orbit.
-/

public section

namespace Setoid

/-- For a subgroup `K` of `G`, the projection `X ⧸ K → X ⧸ G` given by the inequality of orbit
relations is the map of orbit spaces induced by the identity of `X`, equivariant along the
inclusion `K → G`. -/
@[to_additive /-- For an additive subgroup `K` of `G`, the projection `X ⧸ K → X ⧸ G` given by
the inequality of orbit relations is the map of orbit spaces induced by the identity of `X`,
equivariant along the inclusion `K → G`. -/]
theorem map_of_le_orbitRel_subgroup_le {G X : Type*} [Group G] [MulAction G X]
    (K : Subgroup G) :
    map_of_le (MulAction.orbitRel_subgroup_le (α := X) K) =
      MulActionHom.orbitRelQuotientMap
        (⟨id, fun _ _ ↦ rfl⟩ : X →ₑ[(Subtype.val : K → G)] X) := by
  refine Quotient.mk_surjective.injective_comp_right ?_
  dsimp only
  rw [map_of_le_comp_mk, MulActionHom.orbitRelQuotientMap_comp_mk]
  -- The coercion of the structure literal `⟨id, _⟩` to a function is `id` by definition.
  change _ = _ ∘ id
  exact (Function.comp_id _).symm

end Setoid

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {H K : Subgroup G}

/-- **The orbit space of a subgroup does not depend on the ambient group.** For subgroups `H ≤ K` of
`G`, the orbits of `H.subgroupOf K`, a subgroup of `K`, are the orbits of `H`. -/
def MulAction.orbitRelQuotientSubgroupOfEquiv (hHK : H ≤ K) :
    MulAction.orbitRel.Quotient (H.subgroupOf K) X ≃ MulAction.orbitRel.Quotient H X :=
  MulAction.orbitRelQuotientCongr (Subgroup.subgroupOfEquivOfLe hHK) (Equiv.refl X) fun _ _ ↦ rfl

/-- `orbitRelQuotientSubgroupOfEquiv` preserves orbit representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientSubgroupOfEquiv_mk (hHK : H ≤ K) (x : X) :
    MulAction.orbitRelQuotientSubgroupOfEquiv hHK
        (Quotient.mk'' x : MulAction.orbitRel.Quotient (H.subgroupOf K) X) =
      Quotient.mk'' x :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ x

/-- The inverse of `orbitRelQuotientSubgroupOfEquiv` preserves orbit representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientSubgroupOfEquiv_symm_mk (hHK : H ≤ K) (x : X) :
    (MulAction.orbitRelQuotientSubgroupOfEquiv hHK).symm
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' x :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ x

/-- For `H ≤ K`, the projection `X ⧸ H → X ⧸ K` is the projection from the orbit space of
`H.subgroupOf K`, a subgroup of `K`, after the identification of the two orbit spaces. -/
theorem MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm (hHK : H ≤ K) :
    Setoid.map_of_le (MulAction.orbitRel_subgroup_le (α := X) (H.subgroupOf K)) ∘
        (MulAction.orbitRelQuotientSubgroupOfEquiv hHK).symm =
      Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le hHK) := by
  ext q
  induction q using Quotient.inductionOn with
  | h x => simp only [Function.comp_apply, MulAction.orbitRelQuotientSubgroupOfEquiv_symm_mk,
      TauCeti.Setoid.map_of_le_mk]

/-- **The quotient group `K ⧸ H` acts on the space of `H`-orbits**, for subgroups `H ≤ K` of `G`
with `H` normal in `K`. It acts by translating representatives. This is the action of `N(H) / H`,
where `N(H)` is the normalizer of `H`, restricted along `K ⧸ H → N(H) / H`. It is not an instance
because it depends on the inclusion `H ≤ K`. -/
@[implicit_reducible]
def MulAction.orbitRelQuotientSubgroupOfMulAction (hHK : H ≤ K) [(H.subgroupOf K).Normal] :
    MulAction (K ⧸ H.subgroupOf K) (MulAction.orbitRel.Quotient H X) :=
  letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  MulAction.compHom _ (QuotientGroup.map (H.subgroupOf K) (H.subgroupOf _)
    (Subgroup.inclusion (Subgroup.le_normalizer_of_normal_subgroupOf hHK)) fun _ hk ↦ hk)

/-- The action of `K ⧸ H` on the space of `H`-orbits translates representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientSubgroupOf_smul_mk (hHK : H ≤ K) [(H.subgroupOf K).Normal]
    (k : K) (x : X) :
    letI := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
    (k : K ⧸ H.subgroupOf K) • (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' (k • x) :=
  -- By definition of `MulAction.compHom`, the class of `k` acts as its image in `N(H) / H`.
  MulAction.normalizerQuotientOrbitRelQuotient_smul_mk H
    (Subgroup.inclusion (Subgroup.le_normalizer_of_normal_subgroupOf hHK) k) x

/-- The identification of the orbit space of `H.subgroupOf K` with that of `H` is equivariant for
the actions of `K ⧸ H`. -/
theorem MulAction.orbitRelQuotientSubgroupOfEquiv_smul (hHK : H ≤ K) [(H.subgroupOf K).Normal]
    (γ : K ⧸ H.subgroupOf K) (q : MulAction.orbitRel.Quotient (H.subgroupOf K) X) :
    letI := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
    MulAction.orbitRelQuotientSubgroupOfEquiv hHK (γ • q) =
      γ • MulAction.orbitRelQuotientSubgroupOfEquiv hHK q := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective γ
  induction q using Quotient.inductionOn with | h x => ?_
  rw [MulAction.orbitRel.Quotient.mk_smul_mk, MulAction.orbitRelQuotientSubgroupOfEquiv_mk,
    MulAction.orbitRelQuotientSubgroupOfEquiv_mk, MulAction.orbitRelQuotientSubgroupOf_smul_mk]

/-- The fibres of the orbit projection for a normal subgroup are the orbits of the quotient
group acting on the space of subgroup orbits. -/
theorem MulAction.map_of_le_eq_map_of_le_iff_mem_orbit_normal (N : Subgroup G) [N.Normal]
    {p q : MulAction.orbitRel.Quotient N X} :
    Setoid.map_of_le (MulAction.orbitRel_subgroup_le N) p =
        Setoid.map_of_le (MulAction.orbitRel_subgroup_le N) q ↔
      p ∈ MulAction.orbit (G ⧸ N) q := by
  have key (p : MulAction.orbitRel.Quotient N X) :
      Setoid.map_of_le (MulAction.orbitRel_subgroup_le N) p =
        N.orbitRelQuotientEquiv (Quotient.mk'' p) := by
    induction p using Quotient.inductionOn with
    | h x => exact (Setoid.map_of_le_mk _ x).trans (N.orbitRelQuotientEquiv_mk x).symm
  rw [key, key, EmbeddingLike.apply_eq_iff_eq, Quotient.eq'', MulAction.orbitRel_apply]

/-- **The fibres of `X ⧸ H → X ⧸ K` are the orbits of `K ⧸ H`**, for subgroups `H ≤ K` of `G` with
`H` normal in `K`. -/
theorem MulAction.map_of_le_eq_map_of_le_iff_mem_orbit (hHK : H ≤ K) [(H.subgroupOf K).Normal]
    {q q' : MulAction.orbitRel.Quotient H X} :
    letI := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
    Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le hHK) q =
        Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le hHK) q' ↔
      q ∈ MulAction.orbit (K ⧸ H.subgroupOf K) q' := by
  let := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
  let e := MulAction.orbitRelQuotientSubgroupOfEquiv (X := X) hHK
  rw [← MulAction.map_of_le_comp_orbitRelQuotientSubgroupOfEquiv_symm hHK,
    Function.comp_apply, Function.comp_apply,
    MulAction.map_of_le_eq_map_of_le_iff_mem_orbit_normal]
  let f : MulAction.orbitRel.Quotient (H.subgroupOf K) X →[K ⧸ H.subgroupOf K]
      MulAction.orbitRel.Quotient H X :=
    ⟨e, fun γ q ↦ MulAction.orbitRelQuotientSubgroupOfEquiv_smul hHK γ q⟩
  -- The inverse action hom has toFun e.symm, and orbitRel is defined by orbit membership.
  exact MulAction.orbitRel_apply_iff_of_injective
    (f := f.inverse e.symm e.left_inv e.right_inv) e.symm.injective

/-- **The action of `K ⧸ H` on the space of `H`-orbits is free if `H` contains the stabilizers in
`K` of all points of `X`**, for subgroups `H ≤ K` of `G` with `H` normal in `K`. If `K` acts freely
on `X`, the condition holds for every `H` (`IsCancelSMul.stabilizer_eq_bot`). -/
theorem MulAction.isCancelSMul_orbitRelQuotientSubgroupOf (hHK : H ≤ K) [(H.subgroupOf K).Normal]
    (hstab : ∀ x : X, MulAction.stabilizer K x ≤ H.subgroupOf K) :
    letI := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
    IsCancelSMul (K ⧸ H.subgroupOf K) (MulAction.orbitRel.Quotient H X) := by
  let := MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) hHK
  refine isCancelSMul_iff_stabilizer_eq_bot.mpr fun q ↦ ?_
  let e := MulAction.orbitRelQuotientSubgroupOfEquiv (X := X) hHK
  obtain ⟨r, rfl⟩ := e.surjective q
  induction r using Quotient.inductionOn with | h x => ?_
  rw [TauCeti.MulAction.stabilizer_eq_of_injective e e.injective
      fun γ ↦ MulAction.orbitRelQuotientSubgroupOfEquiv_smul hHK γ _,
    Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact hstab x

end TauCeti

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Orbits of a subgroup of the quotient group on normal-subgroup orbits.** For a normal subgroup
`N` of `G` and a subgroup `H` containing it, the `N`-orbits of `x` and `y` lie in one orbit of the
image of `H` in `G ⧸ N` exactly when `x` and `y` lie in one `H`-orbit. -/
@[to_additive
  /-- **Orbits of a subgroup of the quotient group on normal-subgroup orbits.** For a normal
  additive subgroup `N` of `G` and an additive subgroup `H` containing it, the `N`-orbits of `x` and
  `y` lie in one orbit of the image of `H` in `G ⧸ N` exactly when `x` and `y` lie in one
  `H`-orbit. -/]
theorem mk_mem_orbit_map_mk'_iff {N H : Subgroup G} [N.Normal] (hNH : N ≤ H) {x y : X} :
    (Quotient.mk'' x : MulAction.orbitRel.Quotient N X) ∈
        MulAction.orbit (H.map (QuotientGroup.mk' N)) (Quotient.mk'' y) ↔
      x ∈ MulAction.orbit H y := by
  simp only [MulAction.orbit_subgroup_map, Set.mem_range, QuotientGroup.mk'_apply,
    MulAction.orbitRel.Quotient.mk_smul_mk, Quotient.eq'', MulAction.orbitRel_apply]
  refine ⟨fun ⟨h, n, hn⟩ ↦ ⟨⟨n, hNH n.property⟩⁻¹ * h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨h, 1, ?_⟩⟩
  · simpa [mul_smul, inv_smul_eq_iff, Subgroup.smul_def] using hn.symm
  · simpa [Subgroup.smul_def] using hh.symm

end Subgroup
