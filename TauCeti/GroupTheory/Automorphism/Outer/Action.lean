/-
Copyright (c) 2026 The Tau Ceti contributors, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.Outer.Basic

import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# The outer action on a normal subgroup

For a normal subgroup `N` of `G`, conjugation descends to an outer action `N.outerAction` of
`G ⧸ N` on `N`. Its kernel consists of the cosets represented by elements centralizing `N`.
The preimage of its range in `MulAut N` consists of the automorphisms induced by conjugation by
`G`. If the centralizer of `N` is trivial, this preimage is isomorphic to `G`.

## Main declarations

* `Subgroup.outerAction` sends the coset of `g` to the outer class of conjugation by `g`.
* `Subgroup.ker_outerAction` and `Subgroup.outerAction_injective_iff` describe the kernel and
  characterize faithfulness.
* `Subgroup.comap_range_outerAction` identifies the preimage of the outer action's range.
* `Subgroup.mulEquivComapRangeOuterAction` identifies `G` with this preimage when the centralizer
  is trivial.

## References

The PaperLib contributors' calculation of the outer quotient kernel appears in Shuxue Zhuyi's
[lean-low-dimensional-topology adaptation][source] of [Google DeepMind's PaperLib][paperlib],
distributed under the [Apache License 2.0][license].

[source]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/GroupTheory/Automorphism/Outer.lean#L112-L155
[paperlib]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/GroupTheory/Automorphism/Outer.lean
[license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open TauCeti (OuterAut)

namespace Subgroup

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Conjugation on a normal subgroup `N` induces the outer action of `G ⧸ N` on `N`. -/
def outerAction : G ⧸ N →* OuterAut N :=
  QuotientGroup.map N (MulAut.conj : N →* MulAut N).range MulAut.conjNormal
    (map_le_iff_le_comap.mp (MulAut.map_conjNormal_self_eq_range_conj N).le)

/-- The outer class assigned to the coset of `g` is represented by conjugation by `g`. -/
@[simp]
theorem outerAction_mk (g : G) :
    N.outerAction (g : G ⧸ N) = OuterAut.mk (MulAut.conjNormal g) :=
  QuotientGroup.map_mk ..

/-- The kernel of the outer action is the image of the centralizer of `N` in `G ⧸ N`. -/
theorem ker_outerAction :
    N.outerAction.ker = (centralizer (N : Set G)).map (QuotientGroup.mk' N) := by
  rw [outerAction, QuotientGroup.ker_map, ← MulAut.map_conjNormal_self_eq_range_conj N,
    comap_map_eq, MulAut.ker_conjNormal, map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]

/-- The outer action is faithful exactly when the centralizer of `N` in `G` is contained in `N`. -/
theorem outerAction_injective_iff :
    Function.Injective N.outerAction ↔ centralizer (N : Set G) ≤ N := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_outerAction, map_eq_bot_iff, QuotientGroup.ker_mk']

/-- The preimage of the outer action's range consists of the automorphisms of `N` induced by
conjugation by elements of `G`. -/
theorem comap_range_outerAction :
    N.outerAction.range.comap OuterAut.mk = (MulAut.conjNormal : G →* MulAut N).range := by
  have hcomp : N.outerAction.comp (QuotientGroup.mk' N) = OuterAut.mk.comp MulAut.conjNormal :=
    MonoidHom.ext (N.outerAction_mk)
  rw [← MonoidHom.range_comp_of_surjective _ _ (QuotientGroup.mk'_surjective N), hcomp,
    MonoidHom.range_comp]
  apply comap_map_eq_self
  rw [QuotientGroup.ker_mk' (MulAut.conj : N →* MulAut N).range,
    ← MulAut.map_conjNormal_self_eq_range_conj N]
  exact map_le_range _ _

/-- If `N` has trivial centralizer in `G`, conjugation identifies `G` with the preimage in
`MulAut N` of the outer action's range. -/
noncomputable def mulEquivComapRangeOuterAction (h : centralizer (N : Set G) = ⊥) :
    G ≃* N.outerAction.range.comap OuterAut.mk :=
  (MonoidHom.ofInjective
    ((MonoidHom.ker_eq_bot_iff _).mp ((MulAut.ker_conjNormal N).trans h))).trans
    (MulEquiv.subgroupCongr N.comap_range_outerAction.symm)

/-- The recovery equivalence sends `g` to conjugation by `g` on `N`. -/
@[simp]
theorem coe_mulEquivComapRangeOuterAction_apply (h : centralizer (N : Set G) = ⊥) (g : G) :
    (N.mulEquivComapRangeOuterAction h g : MulAut N) = MulAut.conjNormal g := by
  rw [mulEquivComapRangeOuterAction, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

end Subgroup
