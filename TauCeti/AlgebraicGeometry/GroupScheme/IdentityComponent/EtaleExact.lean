/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Pushforward
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent.ComponentGroup
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent.Fiber

/-!
# The component group of a closed fibre as an étale sheaf

Let `G` be a group scheme over a scheme `S`, let `s` be a closed point of `S`, and suppose that the
fibre `G_s` is affine. Write `i : Spec κ(s) ⟶ S` for the inclusion of `s` and `π₀(G_s)` for the
finite étale component group of the fibre. Removing from `G` the components of `G_s` other than the
identity component leaves the open subgroup scheme `G° = G.identityComponentAt hs`. If `G` is smooth
over `S`, then

`1 ⟶ G° ⟶ G ⟶ i_* π₀(G_s) ⟶ 1`

is an exact sequence of sheaves of groups on the big étale site of `S`. The second map sends a point
`T ⟶ G` to the component of its restriction to the fibre over `s`.

For the spectrum `S` of a discrete valuation ring with closed point `s`, the group scheme `G°` is
the identity component of `G` when the generic fibre is connected. This is the case of the
stabilizer group schemes of Bruhat–Tits theory, whose identity components are the parahoric group
schemes: the sequence measures the difference between the two.

## Main declarations

* `CategoryTheory.Grp.componentGroupAt` and `CategoryTheory.Grp.toComponentGroupAt`: the component
  group of the fibre over `s` and the projection to it.
* `CategoryTheory.Grp.pullback_map_comp_toComponentGroupAt_eq_one_iff`: the points of `G` whose
  restriction to the fibre has trivial image in the component group are those with image in
  `G.identityComponentAtOpens hs`.
* `CategoryTheory.Grp.isGroupExtension_identityComponentAt`: the exact sequence
  `1 ⟶ G° ⟶ G ⟶ i_* π₀(G_s) ⟶ 1`.

## References

* G. Pappas, M. Rapoport, *On integral local Shimura varieties*, proof of Proposition 3.2.1, for the
  sequence over the `p`-adic integers.
* P. Daniels, P. van Hoften, D. Kim, M. Zhang, *On a conjecture of Pappas and Rapoport*,
  Lemma 4.3.4.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj MonObj

universe w u

namespace CategoryTheory.Grp

noncomputable section

variable {S : Scheme.{u}} (G : Grp (Over S)) {s : S}

/-- The fibre of `G` over `s` is by definition the underlying scheme of the base change of `G` to
the residue field of `s`. This restates its affineness for the base change. -/
instance isAffine_pullback_fromSpecResidueField [IsAffine (G.X.hom.fiber s)] :
    IsAffine ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X.left :=
  ‹IsAffine (G.X.hom.fiber s)›

section LocallyOfFiniteType

variable [LocallyOfFiniteType G.X.hom] [IsAffine (G.X.hom.fiber s)]

variable (s) in
/-- The component group of the fibre of `G` over `s`, a finite étale group scheme over the residue
field of `s`. -/
abbrev componentGroupAt : Grp (Over (Spec (S.residueField s))) :=
  componentGroup (k := S.residueField s) ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G)

variable (s) in
/-- The projection from the fibre of `G` over `s` to its component group. -/
abbrev toComponentGroupAt :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G ⟶ G.componentGroupAt s :=
  toComponentGroup (k := S.residueField s) ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G)

/-- The restriction to the fibre over `s` of a point `x` of `G` has trivial image in the component
group of the fibre exactly when `x` has image in `G.identityComponentAtOpens hs`. -/
theorem pullback_map_comp_toComponentGroupAt_eq_one_iff (hs : IsClosed ({s} : Set S)) {T : Over S}
    (x : T ⟶ G.X) :
    (Over.pullback (S.fromSpecResidueField s)).map x ≫ (G.toComponentGroupAt s).hom.hom = 1 ↔
      Set.range x.left ⊆ G.identityComponentAtOpens hs :=
  (comp_toComponentGroup_eq_one_iff (k := S.residueField s) _ _).trans
    (G.range_pullback_map_left_subset_connectedComponent_iff hs x)

end LocallyOfFiniteType

/-- **The component group sequence.** Let `G` be a smooth group scheme over `S` and `s` a closed
point of `S`, with inclusion `i : Spec κ(s) ⟶ S`, such that the fibre `G_s` is affine. Then
`1 ⟶ G.identityComponentAt hs ⟶ G ⟶ i_* π₀(G_s) ⟶ 1` is an exact sequence of sheaves of groups on
the big étale site of `S`. -/
theorem isGroupExtension_identityComponentAt [Smooth G.X.hom] [IsAffine (G.X.hom.fiber s)]
    (hs : IsClosed ({s} : Set S)) :
    Sheaf.IsGroupExtension
      ((Scheme.etaleTopology.over S).uliftYonedaGrp.{w}.map (G.identityComponentAtι hs))
      (toBigPushforward Scheme.etaleTopology (S.fromSpecResidueField s)
        (G.toComponentGroupAt s)) := by
  have : IsClosedImmersion (S.fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.1 hs
  -- Instance search does not identify the base `Spec (S.residueField s)` with
  -- `Spec (.of (S.residueField s))` on its own, so the field is supplied explicitly.
  have : Etale (G.componentGroupAt s).X.hom := etale_componentGroup (k := S.residueField s) _
  have : Surjective (G.toComponentGroupAt s).hom.hom.left :=
    surjective_toComponentGroup (k := S.residueField s) _
  exact isGroupExtension_toBigPushforward _ _ _ fun x ↦
    (G.exists_comp_identityComponentAtι_iff hs x).trans
      (G.pullback_map_comp_toComponentGroupAt_eq_one_iff hs x).symm

end

end CategoryTheory.Grp
