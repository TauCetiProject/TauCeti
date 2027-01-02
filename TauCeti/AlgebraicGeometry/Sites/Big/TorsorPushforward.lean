/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict

/-!
# Direct images of torsors on big sites

Let `J` be a topology on schemes, `f : Y ⟶ X` a morphism of schemes, and `G` a sheaf of groups on
the big `J`-site of `Y`. Its direct image `f_* G`, whose sections over `T` are `G(T ×_X Y)`, is the
Weil restriction of `G` along `f`. If base change along `f` preserves locally nonempty sheaves, for
instance if `f` is finite étale and `J` is the étale or the fppf topology
(`TauCeti.AlgebraicGeometry.FiniteEtale.Pushforward`), then `Q ↦ f_* Q` is a functor from
`G`-torsors on `Y` to `f_* G`-torsors on `X`. It is an equivalence if moreover presheaves of sets on
the big `J`-site of `Y` have sheafifications (`HasWeakSheafify`) and the morphisms which become
isomorphisms after sheafification are the locally bijective ones (`WEqualsLocallyBijective`).

The functor `f.torsorPushforward J G` is the restriction of torsors along `Over.pullback f`, so the
results of `TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.OverPushforward` on the slices
of any site with pullbacks apply to it. They show that direct images of torsors are compatible with
composition of morphisms and with base change in `X`, and that the direct image along an identity is
the identity. They also give a bijection on isomorphisms over a base change, such as the
modifications away from a closed subscheme.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.torsorPushforward`: the direct image functor on torsors.
* `AlgebraicGeometry.Scheme.Hom.torsorPushforwardEquivalence`: it is an equivalence.

## References

* [Stacks Project, Section 21.4](https://stacks.math.columbia.edu/tag/03AG), for torsors under a
  sheaf of groups.
-/

public section

open CategoryTheory

universe w u

namespace AlgebraicGeometry.Scheme

variable (J : GrothendieckTopology Scheme.{u}) {X Y : Scheme.{u}} (f : Y ⟶ X)
  [Functor.PreservesLocallyNonempty.{w} (Over.pullback f) (J.over X) (J.over Y)]

/-- The direct image of torsors along `f : Y ⟶ X` on big `J`-sites: it sends a `G`-torsor `Q` on `Y`
to the `f_* G`-torsor `T ↦ Q(T ×_X Y)` on `X`. -/
noncomputable abbrev Hom.torsorPushforward (G : Sheaf (J.over Y) GrpCat.{w}) :
    Sheaf.Torsor G ⥤ Sheaf.Torsor ((f.bigPushforward J GrpCat.{w}).obj G) :=
  Sheaf.Torsor.restrictFunctor (J.over X) (Over.pullback f) G

/-- **Torsors under a Weil restriction.** If base change along `f : Y ⟶ X` preserves locally
nonempty sheaves, for instance if `f` is finite étale and `J` is the étale or the fppf topology, the
direct image is an equivalence from `G`-torsors on `Y` to `f_* G`-torsors on `X`. This assumes that
presheaves of sets on the big `J`-site of `Y` have sheafifications and that the morphisms which
become isomorphisms after sheafification are the locally bijective ones: they are used to construct
the pullback `P.pullback (𝟙 _)` of an `f_* G`-torsor `P` to a `G`-torsor, which is a sheafification.
The direct image of that pullback is isomorphic to `P` by `Sheaf.Torsor.restrictPullbackIso`, and
the pullback of the direct image of a `G`-torsor `Q` is isomorphic to `Q` by
`Sheaf.Torsor.pullbackRestrictIso`. -/
noncomputable def Hom.torsorPushforwardEquivalence [HasWeakSheafify (J.over Y) (Type w)]
    [(J.over Y).WEqualsLocallyBijective (Type w)] (G : Sheaf (J.over Y) GrpCat.{w}) :
    Sheaf.Torsor G ≌ Sheaf.Torsor ((f.bigPushforward J GrpCat.{w}).obj G) :=
  (f.torsorPushforward J G).asEquivalence

@[simp]
theorem Hom.torsorPushforwardEquivalence_functor [HasWeakSheafify (J.over Y) (Type w)]
    [(J.over Y).WEqualsLocallyBijective (Type w)] (G : Sheaf (J.over Y) GrpCat.{w}) :
    (f.torsorPushforwardEquivalence J G).functor = f.torsorPushforward J G :=
  (rfl)

end AlgebraicGeometry.Scheme
