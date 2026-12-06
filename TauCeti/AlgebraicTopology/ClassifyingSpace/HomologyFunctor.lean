/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.HomotopyFunctor
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The singular homology of classifying spaces is naturally group homology

For a commutative ring `k` and `n : ℕ`, the singular homology `Hₙ(BG; k)` of Milnor's classifying
space is a functor of the group `G`: the composite of the classifying-space functor
`TauCeti.classifyingSpaceFunctor` to based spaces, the underlying space of a based space, and
Mathlib's `n`-th singular homology functor with coefficients in `k`. Group homology `Hₙ(G, k)` with
trivial coefficients is a functor of `G` through Mathlib's change-of-group maps
(`TauCeti.groupHomology.trivialFunctor`). The isomorphisms
`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology` assemble into a natural isomorphism
between these two functors on `GrpCat`
(`TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology`); naturality is
`MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality`.

## Main definitions

* `TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology`: the natural isomorphism
  `Hₙ(B-; k) ≅ Hₙ(-, k)` of functors `GrpCat ⥤ ModuleCat k`, with components
  `classifyingSpaceSingularHomologyIsoGroupHomology`
  (`TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology_hom_app`, `_inv_app`).

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section II.4.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

/-- **The singular homology of the classifying space is naturally group homology.** The
isomorphisms `Hₙ(BG; k) ≅ Hₙ(G, k)` of `classifyingSpaceSingularHomologyIsoGroupHomology` form a
natural isomorphism, as functors of `G : GrpCat`, from the singular homology of Milnor's
classifying space with coefficients in `k` to group homology with trivial coefficients `k`. -/
def classifyingSpaceSingularHomologyNatIsoGroupHomology (k : Type u) [CommRing k] (n : ℕ) :
    classifyingSpaceFunctor ⋙ BasedTopologicalSpace.toTopPair ⋙ TopPair.proj₁ ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k) ≅
      groupHomology.trivialFunctor k k n :=
  NatIso.ofComponents (fun G ↦ classifyingSpaceSingularHomologyIsoGroupHomology k G n)
    -- The exposed functors send `φ` to the homology map of `TopCat.ofHom φ.hom.classifyingSpaceMap`
    -- and to `groupHomology.map φ.hom (𝟙 _) n`, the two sides of the naturality square.
    fun φ ↦ φ.hom.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n

/-- The components of the natural isomorphism are
`classifyingSpaceSingularHomologyIsoGroupHomology`. -/
@[simp]
theorem classifyingSpaceSingularHomologyNatIsoGroupHomology_hom_app (k : Type u) [CommRing k]
    (n : ℕ) (G : GrpCat.{u}) :
    (classifyingSpaceSingularHomologyNatIsoGroupHomology k n).hom.app G =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom :=
  (rfl)

/-- The inverse components of the natural isomorphism are the inverses of
`classifyingSpaceSingularHomologyIsoGroupHomology`. -/
@[simp]
theorem classifyingSpaceSingularHomologyNatIsoGroupHomology_inv_app (k : Type u) [CommRing k]
    (n : ℕ) (G : GrpCat.{u}) :
    (classifyingSpaceSingularHomologyNatIsoGroupHomology k n).inv.app G =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).inv :=
  (rfl)

end TauCeti
