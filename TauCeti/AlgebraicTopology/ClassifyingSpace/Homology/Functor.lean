/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.HomotopyFunctor
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Coordinates
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The singular homology of classifying spaces is naturally group homology

Let `k` be a commutative ring and `V` a `k`-module. The singular homology `Hₙ(BG; V)` of Milnor's
classifying space with coefficients in `V` is Mathlib's group homology `Hₙ(G, V)` with `G` acting
trivially on `V` (`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`). The
identification is assembled from the local-coefficient API: singular homology with coefficients
in `V` is twisted homology with coefficients in the constant system `V`
(`TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`), the constant system is the local
system associated to the trivial representation on `V`
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`), and the homology of `BG` with local
coefficients is group homology (`TauCeti.classifyingSpaceTwistedHomologyIsoGroupHomology`).

Both sides are functors of the group. On the left, compose the classifying-space functor
`TauCeti.classifyingSpaceFunctor` to based spaces, the underlying space of a based space, and
Mathlib's `n`-th singular homology functor with coefficients in `V`. On the right, take group
homology with trivial coefficients `V` and Mathlib's change-of-group maps
(`TauCeti.groupHomology.trivialFunctor`). The identification is natural for every group
homomorphism (`MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`),
so it is a natural isomorphism of functors on `GrpCat`
(`TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology`).

## Main definitions

* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`: the isomorphism
  `Hₙ(BG; V) ≅ Hₙ(G, V)`.
* `TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology`: the natural isomorphism
  `Hₙ(B-; V) ≅ Hₙ(-, V)` of functors `GrpCat ⥤ ModuleCat k`.

## Main results

* `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`: the
  isomorphism is natural in the group.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section II.4.
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]

/-- **The singular homology of the classifying space with coefficients in a module is group
homology**: for a commutative ring `k`, a `k`-module `V` and a group `G`, the singular homology
`Hₙ(BG; V)` of Milnor's classifying space is Mathlib's group homology `Hₙ(G, V)` with `G` acting
trivially on `V`. It identifies singular homology with twisted homology for the constant system
`V`, that system with the local system of the trivial representation on `V`, and the twisted
homology of `BG` with group homology. -/
def classifyingSpaceSingularHomologyIsoGroupHomologyTrivial (G : Type u) [Group G] (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj
        (TopCat.of (classifyingSpace G)) ≅
      groupHomology (Rep.trivial k G V) n :=
  (twistedHomologyConstantIso.{u, u, u} (TopCat.of (classifyingSpace G)) (ModuleCat.of k V)
      n).symm ≪≫
    twistedHomologyCoefficientIso
      ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso k V).symm n ≪≫
    classifyingSpaceTwistedHomologyIsoGroupHomology k (Rep.trivial k G V) n

end TauCeti

namespace MonoidHom

open TauCeti

variable {G H : Type u} [Group G] [Group H] (φ : G →* H)
  (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]

/-- **The singular homology of the classifying space is naturally group homology.** For every
group homomorphism `φ : G →* H`, the identifications `Hₙ(BG; V) ≅ Hₙ(G, V)` and
`Hₙ(BH; V) ≅ Hₙ(H, V)` carry the map induced by `MonoidHom.classifyingSpaceMap φ` to Mathlib's
change-of-group map `groupHomology.map φ`, with the identity on the trivial coefficients `V`. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
        (TopCat.ofHom φ.classifyingSpaceMap) ≫
        (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V H n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G V) (B := Rep.trivial k H V) (𝟙 _) n := by
  -- The local system of the trivial representation is constant, naturally along `φ`.
  have hT := IsQuotientCoveringMap.associatedLocalSystemTrivialIso_hom_naturality_over
    (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k V
    (F := TopCat.of (universalGSpace H))
    (q := TopCat.ofHom ⟨classifyingSpaceProj H, continuous_classifyingSpaceProj H⟩)
    (isQuotientCoveringMap_classifyingSpaceProj H) (TopCat.ofHom φ.universalGSpaceMap)
    (fun g x ↦ φ.universalGSpaceMap_smul g x) (TopCat.ofHom φ.classifyingSpaceMap)
    (ConcreteCategory.hom_ext _ _ fun x ↦ φ.classifyingSpaceMap_proj x)
  rw [← classifyingSpaceLocalSystemPullbackIso_def] at hT
  have hT' := congrArg Iso.inv (Iso.ext
    (α := φ.classifyingSpaceLocalSystemPullbackIso k (Rep.trivial k H V) ≪≫
      (pullback (TopCat.ofHom φ.classifyingSpaceMap).hom).mapIso
        (IsQuotientCoveringMap.associatedLocalSystemTrivialIso (E := TopCat.of (universalGSpace H))
          (p := TopCat.ofHom ⟨classifyingSpaceProj H, continuous_classifyingSpaceProj H⟩)
          (isQuotientCoveringMap_classifyingSpaceProj H) k V) ≪≫
      pullbackConstantIso (TopCat.ofHom φ.classifyingSpaceMap).hom (ModuleCat.of k V))
    (β := IsQuotientCoveringMap.associatedLocalSystemTrivialIso (E := TopCat.of (universalGSpace G))
      (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
      (isQuotientCoveringMap_classifyingSpaceProj G) k V) (by simpa using hT))
  simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc] at hT'
  -- Singular homology is twisted homology with constant coefficients, naturally in the space.
  have hS : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k V)).map (TopCat.ofHom φ.classifyingSpaceMap) ≫
        (twistedHomologyConstantIso.{u, u, u} (TopCat.of (classifyingSpace H))
          (ModuleCat.of k V) n).inv =
      (twistedHomologyConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
          (ModuleCat.of k V) n).inv ≫
        twistedHomologyCoefficientMap
          (pullbackConstantIso (TopCat.ofHom φ.classifyingSpaceMap).hom (ModuleCat.of k V)).inv n ≫
        twistedHomologyMap (TopCat.ofHom φ.classifyingSpaceMap)
          ((constantFunctor (TopCat.of (classifyingSpace H))).obj (ModuleCat.of k V)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
      twistedHomologyConstantIso_hom_space_naturality.{u, u, u},
      twistedHomologyCoefficientMap_inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  simp only [classifyingSpaceSingularHomologyIsoGroupHomologyTrivial, Iso.trans_hom, Iso.symm_hom,
    twistedHomologyCoefficientIso_hom, Category.assoc]
  rw [reassoc_of% hS, reassoc_of% (twistedHomologyMap_naturality.{u, u, u}
      (TopCat.ofHom φ.classifyingSpaceMap)
      (IsQuotientCoveringMap.associatedLocalSystemTrivialIso (E := TopCat.of (universalGSpace H))
        (p := TopCat.ofHom ⟨classifyingSpaceProj H, continuous_classifyingSpaceProj H⟩)
        (isQuotientCoveringMap_classifyingSpaceProj H) k V).inv n),
    φ.classifyingSpaceTwistedHomologyIsoGroupHomology_hom_pullback k (Rep.trivial k H V) n,
    ← twistedHomologyCoefficientMap_comp_assoc, ← twistedHomologyCoefficientMap_comp_assoc,
    Category.assoc, hT']
  -- What remains differs only by `Rep.res φ (Rep.trivial k H V) = Rep.trivial k G V`, which holds
  -- by definition of the restriction; the existing statements use the same identification.
  rfl

end MonoidHom

namespace TauCeti

/-- **The singular homology of the classifying space is naturally group homology.** The
isomorphisms `Hₙ(BG; V) ≅ Hₙ(G, V)` of `classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`
form a natural isomorphism, as functors of `G : GrpCat`, from the singular homology of Milnor's
classifying space with coefficients in `V` to group homology with trivial coefficients `V`. -/
def classifyingSpaceSingularHomologyNatIsoGroupHomology
    (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    classifyingSpaceFunctor ⋙ BasedTopologicalSpace.toTopPair ⋙ TopPair.proj₁ ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V) ≅
      groupHomology.trivialFunctor k V n :=
  NatIso.ofComponents (fun G ↦ classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n)
    -- The exposed functors send `φ` to the map induced by `TopCat.ofHom φ.hom.classifyingSpaceMap`
    -- and to `groupHomology.map φ.hom (𝟙 _) n`, the two sides of the naturality square.
    fun φ ↦ φ.hom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality k V n

/-- The components of the natural isomorphism are
`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`. -/
@[simp]
theorem classifyingSpaceSingularHomologyNatIsoGroupHomology_hom_app
    (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) (G : GrpCat.{u}) :
    (classifyingSpaceSingularHomologyNatIsoGroupHomology k V n).hom.app G =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).hom :=
  (rfl)

/-- The inverse components of the natural isomorphism are the inverses of
`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`. -/
@[simp]
theorem classifyingSpaceSingularHomologyNatIsoGroupHomology_inv_app
    (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) (G : GrpCat.{u}) :
    (classifyingSpaceSingularHomologyNatIsoGroupHomology k V n).inv.app G =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).inv :=
  (rfl)

end TauCeti
