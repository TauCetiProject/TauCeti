/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Coordinates

/-!
# The singular homology of a classifying space is group homology

For every group `G`, every commutative ring `k` and every `k`-module `V`, the singular homology of
Milnor's classifying space `classifyingSpace G` with coefficients in `V` is Mathlib's group
homology of `G` with coefficients in the trivial representation `V`, in every degree
(`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`):

`Hₙ(BG; V) ≅ Hₙ(G, V)`.

For `V = k` this is `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`:
`Hₙ(BG; k) ≅ Hₙ(G, k)`.

The identification is assembled from the local-coefficient comparison. Singular homology with
coefficients in `V` is twisted homology with coefficients in the constant system `V`
(`TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`); the constant system is the local
system associated to the trivial representation on `V` by the orbit map of the countable join
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`); and the homology of `BG` with local
coefficients is group homology (`TauCeti.classifyingSpaceTwistedHomologyIsoGroupHomology`), since
the countable join `universalGSpace G` is contractible and its orbit map is the quotient covering
map of a free action. No hypothesis on `G` is needed.

The identification is natural in the group: for every `φ : G →* H`, the map
`Hₙ(BG; V) ⟶ Hₙ(BH; V)` induced by the strictly functorial map `MonoidHom.classifyingSpaceMap φ` is
Mathlib's change-of-group map `groupHomology.map φ`
(`MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`). No hypothesis
on `φ` is needed. `TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Functor` packages this as
a natural isomorphism of functors on `GrpCat`.

## Main definitions

* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`: the isomorphism
  `Hₙ(BG; V) ≅ Hₙ(G, V)`.
* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`: its case `V = k`,
  `Hₙ(BG; k) ≅ Hₙ(G, k)`.

## Main results

* `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`,
  `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality`,
  `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_inv_naturality`: the isomorphisms
  are natural in the group.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section II.4 and Section III.8.
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430--436.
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

/-- **The singular homology of the classifying space is group homology**: for every group `G`,
the singular homology `Hₙ(BG; k)` of Milnor's classifying space with coefficients in a
commutative ring `k` is Mathlib's group homology `Hₙ(G, k)` of the trivial representation. It is
the case `V = k` of `classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`. -/
def classifyingSpaceSingularHomologyIsoGroupHomology (G : Type u) [Group G] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n ≅
      groupHomology (Rep.trivial k G k) n :=
  classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k k G n

end TauCeti

namespace MonoidHom

open TauCeti

variable {G H : Type u} [Group G] [Group H] (φ : G →* H)

section Trivial

variable (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]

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

end Trivial

/-- **The singular homology of the classifying space is naturally group homology.** For every
group homomorphism `φ : G →* H`, the identifications `Hₙ(BG; k) ≅ Hₙ(G, k)` and
`Hₙ(BH; k) ≅ Hₙ(H, k)` carry the map induced by `MonoidHom.classifyingSpaceMap φ` to Mathlib's
change-of-group map `groupHomology.map φ`, with the identity on the trivial coefficients `k`. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality
    (k : Type u) [CommRing k] (n : ℕ) :
    HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom φ.classifyingSpaceMap)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k H n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n :=
  -- Singular homology with coefficients in `k` is by definition the homology of `singularChains k`.
  φ.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality k k n

/-- The inverse identification of group homology with the singular homology of the classifying
space is natural in the group. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomology_inv_naturality
    (k : Type u) [CommRing k] (n : ℕ) :
    groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k H n).inv =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).inv ≫
        HomologicalComplex.homologyMap
          ((singularChains k).map (TopCat.ofHom φ.classifyingSpaceMap)) n := by
  rw [Iso.comp_inv_eq, Category.assoc,
    φ.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n, Iso.inv_hom_id_assoc]

end MonoidHom
