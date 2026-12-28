/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Grassmannian.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.GroupScheme
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward

import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# The universal family over the Hopf-ideal locus of a group scheme over an arbitrary base

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, and let
`k` be a natural number. The relative Grassmannian `G(k, π_* 𝒪_G)` of the function algebra carries
the universal quotient closed subscheme `Q ⊆ G(k, π_* 𝒪_G) ×_X G`
(`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalIdeal`), and the closed subscheme
`L ⊆ G(k, π_* 𝒪_G)` of Hopf ideals (`CategoryTheory.Over.grassmannianHopfIdealLocus`). This file
defines the **universal family over the Hopf-ideal locus**, the base change
`Z = Q ×_{G(k, π_* 𝒪_G)} L` of `Q` to `L` (`CategoryTheory.Over.grassmannianHopfIdealLocusFamily`),
and proves that it is finite, flat and of finite presentation over `L`, of constant rank `k`. This
is the relative form of the corresponding statements over an affine base, for
`Module.Grassmannian.schemeHopfIdealLocusFamily`.

The proof is local on `L`. Over an affine open `U` of `X`, write `R = Γ(X, U)` and
`H = Γ(G ×_X Spec R, ⊤)` for the coordinate Hopf algebra of the base change of `G` to `U`, and
`e : G(k, Γ(π_* 𝒪_G, U)) ≅ G(k, H)` for the isomorphism of Grassmannians induced by
`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`. Then:

* the part of `G(k, π_* 𝒪_G) ×_X G` over `U` is identified with `G(k, H) ×_{Spec R} Spec H`,
  compatibly with `e` (`AlgebraicGeometry.Scheme.Hom.grassmannianPullbackChartHom`), and the
  universal quotient closed subscheme restricts to that of `H`
  (`AlgebraicGeometry.Scheme.Hom.isPullback_subschemeMap_schemeUniversalIdeal`);
* the part `L_U` of `L` over `U` is carried by `e` into the closed subscheme of Hopf ideals of
  `G(k, H)` (`CategoryTheory.Over.comap_grassmannianι_grassmannianHopfIdealLocus`), which defines
  an isomorphism `CategoryTheory.Over.toSchemeHopfIdealLocus` from `L_U` to the Hopf-ideal locus of
  `G(k, H)`.

Pasting the resulting cartesian squares, the base change of `Z ⟶ L` to `L_U` is also the base
change of the universal family `Module.Grassmannian.schemeHopfIdealLocusFamily R H k` along
`CategoryTheory.Over.toSchemeHopfIdealLocus`, through the comparison morphism
`CategoryTheory.Over.toSchemeHopfIdealLocusFamilyOfAffineOpen`. Finiteness, flatness and finite
presentation are stable under base change and local on the target, and so is the rank, so all four
statements follow from the affine ones.

That `Z` is a closed subgroup scheme of the base change of `G` to `L` is
`CategoryTheory.Over.grassmannianUniversalSubgroup`. The compatibility of the universal family
`Z ⟶ L` with base change on `X`, as a scheme over `L`, is
`CategoryTheory.Over.isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap`; that of the universal
subgroup, with its group structure, is
`CategoryTheory.Over.grassmannianUniversalSubgroup_pullback_eq_mapIso_baseChange`.

## Main definitions

* `CategoryTheory.Over.grassmannianHopfIdealLocusFamily G k`: the universal family over the
  Hopf-ideal locus of `G(k, π_* 𝒪_G)`.
* `CategoryTheory.Over.grassmannianHopfIdealLocusFamilyHom G k`: its projection to the Hopf-ideal
  locus.
* `CategoryTheory.Over.grassmannianHopfIdealLocusFamilyι G k`: its inclusion into the universal
  quotient closed subscheme of `G(k, π_* 𝒪_G) ×_X G`, a closed immersion.
* `CategoryTheory.Over.toSchemeHopfIdealLocus G k U`: over an affine open `U` of `X`, the
  isomorphism from the part `L_U` of the Hopf-ideal locus over `U` to the Hopf-ideal locus of
  `G(k, H)`.
* `CategoryTheory.Over.toComapGrassmannianUniversalIdeal G k U`: the inclusion of the family over
  `L_U` into the part of the universal quotient closed subscheme over `U`.
* `CategoryTheory.Over.toSchemeHopfIdealLocusFamilyOfAffineOpen G k U`: the comparison
  isomorphism from the family over `L_U` to the universal family over the Hopf-ideal locus of
  `G(k, H)`.

## Main results

* `CategoryTheory.Over.isPullback_grassmannianHopfIdealLocusFamily`: the family is the base change
  of the universal quotient closed subscheme to the Hopf-ideal locus.
* `CategoryTheory.Over.toSchemeHopfIdealLocus_toSpec`: the isomorphism over `L_U` lies over
  `Spec Γ(X, U)`.
* `CategoryTheory.Over.isIso_toSchemeHopfIdealLocus` and
  `CategoryTheory.Over.isIso_toSchemeHopfIdealLocusFamilyOfAffineOpen`: the two comparison maps
  over `L_U` are isomorphisms.
* `CategoryTheory.Over.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen`: over `L_U`, the
  family is the base change of the universal family over the Hopf-ideal locus of `G(k, H)`.
* `CategoryTheory.Over.isFinite_grassmannianHopfIdealLocusFamilyHom`,
  `CategoryTheory.Over.flat_grassmannianHopfIdealLocusFamilyHom` and
  `CategoryTheory.Over.locallyOfFinitePresentation_grassmannianHopfIdealLocusFamilyHom`: the family
  is finite locally free over the Hopf-ideal locus.
* `CategoryTheory.Over.finrank_grassmannianHopfIdealLocusFamilyHom`: it has constant rank `k`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Module.Grassmannian Scheme.IdealSheafData

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] [IsAffineHom G.hom] (k : ℕ)

/-- The **universal family over the Hopf-ideal locus**: for a group scheme `G` affine over `X`, the
base change of the universal quotient closed subscheme of `G(k, π_* 𝒪_G) ×_X G`
(`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalIdeal`) to the closed subscheme of Hopf ideals
of `G(k, π_* 𝒪_G)` (`CategoryTheory.Over.grassmannianHopfIdealLocus`). It is finite locally free of
rank `k` over the Hopf-ideal locus. -/
noncomputable def grassmannianHopfIdealLocusFamily : Scheme.{u} :=
  Limits.pullback ((G.hom.grassmannianUniversalIdeal k).subschemeι ≫ pullback.fst _ _)
    (G.grassmannianHopfIdealLocus k).subschemeι

/-- The projection of the universal family over the Hopf-ideal locus to the Hopf-ideal locus. It
is finite locally free of rank `k`
(`CategoryTheory.Over.finrank_grassmannianHopfIdealLocusFamilyHom`). -/
noncomputable def grassmannianHopfIdealLocusFamilyHom :
    G.grassmannianHopfIdealLocusFamily k ⟶ (G.grassmannianHopfIdealLocus k).subscheme :=
  pullback.snd _ _

/-- The inclusion of the universal family over the Hopf-ideal locus into the universal quotient
closed subscheme of `G(k, π_* 𝒪_G) ×_X G`. It is a closed immersion, as the base change of the
inclusion of the Hopf-ideal locus. -/
noncomputable def grassmannianHopfIdealLocusFamilyι :
    G.grassmannianHopfIdealLocusFamily k ⟶ (G.hom.grassmannianUniversalIdeal k).subscheme :=
  pullback.fst _ _

/-- The universal family over the Hopf-ideal locus is the base change of the universal quotient
closed subscheme to the Hopf-ideal locus. -/
theorem isPullback_grassmannianHopfIdealLocusFamily :
    IsPullback (G.grassmannianHopfIdealLocusFamilyι k) (G.grassmannianHopfIdealLocusFamilyHom k)
      ((G.hom.grassmannianUniversalIdeal k).subschemeι ≫ pullback.fst _ _)
      (G.grassmannianHopfIdealLocus k).subschemeι :=
  IsPullback.of_hasPullback _ _

instance isClosedImmersion_grassmannianHopfIdealLocusFamilyι :
    IsClosedImmersion (G.grassmannianHopfIdealLocusFamilyι k) :=
  MorphismProperty.of_isPullback (G.isPullback_grassmannianHopfIdealLocusFamily k).flip
    inferInstance

section AffineOpen

variable (U : X.affineOpens)

/-- The isomorphism `G(k, Γ(π_* 𝒪_G, U)) ≅ G(k, Γ(G ×_X Spec Γ(X, U), ⊤))` of Grassmannians over
`Spec Γ(X, U)` induced by `AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`, with its
source written as the chart `Scheme.Modules.grassmannianChart`, the codomain of the projections
from the fibre products over the chart, so that its composites with them can be rewritten. -/
private noncomputable abbrev chartIso :
    Scheme.Modules.grassmannianChart G.hom.pushforwardStructureAlgebra.X k U ≅
      scheme Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k :=
  schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)

/-- The isomorphism from the part over an affine open `U` of `X` of the Hopf-ideal locus of
`G(k, π_* 𝒪_G)` to the Hopf-ideal locus of the Grassmannian of `Γ(G ×_X Spec Γ(X, U), ⊤)`, induced
by the isomorphism `G(k, Γ(π_* 𝒪_G, U)) ≅ G(k, Γ(G ×_X Spec Γ(X, U), ⊤))` of Grassmannians given by
`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`
(`CategoryTheory.Over.isIso_toSchemeHopfIdealLocus`). -/
noncomputable def toSchemeHopfIdealLocus :
    Limits.pullback (G.grassmannianHopfIdealLocus k).subschemeι
        (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U) ⟶
      (schemeHopfIdealLocus Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
        k).subscheme :=
  IsClosedImmersion.lift (subschemeι _) (pullback.snd _ _ ≫ (G.chartIso k U).hom) <| by
    rw [ker_subschemeι, Scheme.Hom.ker_comp, le_map_iff_comap_le]
    refine (G.comap_grassmannianι_grassmannianHopfIdealLocus k U).symm.trans_le ?_
    rw [ker_eq_comap_of_isPullback _ (IsPullback.of_hasPullback _ _).flip, ker_subschemeι]

/-- `CategoryTheory.Over.toSchemeHopfIdealLocus`, followed by the inclusion of the Hopf-ideal
locus, is the projection to `G(k, Γ(π_* 𝒪_G, U))` followed by the isomorphism of Grassmannians. -/
@[reassoc (attr := simp)]
theorem toSchemeHopfIdealLocus_subschemeι :
    G.toSchemeHopfIdealLocus k U ≫ subschemeι _ = pullback.snd _ _ ≫
      (schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)).hom :=
  IsClosedImmersion.lift_fac _ _ _

/-- `CategoryTheory.Over.toSchemeHopfIdealLocus` lies over `Spec Γ(X, U)`: followed by the
structure morphism of the Hopf-ideal locus of `G(k, Γ(G ×_X Spec Γ(X, U), ⊤))`, it is the projection
to `G(k, Γ(π_* 𝒪_G, U))` followed by its structure morphism. -/
@[reassoc]
theorem toSchemeHopfIdealLocus_toSpec : G.toSchemeHopfIdealLocus k U ≫
    (schemeHopfIdealLocus Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
      k).subschemeι ≫ toSpec _ _ k =
      pullback.snd _ _ ≫ toSpec Γ(X, U.val) Γ(G.hom.pushforwardStructureAlgebra.X, U.val) k := by
  rw [toSchemeHopfIdealLocus_subschemeι_assoc]
  -- `rw [schemeIsoOfLinearEquiv_hom_toSpec]` cannot match: the goal uses `U.property` as a proof
  -- of `IsAffineOpen U`, which holds only after unfolding `X.affineOpens`.
  exact congrArg (pullback.snd _ _ ≫ ·)
    (schemeIsoOfLinearEquiv_hom_toSpec (k := k) (G.hom.pushforwardSectionsLinearEquiv U.property))

/-- `CategoryTheory.Over.toSchemeHopfIdealLocus` is an isomorphism: the isomorphism of
Grassmannians carries the ideal sheaf of `L_U` in `G(k, Γ(π_* 𝒪_G, U))` to the one of the
Hopf-ideal locus of `G(k, Γ(G ×_X Spec Γ(X, U), ⊤))`. -/
instance isIso_toSchemeHopfIdealLocus : IsIso (G.toSchemeHopfIdealLocus k U) := by
  have h : IsPullback ((schemeHopfIdealLocus _ _ k).subschemeι ≫ (G.chartIso k U).inv) (𝟙 _)
      (G.chartIso k U).hom (schemeHopfIdealLocus _ _ k).subschemeι :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  refine IsClosedImmersion.isIso_of_ker_eq (pullback.snd _ _) (subschemeι _ ≫ (G.chartIso k U).inv)
    _ (by simp [toSchemeHopfIdealLocus]) ?_
  rw [ker_eq_comap_of_isPullback _ (IsPullback.of_hasPullback _ _).flip, ker_subschemeι,
    ker_eq_comap_of_isPullback _ h, ker_subschemeι]
  exact G.comap_grassmannianι_grassmannianHopfIdealLocus k U

/-- The inclusion of the universal family over the part `L_U` of the Hopf-ideal locus over an
affine open `U` of `X` into the part over `U` of the universal quotient closed subscheme of
`G(k, π_* 𝒪_G) ×_X G`: the restriction of
`CategoryTheory.Over.grassmannianHopfIdealLocusFamilyι` over `U`. -/
noncomputable def toComapGrassmannianUniversalIdeal :
    Limits.pullback (G.grassmannianHopfIdealLocusFamilyHom k)
        (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
          (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) ⟶
      ((G.hom.grassmannianUniversalIdeal k).comap
        (pullback.fst (pullback.fst
            (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) G.hom)
          (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U))).subscheme :=
  ((G.hom.grassmannianUniversalIdeal k).isPullback_subschemeMap_comap _
      (IsPullback.of_hasPullback _ _)).lift
    (pullback.fst _ _ ≫ G.grassmannianHopfIdealLocusFamilyι k)
    (pullback.snd _ _ ≫ pullback.snd _ _) <| by
      rw [Category.assoc, (G.isPullback_grassmannianHopfIdealLocusFamily k).w,
        pullback.condition_assoc, pullback.condition, Category.assoc]

/-- `CategoryTheory.Over.toComapGrassmannianUniversalIdeal` lifts
`CategoryTheory.Over.grassmannianHopfIdealLocusFamilyι`. -/
@[reassoc (attr := simp)]
theorem toComapGrassmannianUniversalIdeal_subschemeMap :
    G.toComapGrassmannianUniversalIdeal k U ≫ subschemeMap _ _ (pullback.fst _ _)
        (le_map_comap _ _) =
      pullback.fst _ _ ≫ G.grassmannianHopfIdealLocusFamilyι k :=
  IsPullback.lift_fst _ _ _ _

/-- `CategoryTheory.Over.toComapGrassmannianUniversalIdeal` lies over the projection of `L_U` to
`G(k, Γ(π_* 𝒪_G, U))`. -/
@[reassoc (attr := simp)]
theorem toComapGrassmannianUniversalIdeal_subschemeι_snd :
    G.toComapGrassmannianUniversalIdeal k U ≫ subschemeι _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
  IsPullback.lift_snd _ _ _ _

/-- The comparison morphism from the universal family over the part `L_U` of the Hopf-ideal locus
over an affine open `U` of `X` to the universal family over the Hopf-ideal locus of the
Grassmannian of the coordinate Hopf algebra `Γ(G ×_X Spec Γ(X, U), ⊤)`. It exhibits the former as
a base change of the latter
(`CategoryTheory.Over.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen`), and it is an
isomorphism (`CategoryTheory.Over.isIso_toSchemeHopfIdealLocusFamilyOfAffineOpen`). -/
noncomputable def toSchemeHopfIdealLocusFamilyOfAffineOpen :
    Limits.pullback (G.grassmannianHopfIdealLocusFamilyHom k)
        (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
          (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) ⟶
      schemeHopfIdealLocusFamily Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k :=
  (isPullback_schemeHopfIdealLocusFamily _ _ k).lift
    (G.toComapGrassmannianUniversalIdeal k U ≫ subschemeMap
        ((G.hom.grassmannianUniversalIdeal k).comap
          (pullback.fst (pullback.fst
              (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) G.hom)
            (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)))
        (schemeUniversalIdeal Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k)
        (G.hom.grassmannianPullbackChartHom k U)
        (Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal G.hom k U ▸ le_map_comap _ _))
    (pullback.snd _ _ ≫ G.toSchemeHopfIdealLocus k U) <| by
      simp only [Category.assoc, subschemeMap_subschemeι_assoc,
        Scheme.Hom.grassmannianPullbackChartHom_fst, toSchemeHopfIdealLocus_subschemeι]
      exact G.toComapGrassmannianUniversalIdeal_subschemeι_snd_assoc k U (G.chartIso k U).hom

/-- `CategoryTheory.Over.toSchemeHopfIdealLocusFamilyOfAffineOpen` is compatible with the
inclusions `CategoryTheory.Over.toComapGrassmannianUniversalIdeal` and
`Module.Grassmannian.schemeHopfIdealLocusFamilyι` into the universal quotient closed subschemes,
through the chart map `AlgebraicGeometry.Scheme.Hom.grassmannianPullbackChartHom`. -/
@[reassoc (attr := simp)]
theorem toSchemeHopfIdealLocusFamilyOfAffineOpen_schemeHopfIdealLocusFamilyι :
    G.toSchemeHopfIdealLocusFamilyOfAffineOpen k U ≫ schemeHopfIdealLocusFamilyι _ _ k =
      G.toComapGrassmannianUniversalIdeal k U ≫
        subschemeMap
          ((G.hom.grassmannianUniversalIdeal k).comap
            (pullback.fst (pullback.fst
                (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) G.hom)
              (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)))
          (schemeUniversalIdeal Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k)
          (G.hom.grassmannianPullbackChartHom k U)
          (Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal G.hom k U ▸ le_map_comap _ _) :=
  IsPullback.lift_fst _ _ _ _

/-- `CategoryTheory.Over.toSchemeHopfIdealLocusFamilyOfAffineOpen` lies over
`CategoryTheory.Over.toSchemeHopfIdealLocus`. -/
@[reassoc (attr := simp)]
theorem toSchemeHopfIdealLocusFamilyOfAffineOpen_schemeHopfIdealLocusFamilyHom :
    G.toSchemeHopfIdealLocusFamilyOfAffineOpen k U ≫ schemeHopfIdealLocusFamilyHom _ _ k =
      pullback.snd _ _ ≫ G.toSchemeHopfIdealLocus k U :=
  IsPullback.lift_snd _ _ _ _

/-- **The universal family over the part of the Hopf-ideal locus over an affine open.** Over the
part `L_U` of the Hopf-ideal locus over an affine open `U` of `X`, the universal family is the base
change of the universal family over the Hopf-ideal locus of the Grassmannian of the coordinate Hopf
algebra `Γ(G ×_X Spec Γ(X, U), ⊤)` along `CategoryTheory.Over.toSchemeHopfIdealLocus`. -/
theorem isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen :
    IsPullback (G.toSchemeHopfIdealLocusFamilyOfAffineOpen k U) (pullback.snd _ _)
      (schemeHopfIdealLocusFamilyHom _ _ k) (G.toSchemeHopfIdealLocus k U) := by
  have hc : IsPullback (G.toComapGrassmannianUniversalIdeal k U) (pullback.snd _ _)
      (subschemeι _ ≫ pullback.snd _ _) (pullback.snd _ _) := by
    refine IsPullback.of_right ?_ (G.toComapGrassmannianUniversalIdeal_subschemeι_snd k U)
      ((G.hom.grassmannianUniversalIdeal k).isPullback_subschemeMap_comap _
        (IsPullback.of_hasPullback _ _))
    rw [toComapGrassmannianUniversalIdeal_subschemeMap, ← pullback.condition]
    exact (IsPullback.of_hasPullback _ _).paste_horiz
      (G.isPullback_grassmannianHopfIdealLocusFamily k)
  refine IsPullback.of_right ?_
    (G.toSchemeHopfIdealLocusFamilyOfAffineOpen_schemeHopfIdealLocusFamilyHom k U)
    (isPullback_schemeHopfIdealLocusFamily _ _ k)
  rw [toSchemeHopfIdealLocusFamilyOfAffineOpen_schemeHopfIdealLocusFamilyι,
    toSchemeHopfIdealLocus_subschemeι]
  exact hc.paste_horiz (G.hom.isPullback_subschemeMap_schemeUniversalIdeal k U)

/-- `CategoryTheory.Over.toSchemeHopfIdealLocusFamilyOfAffineOpen` is an isomorphism, as the base
change of the isomorphism `CategoryTheory.Over.toSchemeHopfIdealLocus`. -/
instance isIso_toSchemeHopfIdealLocusFamilyOfAffineOpen :
    IsIso (G.toSchemeHopfIdealLocusFamilyOfAffineOpen k U) :=
  (G.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen k U).isIso_fst_of_isIso

end AffineOpen

/-- The open cover of the Hopf-ideal locus by its parts over the affine opens of `X`. -/
private noncomputable abbrev hopfIdealLocusOpenCover :
    (G.grassmannianHopfIdealLocus k).subscheme.OpenCover :=
  (Scheme.Modules.grassmannianOpenCover G.hom.pushforwardStructureAlgebra.X k).pullback₁
    (G.grassmannianHopfIdealLocus k).subschemeι

/-- A property of morphisms which is stable under base change and local on the target holds for
the universal family over the Hopf-ideal locus as soon as it holds, for every affine open `U` of
`X`, for the universal family over the Hopf-ideal locus of the Grassmannian of the coordinate Hopf
algebra `Γ(G ×_X Spec Γ(X, U), ⊤)`. -/
private theorem grassmannianHopfIdealLocusFamilyHom_of_forall {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (hP : ∀ U : X.affineOpens, P (schemeHopfIdealLocusFamilyHom Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k)) :
    P (G.grassmannianHopfIdealLocusFamilyHom k) :=
  (G.hopfIdealLocusOpenCover k).of_forall_isPullback P fun (U : X.affineOpens) ↦
    ⟨_, _, _, IsPullback.of_hasPullback _ _,
      MorphismProperty.of_isPullback
        (G.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen k U) (hP U)⟩

/-- The universal family over the Hopf-ideal locus is finite over the Hopf-ideal locus. -/
instance isFinite_grassmannianHopfIdealLocusFamilyHom :
    IsFinite (G.grassmannianHopfIdealLocusFamilyHom k) :=
  G.grassmannianHopfIdealLocusFamilyHom_of_forall k fun _ ↦ inferInstance

/-- The universal family over the Hopf-ideal locus is flat over the Hopf-ideal locus. -/
instance flat_grassmannianHopfIdealLocusFamilyHom :
    AlgebraicGeometry.Flat (G.grassmannianHopfIdealLocusFamilyHom k) := by
  -- Instance search does not find the locality of flatness through `HasRingHomProperty`.
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @AlgebraicGeometry.Flat
  exact G.grassmannianHopfIdealLocusFamilyHom_of_forall k fun _ ↦ inferInstance

/-- The universal family over the Hopf-ideal locus is locally of finite presentation over the
Hopf-ideal locus. -/
instance locallyOfFinitePresentation_grassmannianHopfIdealLocusFamilyHom :
    LocallyOfFinitePresentation (G.grassmannianHopfIdealLocusFamilyHom k) := by
  -- Instance search does not find the locality of finite presentation through
  -- `HasRingHomProperty`.
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  exact G.grassmannianHopfIdealLocusFamilyHom_of_forall k fun _ ↦ inferInstance

/-- The universal family over the Hopf-ideal locus has constant rank `k` over the Hopf-ideal
locus. -/
@[simp]
theorem finrank_grassmannianHopfIdealLocusFamilyHom
    (y : (G.grassmannianHopfIdealLocus k).subscheme) :
    Scheme.Hom.finrank (G.grassmannianHopfIdealLocusFamilyHom k) y = k := by
  let U : X.affineOpens := (G.hopfIdealLocusOpenCover k).idx y
  obtain ⟨z, hz⟩ : y ∈ Set.range (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) :=
    (G.hopfIdealLocusOpenCover k).covers y
  rw [← hz]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback _ _) z).symm.trans
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _
      (G.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen k U) z).trans
        (finrank_schemeHopfIdealLocusFamilyHom _))

end CategoryTheory.Over
