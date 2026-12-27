/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward.BaseChange

/-!
# Base change of the universal family over the Hopf-ideal locus

For a group scheme `G` affine over `X` and a morphism `f : Y ⟶ X`, let `L` and `L'` be the
closed subschemes of Hopf ideals of the relative Grassmannians of `G` and of `G ×_X Y`
(`CategoryTheory.Over.grassmannianHopfIdealLocus`), and `Z ⟶ L`, `Z' ⟶ L'` the universal families
over them (`CategoryTheory.Over.grassmannianHopfIdealLocusFamily`). This file proves that `Z'` is
the base change of `Z` along the comparison `L' ⟶ L`, which itself exhibits `L'` as the base change
of `L` along `f`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`).

The family `Z` is the base change to `L` of the universal quotient closed subscheme of
`G(k, π_* 𝒪_G) ×_X G`, and the universal quotient closed subscheme of the base change is the base
change of that of `G` along the comparison of Grassmannians
(`CategoryTheory.Over.isPullback_subschemeMap_grassmannianUniversalIdeal`); the statement follows
by pasting the two cartesian squares.

## Main definitions

* `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom G f k`: the comparison `L' ⟶ L` of
  the Hopf-ideal loci.
* `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyMap G f k`: the comparison
  `Z' ⟶ Z` of the universal families.

## Main results

* `CategoryTheory.Over.isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap`: **base change of
  the universal family over the Hopf-ideal locus**.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData
open scoped CategoryTheory.Obj

namespace CategoryTheory.Over

variable {X Y : Scheme.{u}} (G : Over X) [GrpObj G] [IsAffineHom G.hom] (f : Y ⟶ X) (k : ℕ)

/-- The comparison `L' ⟶ L` of the Hopf-ideal loci of `G ×_X Y` and of `G`, the restriction of
`CategoryTheory.Over.pullbackGrassmannianHom`. It exhibits `L'` as the base change of `L` along
`f` (`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`). -/
noncomputable def pullbackGrassmannianHopfIdealLocusHom :
    (((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subscheme ⟶
      (G.grassmannianHopfIdealLocus k).subscheme :=
  subschemeMap (((Over.pullback f).obj G).grassmannianHopfIdealLocus k)
    (G.grassmannianHopfIdealLocus k) (G.pullbackGrassmannianHom f k)
    (le_map_iff_comap_le.2 (G.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus f k).le)

/-- `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom` is the restriction of
`CategoryTheory.Over.pullbackGrassmannianHom`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusHom_subschemeι :
    G.pullbackGrassmannianHopfIdealLocusHom f k ≫ (G.grassmannianHopfIdealLocus k).subschemeι =
      (((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
        G.pullbackGrassmannianHom f k :=
  subschemeMap_subschemeι _ _ _ _

/-- The comparison `Z' ⟶ Z` of the universal families over the Hopf-ideal loci of `G ×_X Y` and of
`G`, lying over `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`. -/
noncomputable def pullbackGrassmannianHopfIdealLocusFamilyMap :
    ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamily k ⟶
      G.grassmannianHopfIdealLocusFamily k :=
  (G.isPullback_grassmannianHopfIdealLocusFamily k).lift
    (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyι k ≫
      subschemeMap (((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k)
        (G.hom.grassmannianUniversalIdeal k) (G.pullbackGrassmannianPullbackHom f k)
        (le_map_iff_comap_le.2
          (G.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal f k).le))
    (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k ≫
      G.pullbackGrassmannianHopfIdealLocusHom f k) <|
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (G.isPullback_subschemeMap_grassmannianUniversalIdeal f k).w).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _)
        (((Over.pullback f).obj G).isPullback_grassmannianHopfIdealLocusFamily k).w).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (G.pullbackGrassmannianHopfIdealLocusHom_subschemeι f k).symm).trans
      (Category.assoc _ _ _).symm

/-- `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyMap` lies over
`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusFamilyMap_familyHom :
    G.pullbackGrassmannianHopfIdealLocusFamilyMap f k ≫ G.grassmannianHopfIdealLocusFamilyHom k =
      ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k ≫
        G.pullbackGrassmannianHopfIdealLocusHom f k :=
  IsPullback.lift_snd _ _ _ _

/-- `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyMap` is the restriction of the
comparison of the universal quotient closed subschemes. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusFamilyMap_familyι :
    G.pullbackGrassmannianHopfIdealLocusFamilyMap f k ≫ G.grassmannianHopfIdealLocusFamilyι k =
      ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyι k ≫
        subschemeMap (((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k)
          (G.hom.grassmannianUniversalIdeal k) (G.pullbackGrassmannianPullbackHom f k)
          (le_map_iff_comap_le.2
            (G.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal f k).le) :=
  IsPullback.lift_fst _ _ _ _

/-- **Base change of the universal family over the Hopf-ideal locus.** For a group scheme `G`
affine over `X` and a morphism `f : Y ⟶ X`, the universal family over the Hopf-ideal locus `L'` of
`G ×_X Y` is the base change of the universal family over the Hopf-ideal locus `L` of `G` along
`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom : L' ⟶ L`. -/
theorem isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap :
    IsPullback (G.pullbackGrassmannianHopfIdealLocusFamilyMap f k)
      (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k)
      (G.grassmannianHopfIdealLocusFamilyHom k) (G.pullbackGrassmannianHopfIdealLocusHom f k) := by
  have H := (((Over.pullback f).obj G).isPullback_grassmannianHopfIdealLocusFamily k).paste_horiz
    (G.isPullback_subschemeMap_grassmannianUniversalIdeal f k)
  rw [← pullbackGrassmannianHopfIdealLocusFamilyMap_familyι,
    ← pullbackGrassmannianHopfIdealLocusHom_subschemeι] at H
  exact H.of_right (pullbackGrassmannianHopfIdealLocusFamilyMap_familyHom G f k)
    (G.isPullback_grassmannianHopfIdealLocusFamily k)

end CategoryTheory.Over
