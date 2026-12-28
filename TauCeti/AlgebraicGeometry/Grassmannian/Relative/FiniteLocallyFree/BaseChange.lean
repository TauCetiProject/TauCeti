/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.GroupScheme.BaseChange

/-!
# Base change of the universal family over the Hopf-ideal locus

For a group scheme `G` affine over `X` and a morphism `f : Y ⟶ X`, let `L` and `L'` be the
closed subschemes of Hopf ideals of the relative Grassmannians of `G` and of `G ×_X Y`
(`CategoryTheory.Over.grassmannianHopfIdealLocus`), and `Z ⟶ L`, `Z' ⟶ L'` the universal families
over them (`CategoryTheory.Over.grassmannianHopfIdealLocusFamily`). This file proves that `Z'` is
the base change of `Z` along the comparison `L' ⟶ L`
(`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`), which itself exhibits `L'` as the
base change of `L` along `f`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`).

The family `Z` is the base change to `L` of the universal quotient closed subscheme of
`G(k, π_* 𝒪_G) ×_X G`, and the universal quotient closed subscheme of the base change is the base
change of that of `G` along the comparison of Grassmannians
(`CategoryTheory.Over.isPullback_pullbackGrassmannianUniversalIdealMap`); the statement follows
by pasting the two cartesian squares.

## Main definitions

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

/-- The comparison `Z' ⟶ Z` of the universal families over the Hopf-ideal loci of `G ×_X Y` and of
`G`, lying over `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`. -/
noncomputable def pullbackGrassmannianHopfIdealLocusFamilyMap :
    ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamily k ⟶
      G.grassmannianHopfIdealLocusFamily k :=
  (G.isPullback_grassmannianHopfIdealLocusFamily k).lift
    (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyι k ≫
      G.pullbackGrassmannianUniversalIdealMap f k)
    (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k ≫
      G.pullbackGrassmannianHopfIdealLocusHom f k) <| by
    rw [Category.assoc, (G.isPullback_pullbackGrassmannianUniversalIdealMap f k).w,
      ← Category.assoc, (((Over.pullback f).obj G).isPullback_grassmannianHopfIdealLocusFamily k).w,
      Category.assoc, Category.assoc, pullbackGrassmannianHopfIdealLocusHom_subschemeι]

/-- `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyMap` lies over
`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusFamilyMap_grassmannianHopfIdealLocusFamilyHom :
    G.pullbackGrassmannianHopfIdealLocusFamilyMap f k ≫ G.grassmannianHopfIdealLocusFamilyHom k =
      ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k ≫
        G.pullbackGrassmannianHopfIdealLocusHom f k :=
  IsPullback.lift_snd _ _ _ _

/-- `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyMap` is the restriction of the
comparison of the universal quotient closed subschemes,
`CategoryTheory.Over.pullbackGrassmannianUniversalIdealMap`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusFamilyMap_grassmannianHopfIdealLocusFamilyι :
    G.pullbackGrassmannianHopfIdealLocusFamilyMap f k ≫ G.grassmannianHopfIdealLocusFamilyι k =
      ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyι k ≫
        G.pullbackGrassmannianUniversalIdealMap f k :=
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
    (G.isPullback_pullbackGrassmannianUniversalIdealMap f k)
  rw [← pullbackGrassmannianHopfIdealLocusFamilyMap_grassmannianHopfIdealLocusFamilyι,
    ← pullbackGrassmannianHopfIdealLocusHom_subschemeι] at H
  exact H.of_right
    (pullbackGrassmannianHopfIdealLocusFamilyMap_grassmannianHopfIdealLocusFamilyHom G f k)
    (G.isPullback_grassmannianHopfIdealLocusFamily k)

end CategoryTheory.Over
