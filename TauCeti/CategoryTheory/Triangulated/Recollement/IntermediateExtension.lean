/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Recollement.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Functor

/-!
# Standard and costandard objects in a glued heart

For a triangulated recollement and t-structures on the two outer categories,
`standardToCostandard` compares the zeroth cohomology of the two extensions of an open
heart object. The isomorphisms `standardRestriction` and `costandardRestriction`
identify their restrictions with the original object. Here the two adjoints of the
open restriction are triangulated for the comparison of both restrictions.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100
  (1982), §1.4.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  VI.7.5 and VI.7.9.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace TauCeti.CategoryTheory.Recollement

variable {Z D U : Type*} [Category* Z] [Category* D] [Category* U]
  [Preadditive Z] [Preadditive D] [Preadditive U]
  [HasZeroObject Z] [HasZeroObject D] [HasZeroObject U]
  [HasShift Z ℤ] [HasShift D ℤ] [HasShift U ℤ]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor U n).Additive]
  [Pretriangulated Z] [Pretriangulated D] [Pretriangulated U]
  {i : Z ⥤ D} {j : D ⥤ U} (r : Recollement i j)
  [i.CommShift ℤ] [i.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated]
  [IsTriangulated D] (tZ : TStructure Z) (tU : TStructure U)

/-- The map from the standard to the costandard object for the glued t-structure.
It is zeroth cohomology of the transpose of the inverse counit of `j ⊣ jR`. -/
noncomputable def standardToCostandard (A : tU.heart.FullSubcategory) :
    (r.jL.heartFunctor tU (r.gluedTStructure tZ tU)).obj A ⟶
      (r.jR.heartFunctor tU (r.gluedTStructure tZ tU)).obj A :=
  (r.gluedTStructure tZ tU).homologyZero.map
    ((r.adjJ.adj₁.homEquiv _ _).symm (inv (r.adjJ.adj₂.counit.app A.obj)))

/-- The comparison is natural in the open heart object. -/
@[reassoc]
theorem standardToCostandard_naturality {A B : tU.heart.FullSubcategory} (f : A ⟶ B) :
    (r.jL.heartFunctor tU (r.gluedTStructure tZ tU)).map f ≫
      r.standardToCostandard tZ tU B =
    r.standardToCostandard tZ tU A ≫
      (r.jR.heartFunctor tU (r.gluedTStructure tZ tU)).map f := by
  simp only [standardToCostandard, Functor.heartFunctor, Functor.comp_map, ← Functor.map_comp]
  rw [← r.adjJ.adj₁.homEquiv_naturality_left_symm,
    ← r.adjJ.adj₁.homEquiv_naturality_right_symm]
  congr 2
  have h : j.map (r.jR.map (tU.heart.ι.map f)) ≫ r.adjJ.adj₂.counit.app B.obj =
      r.adjJ.adj₂.counit.app A.obj ≫ tU.heart.ι.map f :=
    -- The heart inclusion takes an object to its underlying object and the identity
    -- functor acts by the identity. The direct application lets Lean reduce both.
    r.adjJ.adj₂.counit.naturality (tU.heart.ι.map f)
  rw [← cancel_mono (r.adjJ.adj₂.counit.app B.obj), Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  rw [Category.assoc, h, IsIso.inv_hom_id_assoc]

/-- Restriction of the standard object along the open functor, when `jL` is triangulated. -/
noncomputable def standardRestriction [r.jL.CommShift ℤ] [r.jL.IsTriangulated]
    (A : tU.heart.FullSubcategory) :
    (j.heartFunctor (r.gluedTStructure tZ tU) tU).obj
      ((r.jL.heartFunctor tU (r.gluedTStructure tZ tU)).obj A) ≅ A :=
  (r.jL.heartFunctorCompIsoOfRightTExact j tU (r.gluedTStructure tZ tU) tU).symm.app A ≪≫
    (tU.homologyZero.mapIso (asIso (r.adjJ.adj₁.unit.app A.obj))).symm ≪≫
    tU.heartιCompHomologyZeroIso.app A

/-- Restriction of the costandard object along the open functor, when `jR` is triangulated. -/
noncomputable def costandardRestriction [r.jR.CommShift ℤ] [r.jR.IsTriangulated]
    (A : tU.heart.FullSubcategory) :
    (j.heartFunctor (r.gluedTStructure tZ tU) tU).obj
      ((r.jR.heartFunctor tU (r.gluedTStructure tZ tU)).obj A) ≅ A :=
  (r.jR.heartFunctorCompIsoOfLeftTExact j tU (r.gluedTStructure tZ tU) tU).app A ≪≫
    tU.homologyZero.mapIso (asIso (r.adjJ.adj₂.counit.app A.obj)) ≪≫
    tU.heartιCompHomologyZeroIso.app A

end TauCeti.CategoryTheory.Recollement
