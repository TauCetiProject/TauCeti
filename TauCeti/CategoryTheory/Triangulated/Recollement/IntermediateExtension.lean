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
identify their restrictions with the original object. The restricted comparison is the identity
under these isomorphisms.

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

/-- The canonical transformation of the open adjoint triple, restricted to the open
heart and followed by zeroth cohomology in the glued t-structure. -/
noncomputable def standardToCostandard :
    r.jL.heartFunctor tU (r.gluedTStructure tZ tU) ⟶
      r.jR.heartFunctor tU (r.gluedTStructure tZ tU) :=
  Functor.whiskerLeft tU.heart.ι
    (Functor.whiskerRight r.adjJ.leftToRight (r.gluedTStructure tZ tU).homologyZero)

variable (A : tU.heart.FullSubcategory)

/-- The comparison at an open heart object is zeroth cohomology of the canonical map.
This is an expansion into the ambient category, so it is not a simp rule. -/
theorem standardToCostandard_def :
    (r.standardToCostandard tZ tU).app A =
      (r.gluedTStructure tZ tU).homologyZero.map (r.adjJ.leftToRight.app A.obj) :=
  (rfl)

/-- Restriction of the standard object to the open heart. -/
noncomputable def standardRestriction :
    (j.heartFunctor (r.gluedTStructure tZ tU) tU).obj
      ((r.jL.heartFunctor tU (r.gluedTStructure tZ tU)).obj A) ≅ A :=
  letI := r.adjJ.adj₁.leftAdjointCommShift ℤ
  haveI := r.adjJ.adj₁.commShift_of_rightAdjoint ℤ
  (r.jL.heartFunctorCompIsoOfRightTExact j tU (r.gluedTStructure tZ tU) tU).symm.app A ≪≫
    (tU.homologyZero.mapIso (asIso (r.adjJ.adj₁.unit.app A.obj))).symm ≪≫
    tU.heartιCompHomologyZeroIso.app A

/-- Restriction of the costandard object to the open heart. -/
noncomputable def costandardRestriction :
    (j.heartFunctor (r.gluedTStructure tZ tU) tU).obj
      ((r.jR.heartFunctor tU (r.gluedTStructure tZ tU)).obj A) ≅ A :=
  letI := r.adjJ.adj₂.rightAdjointCommShift ℤ
  haveI := r.adjJ.adj₂.commShift_of_leftAdjoint ℤ
  (r.jR.heartFunctorCompIsoOfLeftTExact j tU (r.gluedTStructure tZ tU) tU).app A ≪≫
    tU.homologyZero.mapIso (asIso (r.adjJ.adj₂.counit.app A.obj)) ≪≫
    tU.heartιCompHomologyZeroIso.app A

/-- The inverse standard restriction uses the unit of the left adjunction.
Use this expansion explicitly to preserve the restriction isomorphism in simp normal forms. -/
theorem standardRestriction_inv :
    haveI := r.adjJ.adj₁.isLE_obj_of_leftTExact tU (r.gluedTStructure tZ tU) A.obj 0
    (r.standardRestriction tZ tU A).inv =
      ((tU.heartιCompHomologyZeroIso.app A).inv ≫
        tU.homologyZero.map (r.adjJ.adj₁.unit.app A.obj)) ≫
        tU.homologyZero.map (j.map ((r.gluedTStructure tZ tU).toHomologyZero (r.jL.obj A.obj))) :=
  letI := r.adjJ.adj₁.leftAdjointCommShift ℤ
  haveI := r.adjJ.adj₁.commShift_of_rightAdjoint ℤ
  haveI := r.adjJ.adj₁.isTriangulated_leftAdjoint
  congrArg (((tU.heartιCompHomologyZeroIso.app A).inv ≫
    tU.homologyZero.map (r.adjJ.adj₁.unit.app A.obj)) ≫ ·)
    (r.jL.heartFunctorCompIsoOfRightTExact_hom_app j tU (r.gluedTStructure tZ tU) tU A)

/-- The costandard restriction uses the counit of the right adjunction.
Use this expansion explicitly so that simp can first reduce the restricted comparison. -/
theorem costandardRestriction_hom :
    haveI := r.adjJ.adj₂.isGE_obj_of_rightTExact (r.gluedTStructure tZ tU) tU A.obj 0
    (r.costandardRestriction tZ tU A).hom =
      tU.homologyZero.map (j.map ((r.gluedTStructure tZ tU).fromHomologyZero (r.jR.obj A.obj))) ≫
        tU.homologyZero.map (r.adjJ.adj₂.counit.app A.obj) ≫
        (tU.heartιCompHomologyZeroIso.app A).hom :=
  letI := r.adjJ.adj₂.rightAdjointCommShift ℤ
  haveI := r.adjJ.adj₂.commShift_of_leftAdjoint ℤ
  haveI := r.adjJ.adj₂.isTriangulated_rightAdjoint
  congrArg (· ≫ tU.homologyZero.map (r.adjJ.adj₂.counit.app A.obj) ≫
    (tU.heartιCompHomologyZeroIso.app A).hom)
    (r.jR.heartFunctorCompIsoOfLeftTExact_hom_app j tU (r.gluedTStructure tZ tU) tU A)

/-- Under the standard and costandard restriction isomorphisms the comparison
restricts to the identity on the open heart. We write the map of the open heart functor
in its simp normal form. -/
@[reassoc (attr := simp)]
theorem heartFunctor_map_standardToCostandard_costandardRestriction_hom :
    tU.homologyZero.map (j.map ((r.standardToCostandard tZ tU).app A).hom) ≫
      (r.costandardRestriction tZ tU A).hom = (r.standardRestriction tZ tU A).hom := by
  let t := r.gluedTStructure tZ tU
  let f := r.adjJ.leftToRight.app A.obj
  have := r.adjJ.adj₁.isLE_obj_of_leftTExact tU t A.obj 0
  have := r.adjJ.adj₂.isGE_obj_of_rightTExact t tU A.obj 0
  have hf : t.toHomologyZero (r.jL.obj A.obj) ≫ (t.homologyZero.map f).hom ≫
      t.fromHomologyZero (r.jR.obj A.obj) = f := by
    rw [← cancel_epi ((t.truncLEι 0).app (r.jL.obj A.obj))]
    have h : (t.truncLE 0).map f ≫ (t.truncLEι 0).app (r.jR.obj A.obj) =
        (t.truncLEι 0).app (r.jL.obj A.obj) ≫ f := (t.truncLEι 0).naturality f
    have hπ : (t.truncLE 0).map f ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj (r.jR.obj A.obj)) =
        (t.truncGEπ 0).app ((t.truncLE 0).obj (r.jL.obj A.obj)) ≫
          (t.truncGE 0).map ((t.truncLE 0).map f) :=
      (t.truncGEπ 0).naturality ((t.truncLE 0).map f)
    refine (t.truncLEι_app_toHomologyZero_assoc (r.jL.obj A.obj)
      ((t.homologyZero.map f).hom ≫ t.fromHomologyZero (r.jR.obj A.obj))).trans ?_
    refine Eq.trans ?_ h
    simp only [t.homologyZero_map_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, TStructure.truncGELE, Functor.comp_map, ← reassoc_of% hπ]
    exact congrArg ((t.truncLE 0).map f ≫ ·) (t.truncGEπ_app_fromHomologyZero (r.jR.obj A.obj))
  let η : A.obj ⟶ j.obj (r.jL.obj A.obj) := r.adjJ.adj₁.unit.app A.obj
  let ε : j.obj (r.jR.obj A.obj) ⟶ A.obj := r.adjJ.adj₂.counit.app A.obj
  have hj : η ≫ j.map f ≫ ε = 𝟙 A.obj := by
    have : IsIso η := inferInstanceAs (IsIso (r.adjJ.adj₁.unit.app A.obj))
    have hε : j.map (r.jR.map η) ≫ r.adjJ.adj₂.counit.app (j.obj (r.jL.obj A.obj)) =
        ε ≫ η := r.adjJ.adj₂.counit_naturality η
    have hη : f ≫ r.jR.map η = r.adjJ.adj₂.unit.app (r.jL.obj A.obj) :=
      r.adjJ.leftToRight_app_map_adj₁_unit_app A.obj
    rw [← cancel_mono η, Category.id_comp, Category.assoc, Category.assoc, ← hε,
      ← j.map_comp_assoc, hη, r.adjJ.adj₂.left_triangle_components, Category.comp_id]
  rw [← cancel_epi (r.standardRestriction tZ tU A).inv, Iso.inv_hom_id,
    standardRestriction_inv, costandardRestriction_hom, standardToCostandard_def]
  let e := tU.heartιCompHomologyZeroIso.app A
  have he : e.inv ≫ tU.homologyZero.map (η ≫ j.map f ≫ ε) ≫ e.hom = 𝟙 A := by
    have hid : tU.homologyZero.map (η ≫ j.map f ≫ ε) = 𝟙 (tU.homologyZero.obj A.obj) :=
      (congrArg (fun g : A.obj ⟶ A.obj ↦ tU.homologyZero.map g) hj).trans
        (tU.homologyZero.map_id A.obj)
    exact (congrArg (fun g ↦ e.inv ≫ g ≫ e.hom) hid).trans
      ((congrArg (e.inv ≫ ·) (Category.id_comp e.hom)).trans e.inv_hom_id)
  rw [← hf] at he
  simp only [Functor.map_comp, Category.assoc] at he
  simp only [Category.assoc]
  exact he

end TauCeti.CategoryTheory.Recollement
