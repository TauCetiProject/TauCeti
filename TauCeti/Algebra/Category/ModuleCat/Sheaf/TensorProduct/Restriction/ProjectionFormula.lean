/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import TauCeti.CategoryTheory.Monoidal.Closed.ProjectionFormula

/-!
# Projection formula for restriction to a slice

For sheaves of modules over a sheaf of commutative rings, let `F` denote restriction
to a slice. Given `L ⊣ F`, the projection formula with the restricted factor on the
right follows by braiding the two factors. The transpose identifies the comparison
with the one induced by the unit of the adjunction.

## Main results

* `SheafOfModules.overProjectionIso` identifies `L (A ⊗ F B)` with `L A ⊗ B`
  naturally in `B`.
* `SheafOfModules.homEquiv_overProjectionIso_hom_app` computes its transpose.
* `SheafOfModules.overIhomLeftAdjointIso` identifies internal Hom out of `L A`
  using a right adjoint of restriction.

These are ordinary sheaf comparisons. The adjunctions are inputs.

## References

* P. Scholze, *Étale cohomology of diamonds* (2017), proof of Proposition 23.3.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

universe u

noncomputable section

namespace SheafOfModules

open TauCeti.SheafOfModules (ringCatSheaf monoidalCategory monoidalClosed symmetricCategory)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) (X : C)

/-- The tensor product of module sheaves over the restricted ring sheaf. -/
local instance overProjectionMonoidalCategory : MonoidalCategory
    (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  monoidalCategory (R.over X)

/-- The symmetry of the tensor product of module sheaves on the slice. -/
local instance overProjectionSymmetricCategory : SymmetricCategory
    (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  symmetricCategory (R.over X)

/-- The closed structure for the tensor product of module sheaves on the slice. -/
local instance overProjectionMonoidalClosed : MonoidalClosed
    (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  monoidalClosed (R.over X)

local instance (M : SheafOfModules.{u} (ringCatSheaf R)) :
    IsIso ((overFunctor (ringCatSheaf R) X).ihomComparison M) := by
  rw [← overIhomComparison_def]
  exact isIso_overIhomComparison R X M

variable {L : SheafOfModules.{u} ((ringCatSheaf R).over X) ⥤
    SheafOfModules.{u} (ringCatSheaf R)}
  (a : L ⊣ overFunctor (ringCatSheaf R) X) (A : SheafOfModules.{u} ((ringCatSheaf R).over X))
  (B : SheafOfModules.{u} (ringCatSheaf R))

/-- The projection formula for a left adjoint to restriction, with the restricted factor
on the right. -/
def overProjectionIso :
    overFunctor (ringCatSheaf R) X ⋙ tensorLeft A ⋙ L ≅ tensorLeft (L.obj A) :=
  NatIso.ofComponents (fun B ↦
    L.mapIso (β_ ((overFunctor (ringCatSheaf R) X).obj B) A).symm ≪≫ (a.projectionIso B).app A ≪≫
      β_ B (L.obj A)) fun {B B'} f ↦ by
    change L.map (A ◁ (overFunctor (ringCatSheaf R) X).map f) ≫
        L.map (β_ ((overFunctor (ringCatSheaf R) X).obj B') A).inv ≫
        (a.projectionIso B').hom.app A ≫ (β_ B' (L.obj A)).hom =
      (L.map (β_ ((overFunctor (ringCatSheaf R) X).obj B) A).inv ≫ (a.projectionIso B).hom.app A ≫
        (β_ B (L.obj A)).hom) ≫ L.obj A ◁ f
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, braiding_inv_naturality_right, Functor.map_comp,
      Category.assoc, a.projectionIso_hom_naturality_left_assoc, braiding_naturality_left]

/-- The forward map braids before and after the left-factor projection formula. -/
theorem overProjectionIso_hom_app :
    (overProjectionIso R X a A).hom.app B =
      L.map (β_ ((overFunctor (ringCatSheaf R) X).obj B) A).inv ≫ (a.projectionIso B).hom.app A ≫
        (β_ B (L.obj A)).hom :=
  (rfl)

/-- The inverse uses the inverse projection formula between the two braidings. -/
theorem overProjectionIso_inv_app :
    (overProjectionIso R X a A).inv.app B =
      (β_ B (L.obj A)).inv ≫ (a.projectionIso B).inv.app A ≫
        L.map (β_ ((overFunctor (ringCatSheaf R) X).obj B) A).hom :=
  (rfl)

/-- The transpose is the unit on the slice factor followed by the tensor comparison
of restriction. -/
theorem homEquiv_overProjectionIso_hom_app :
    a.homEquiv (A ⊗ (overFunctor (ringCatSheaf R) X).obj B) (L.obj A ⊗ B)
      ((overProjectionIso R X a A).hom.app B) =
      (a.unit.app A ▷ (overFunctor (ringCatSheaf R) X).obj B) ≫
        Functor.LaxMonoidal.μ (overFunctor (ringCatSheaf R) X) (L.obj A) B := by
  rw [overProjectionIso_hom_app, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  dsimp only [Functor.comp_obj, curriedTensor_obj_obj]
  rw [a.homEquiv_projectionIso_hom_app]
  simp only [Category.assoc]
  rw [Functor.LaxBraided.braided, Iso.inv_comp_eq]
  exact braiding_naturality_right_assoc ((overFunctor (ringCatSheaf R) X).obj B)
    (a.unit.app A) (Functor.LaxMonoidal.μ (overFunctor (ringCatSheaf R) X) (L.obj A) B)

/-- The unit on the tensor product followed by the restriction of the projection map
agrees with the unit on the slice factor followed by the tensor comparison. -/
theorem unit_app_comp_map_overProjectionIso_hom_app :
    a.unit.app (A ⊗ (overFunctor (ringCatSheaf R) X).obj B) ≫
      (overFunctor (ringCatSheaf R) X).map ((overProjectionIso R X a A).hom.app B) =
      (a.unit.app A ▷ (overFunctor (ringCatSheaf R) X).obj B) ≫
        Functor.LaxMonoidal.μ (overFunctor (ringCatSheaf R) X) (L.obj A) B := by
  exact (a.homEquiv_unit _ _ _).symm.trans (homEquiv_overProjectionIso_hom_app R X a A B)

variable {G : SheafOfModules.{u} ((ringCatSheaf R).over X) ⥤
    SheafOfModules.{u} (ringCatSheaf R)} (b : (overFunctor (ringCatSheaf R) X) ⊣ G)

/-- The internal Hom formula obtained by taking right adjoints of the projection formula. -/
def overIhomLeftAdjointIso : ihom (L.obj A) ≅ overFunctor (ringCatSheaf R) X ⋙ ihom A ⋙ G :=
  ihomLeftAdjointObjEquiv b a A (overProjectionIso R X a A)

/-- The forward internal Hom comparison is the mate of the projection map. -/
theorem overIhomLeftAdjointIso_hom_app :
    (overIhomLeftAdjointIso R X a A b).hom.app B =
      (conjugateEquiv (ihom.adjunction (L.obj A))
        (b.comp ((ihom.adjunction A).comp a)) (overProjectionIso R X a A).hom).app B := by
  exact congr_app
    (ihomLeftAdjointObjEquiv_apply_hom b a A (overProjectionIso R X a A)) B

/-- The inverse internal Hom comparison is the inverse mate. -/
theorem overIhomLeftAdjointIso_inv_app :
    (overIhomLeftAdjointIso R X a A b).inv.app B =
      (conjugateEquiv (b.comp ((ihom.adjunction A).comp a))
        (ihom.adjunction (L.obj A)) (overProjectionIso R X a A).inv).app B := by
  exact congr_app
    (ihomLeftAdjointObjEquiv_apply_inv b a A (overProjectionIso R X a A)) B

/-- Evaluating the internal Hom comparison after the two counits recovers evaluation
after the projection map. -/
theorem overIhomLeftAdjointIso_hom_app_comp_counit :
    L.map (A ◁ (overFunctor (ringCatSheaf R) X).map
        ((overIhomLeftAdjointIso R X a A b).hom.app B)) ≫
        L.map (A ◁ b.counit.app ((ihom A).obj ((overFunctor (ringCatSheaf R) X).obj B))) ≫
          L.map ((ihom.ev A).app ((overFunctor (ringCatSheaf R) X).obj B)) ≫ a.counit.app B =
      (overProjectionIso R X a A).hom.app ((ihom (L.obj A)).obj B) ≫
        (ihom.ev (L.obj A)).app B :=
  ihomLeftAdjointObjEquiv_hom_app_comp_counit b a A (overProjectionIso R X a A) B

end SheafOfModules

end
