/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
import TauCeti.CategoryTheory.Monoidal.Center.AdjunctionAlgebra
import TauCeti.CategoryTheory.Monoidal.Center.AdjunctionAlgebra.StrongBalancedComparison
import TauCeti.CategoryTheory.Monoidal.Functor.RightMod

/-!
# The strong balanced comparison for the ordinary centre

This file specializes the projective-subquotient descent to the ordinary Drinfeld centre. The
coherent lax lift, its free-image comparison, and preservation by fixed relative tensor products
are parameters, so the example depends only on landed declarations.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The output of the ordinary-centre specialization. Besides the strong monoidal structure, it
records that the lift is the right-module lift of `R` under the reverse braiding and that its
tensorator is the quotient of the original lax tensorator. -/
structure StrongBalancedLift (R : C ⥤ Center C) [R.LaxMonoidal]
    [MonObj (R.obj (𝟙_ C))] [IsCommMonObj (R.obj (𝟙_ C))]
    (L : C ⥤ Mod (Center C) (R.obj (𝟙_ C))) [L.LaxMonoidal] where
  monoidal : L.Monoidal
  monObj_eq : (inferInstance : MonObj (R.obj (𝟙_ C))) =
    Functor.monObjObj (F := R) (𝟙_ C)
  carrierIso : L ⋙ Mod.forget (R.obj (𝟙_ C)) ≅ R
  rightAction (X : C) :
    ((Mod.toRightMod (R.obj (𝟙_ C))).obj (L.obj X)).mod.smul.unmop ≫
        carrierIso.hom.app X =
      (carrierIso.hom.app X ▷ R.obj (𝟙_ C)) ≫ R.rightUnitAction X
  quotientComparison (X Y : C) :
    Mod.tensorπ (L.obj X) (L.obj Y) ≫ (Functor.LaxMonoidal.μ L X Y).hom ≫
        carrierIso.hom.app (X ⊗ Y) =
      (carrierIso.hom.app X ⊗ₘ carrierIso.hom.app Y) ≫
        Functor.LaxMonoidal.μ R X Y

section

variable [Abelian C] [EnoughProjectives C]

/-- The ordinary-centre strong balanced lift. The functor used in the free case is exactly
`Center.forget C`; projective subquotients are not inferred from simple-object dominance. -/
noncomputable def strongBalancedLift
    (R : C ⥤ Center C) [R.LaxMonoidal]
    [MonObj (R.obj (𝟙_ C))] [IsCommMonObj (R.obj (𝟙_ C))]
    (L : C ⥤ Mod (Center C) (R.obj (𝟙_ C))) [L.LaxMonoidal]
    [PreservesColimitsOfShape WalkingParallelPair L]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight Y)]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair
      (StrongBalancedComparison.rightModTensor (L.obj Y))]
    [IsIso (Functor.LaxMonoidal.ε L)]
    (hPI : ∀ P : C, Projective P → Injective P)
    (hDom : ∀ P : C, Projective P →
      ∃ (Z : Center C) (S : C) (i : S ⟶ (forget C).obj Z) (p : S ⟶ P),
        Mono i ∧ Epi p)
    (hFree : ∀ Z Y, IsIso (Functor.LaxMonoidal.μ L ((forget C).obj Z) Y))
    (hMon : (inferInstance : MonObj (R.obj (𝟙_ C))) =
      Functor.monObjObj (F := R) (𝟙_ C))
    (e : L ⋙ Mod.forget (R.obj (𝟙_ C)) ≅ R)
    (hRight : ∀ X,
      ((Mod.toRightMod (R.obj (𝟙_ C))).obj (L.obj X)).mod.smul.unmop ≫ e.hom.app X =
        (e.hom.app X ▷ R.obj (𝟙_ C)) ≫ R.rightUnitAction X)
    (hQuot : ∀ X Y,
      Mod.tensorπ (L.obj X) (L.obj Y) ≫ (Functor.LaxMonoidal.μ L X Y).hom ≫
          e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) ≫ Functor.LaxMonoidal.μ R X Y) :
    StrongBalancedLift R L where
  monoidal := Functor.LaxMonoidal.monoidalOfProjectiveSubquotients
    (forget C) L hPI hDom hFree
  monObj_eq := hMon
  carrierIso := e
  rightAction := hRight
  quotientComparison := hQuot

end

/-- The right action recorded by the specialization is explicitly transport by the inverse
braiding, followed by the left action of the module. -/
theorem strongBalancedLift_rightAction_reverseBraiding
    (R : C ⥤ Center C) [R.LaxMonoidal]
    [MonObj (R.obj (𝟙_ C))] [IsCommMonObj (R.obj (𝟙_ C))]
    (L : C ⥤ Mod (Center C) (R.obj (𝟙_ C))) [L.LaxMonoidal]
    (out : StrongBalancedLift R L) (X : C) :
    ((β_ (R.obj (𝟙_ C)) (L.obj X).X).inv ≫ (L.obj X).mod.smul) ≫
        out.carrierIso.hom.app X =
      (out.carrierIso.hom.app X ▷ R.obj (𝟙_ C)) ≫ R.rightUnitAction X := by
  simpa only [Mod.toRightMod_obj_smul_unmop] using out.rightAction X

/-- Supplying an equivalence with this underlying functor packages the same strong monoidal
structure on its forward functor. -/
@[instance_reducible]
noncomputable def StrongBalancedLift.monoidalEquivalenceFunctor
    {R : C ⥤ Center C} [R.LaxMonoidal]
    [MonObj (R.obj (𝟙_ C))] [IsCommMonObj (R.obj (𝟙_ C))]
    {L : C ⥤ Mod (Center C) (R.obj (𝟙_ C))} [L.LaxMonoidal]
    (out : StrongBalancedLift R L)
    (e : C ≌ Mod (Center C) (R.obj (𝟙_ C))) (h : e.functor = L) :
    e.functor.Monoidal := by
  simpa only [h] using out.monoidal

end CategoryTheory.Center
