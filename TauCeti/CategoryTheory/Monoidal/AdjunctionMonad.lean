/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Monad

/-!
# The monad of a monoidal adjunction with projection formula

Let `F : C ⥤ D` be left adjoint to a lax monoidal functor `G : D ⥤ C` between monoidal categories.
Then `G (𝟙_ D)` is a monoid object of `C`, and it acts on each object `G Y`. The projection formula
says that the natural morphism `G (𝟙_ D) ⊗ X ⟶ G (F X)` is an isomorphism. If it holds, then the
monad `F ⋙ G` is the monad of the free modules over `G (𝟙_ D)`. If `G` is monadic as well, then `D`
is the category of modules over `G (𝟙_ D)` in `C`.

Fargues and Scholze use this argument for the affine morphism from the stack of cocycles to the
classifying stack of the dual group. There `G (𝟙_ D)` is the algebra of functions on the cocycles.

## Main definitions

* `CategoryTheory.Functor.toModUnit`: the functor that sends `Y` to `G Y` with the action of
  `G (𝟙_ D)`.
* `CategoryTheory.Adjunction.freeModMonadHom`: the morphism of monads from the free modules over
  `G (𝟙_ D)` to `F ⋙ G`.

## Main results

* `CategoryTheory.Adjunction.isEquivalence_toModUnit`: if the projection formula holds and `G` is
  monadic, then `Functor.toModUnit G` is an equivalence.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory Functor

open scoped Obj MonoidalLeftAction

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace Functor

variable (G : D ⥤ C) [G.LaxMonoidal]

/-- For a lax monoidal functor `G`, the functor that sends `Y` to the module `G Y` over the monoid
object `G (𝟙_ D)`. The action is the image of the unit action of `𝟙_ D` on `Y`. -/
@[expose, simps]
def toModUnit : D ⥤ Mod C (G.obj (𝟙_ D)) where
  obj Y := { X := G.obj Y, mod := G.modObjObj (𝟙_ D) Y }
  map {Y Z} f :=
    letI := G.modObjObj (𝟙_ D) Y
    letI := G.modObjObj (𝟙_ D) Z
    { hom := G.map f
      isModHom :=
        haveI : IsModHom (𝟙_ D) f := ⟨(leftUnitor_naturality f).symm⟩
        G.modObjObj_isModHom (𝟙_ D) f }

/-- The action of `G (𝟙_ D)` on `G Y` is the lax structure, followed by the left unitor. -/
theorem smul_toModUnit_obj (Y : D) :
    (G.toModUnit.obj Y).mod.smul = LaxMonoidal.μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom :=
  G.modObjObj_smul (𝟙_ D) Y

end Functor

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} [G.LaxMonoidal] (adj : F ⊣ G)

/-- The triangle identity for modules. The extension of the unit `G Y ⟶ G (F (G Y))`, followed by
the image of the counit, is the counit of the free modules at `G Y`. -/
private theorem freeModDesc_unit_comp_counit (Y : D) :
    TauCeti.freeModDesc _ (G.toModUnit.obj (F.obj (G.obj Y))) (adj.unit.app (G.obj Y)) ≫
        G.toModUnit.map (adj.counit.app Y) =
      (TauCeti.freeModAdjunction (G.obj (𝟙_ D))).counit.app (G.toModUnit.obj Y) :=
  (TauCeti.freeModDesc_comp _ _ _).trans
    ((congrArg (TauCeti.freeModDesc _ (G.toModUnit.obj Y)) (adj.right_triangle_components Y)).trans
      (TauCeti.freeModAdjunction_counit_app _ (G.toModUnit.obj Y)).symm)

/-- The morphism of monads from the free modules over `G (𝟙_ D)` to the monad of the adjunction
`F ⊣ G`. On `X` it is the extension of the unit `X ⟶ G (F X)` to a morphism of modules from the free
module `G (𝟙_ D) ⊗ X`. The projection formula says that it is an isomorphism. -/
@[expose]
def freeModMonadHom : (TauCeti.freeModAdjunction (G.obj (𝟙_ D))).toMonad ⟶ adj.toMonad where
  app X := (TauCeti.freeModDesc _ (G.toModUnit.obj (F.obj X)) (adj.unit.app X)).hom
  naturality X Y f :=
    congrArg Mod.Hom.hom <|
      (TauCeti.freeMod_map_desc _ (G.toModUnit.obj (F.obj Y)) f (adj.unit.app Y)).trans <|
        (congrArg (TauCeti.freeModDesc _ (G.toModUnit.obj (F.obj Y)))
          (adj.unit_naturality f).symm).trans
          (TauCeti.freeModDesc_comp _ (M := G.toModUnit.obj (F.obj X)) (adj.unit.app X)
            (G.toModUnit.map (F.map f))).symm
  app_η X :=
    (congrArg (· ≫ _) (TauCeti.freeModAdjunction_unit_app _ X)).trans
      (TauCeti.freeModι_desc _ (G.toModUnit.obj (F.obj X)) (adj.unit.app X))
  app_μ X := by
    let e (Z : C) := TauCeti.freeModDesc _ (G.toModUnit.obj (F.obj Z)) (adj.unit.app Z)
    -- The counit of the free modules is natural for the morphism of modules `e X`.
    have h : (TauCeti.freeModAdjunction (G.obj (𝟙_ D))).counit.app ((TauCeti.freeMod _).obj X) ≫
          e X =
        ((TauCeti.freeMod _).map (e X).hom ≫ e (G.obj (F.obj X))) ≫
          G.toModUnit.map (adj.counit.app (F.obj X)) :=
      ((TauCeti.freeModAdjunction _).counit.naturality (e X)).symm.trans
        ((congrArg ((TauCeti.freeMod _).map (e X).hom ≫ ·)
          (adj.freeModDesc_unit_comp_counit (F.obj X)).symm).trans (Category.assoc _ _ _).symm)
    exact congrArg Mod.Hom.hom h

/-- On `X`, the morphism of monads is the unit of the adjunction, followed by the action of
`G (𝟙_ D)` on `G (F X)`. -/
theorem freeModMonadHom_app (X : C) :
    adj.freeModMonadHom.app X =
      G.obj (𝟙_ D) ◁ adj.unit.app X ≫ LaxMonoidal.μ G (𝟙_ D) (F.obj X) ≫ G.map (λ_ (F.obj X)).hom :=
  (TauCeti.freeModDesc_hom _ (G.toModUnit.obj (F.obj X)) (adj.unit.app X)).trans
    (congrArg (_ ≫ ·) (G.smul_toModUnit_obj (F.obj X)))

/-- The functor `Functor.toModUnit G`, followed by the comparison functor of the free modules, is
the comparison functor of `F ⊣ G`, followed by the restriction along the morphism of monads. -/
private def toModUnitCompComparisonIso :
    G.toModUnit ⋙ Monad.comparison (TauCeti.freeModAdjunction (G.obj (𝟙_ D))) ≅
      Monad.comparison adj ⋙ Monad.algebraFunctorOfMonadHom adj.freeModMonadHom :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl (G.obj Y)) (by
    refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans ((Category.id_comp _).trans ?_)
    exact (congrArg Mod.Hom.hom (adj.freeModDesc_unit_comp_counit Y)).trans
      (Category.comp_id _).symm)) fun f ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Modules over the image of the tensor unit.** Let `F ⊣ G` be an adjunction between monoidal
categories with `G` lax monoidal. If the projection formula holds and `G` is monadic, then
`Functor.toModUnit G` is an equivalence from `D` to the modules over `G (𝟙_ D)`. -/
theorem isEquivalence_toModUnit [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : G.toModUnit.IsEquivalence := by
  have : IsIso adj.freeModMonadHom.toNatTrans := NatIso.isIso_of_isIso_app _
  let e : (TauCeti.freeModAdjunction (G.obj (𝟙_ D))).toMonad ≅ adj.toMonad :=
    MonadIso.mk (asIso adj.freeModMonadHom.toNatTrans) adj.freeModMonadHom.app_η
      adj.freeModMonadHom.app_μ
  have : (Monad.algebraFunctorOfMonadHom adj.freeModMonadHom).IsEquivalence :=
    (Monad.algebraEquivOfIsoMonads e.symm).isEquivalence_functor
  have := Functor.isEquivalence_of_iso adj.toModUnitCompComparisonIso.symm
  exact Functor.isEquivalence_of_comp_right G.toModUnit
    (Monad.comparison (TauCeti.freeModAdjunction (G.obj (𝟙_ D))))

end Adjunction

end CategoryTheory
