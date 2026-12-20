/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Monad

/-!
# Comparing a reconstruction piece with modules

Let `U : D ⥤ Mod C A` lift a right adjoint to modules over a monoid object `A` in `C`.
Extending the adjunction unit from free generators gives a morphism of monads. If it is
invertible and the underlying right adjoint satisfies Beck's split coequalizer criterion,
`U` is an equivalence. There is no tensor product assumption on `D`.

In relative reconstruction the left adjoint sends `V` to its action on the representing
object of the piece, and the algebra is the image of that object. The construction of this
algebra and the projection formula are inputs.

## Main results

* `CategoryTheory.Adjunction.freeModMonadHom` constructs the comparison of monads.
* `CategoryTheory.Adjunction.isEquivalence_of_splitCoequalizers` applies Beck's criterion.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition VI.10.2, pp. 233–234.
-/

public section

open CategoryTheory MonoidalCategory Functor

open scoped Obj MonoidalLeftAction

namespace CategoryTheory.Adjunction

universe v

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C]
  {A : C} [MonObj A] {F : C ⥤ D} {U : D ⥤ Mod C A}
  (adj : F ⊣ U ⋙ Mod.forget (D := C) A)

/-- The extension of the unit followed by the lifted counit is the free-module counit. -/
private theorem freeModDesc_unit_comp_counit (Y : D) :
    TauCeti.freeModDesc _ (U.obj (F.obj ((U.obj Y).X))) (adj.unit.app ((U.obj Y).X)) ≫
        U.map (adj.counit.app Y) =
      (TauCeti.freeModAdjunction A).counit.app (U.obj Y) :=
  (TauCeti.freeModDesc_comp _ _ _).trans
    ((congrArg (TauCeti.freeModDesc _ (U.obj Y)) (adj.right_triangle_components Y)).trans
      (TauCeti.freeModAdjunction_counit_app _ (U.obj Y)).symm)

/-- Extend the adjunction unit freely to obtain a morphism from the free-module monad. -/
@[expose]
def freeModMonadHom : (TauCeti.freeModAdjunction A).toMonad ⟶ adj.toMonad where
  app X := (TauCeti.freeModDesc _ (U.obj (F.obj X)) (adj.unit.app X)).hom
  naturality X Y f :=
    congrArg Mod.Hom.hom <|
      (TauCeti.freeMod_map_desc _ (U.obj (F.obj Y)) f (adj.unit.app Y)).trans <|
        (congrArg (TauCeti.freeModDesc _ (U.obj (F.obj Y)))
          (adj.unit_naturality f).symm).trans
          (TauCeti.freeModDesc_comp _ (M := U.obj (F.obj X)) (adj.unit.app X)
            (U.map (F.map f))).symm
  app_η X :=
    (congrArg (· ≫ _) (TauCeti.freeModAdjunction_unit_app _ X)).trans
      (TauCeti.freeModι_desc _ (U.obj (F.obj X)) (adj.unit.app X))
  app_μ X := by
    let e (Z : C) := TauCeti.freeModDesc _ (U.obj (F.obj Z)) (adj.unit.app Z)
    -- The counit of the free modules is natural for the morphism of modules `e X`.
    have h : (TauCeti.freeModAdjunction A).counit.app ((TauCeti.freeMod _).obj X) ≫
          e X =
        ((TauCeti.freeMod _).map (e X).hom ≫ e ((U.obj (F.obj X)).X)) ≫
          U.map (adj.counit.app (F.obj X)) :=
      ((TauCeti.freeModAdjunction _).counit.naturality (e X)).symm.trans
        ((congrArg ((TauCeti.freeMod _).map (e X).hom ≫ ·)
          (adj.freeModDesc_unit_comp_counit (F.obj X)).symm).trans (Category.assoc _ _ _).symm)
    exact congrArg Mod.Hom.hom h

/-- Each component acts on the image of the unit by the given module action. -/
theorem freeModMonadHom_app (X : C) :
    adj.freeModMonadHom.app X = A ◁ adj.unit.app X ≫ (U.obj (F.obj X)).mod.smul :=
  TauCeti.freeModDesc_hom _ (U.obj (F.obj X)) (adj.unit.app X)

/-- The lifted comparison agrees with restriction of scalars along the monad morphism. -/
private def modComparisonIso :
    U ⋙ Monad.comparison (TauCeti.freeModAdjunction A) ≅
      Monad.comparison adj ⋙ Monad.algebraFunctorOfMonadHom adj.freeModMonadHom :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl ((U.obj Y).X)) (by
    refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans ((Category.id_comp _).trans ?_)
    exact (congrArg Mod.Hom.hom (adj.freeModDesc_unit_comp_counit Y)).trans
      (Category.comp_id _).symm)) fun f ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A monadic right adjoint with invertible free-module comparison identifies `D` with
the category of modules. -/
theorem isEquivalence_of_freeModMonadHom [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : U.IsEquivalence := by
  have : IsIso adj.freeModMonadHom.toNatTrans := NatIso.isIso_of_isIso_app _
  let e : (TauCeti.freeModAdjunction A).toMonad ≅ adj.toMonad :=
    MonadIso.mk (asIso adj.freeModMonadHom.toNatTrans) adj.freeModMonadHom.app_η
      adj.freeModMonadHom.app_μ
  have : (Monad.algebraFunctorOfMonadHom adj.freeModMonadHom).IsEquivalence :=
    (Monad.algebraEquivOfIsoMonads e.symm).isEquivalence_functor
  have := Functor.isEquivalence_of_iso adj.modComparisonIso.symm
  exact Functor.isEquivalence_of_comp_right U
    (Monad.comparison (TauCeti.freeModAdjunction A))

/-- **Comparison by split coequalizers.** If the underlying functor preserves and reflects
the split coequalizers that the source admits for every split pair, and the projection
formula holds, the lifted functor is an equivalence. -/
theorem isEquivalence_of_splitCoequalizers
    [Monad.HasCoequalizerOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [Monad.PreservesColimitOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [Monad.ReflectsColimitOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : U.IsEquivalence := by
  let : (Monad.comparison adj).IsEquivalence :=
    (Monad.monadicOfHasPreservesReflectsGSplitCoequalizers adj).eqv
  exact adj.isEquivalence_of_freeModMonadHom

end CategoryTheory.Adjunction
