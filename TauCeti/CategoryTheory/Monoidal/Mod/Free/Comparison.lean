/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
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
* `CategoryTheory.Adjunction.isEquivalence_of_GSplitCoequalizers` applies Beck's criterion.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition VI.10.2, pp. 233–234.
-/

public section

open CategoryTheory MonoidalCategory Functor

open scoped Obj MonoidalLeftAction

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃

section

variable {C D E : Type*} [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {L : C ⥤ E} {R : E ⥤ C} {F : C ⥤ D} {U : D ⥤ E} (adj : F ⊣ U ⋙ R) (b : L ⊣ R)

private theorem transpose_unit_comp_counit (Y : D) :
    (b.homEquiv _ _).symm (adj.unit.app (R.obj (U.obj Y))) ≫ U.map (adj.counit.app Y) =
      b.counit.app (U.obj Y) := by
  rw [← b.homEquiv_naturality_right_symm]
  change (b.homEquiv _ _).symm (adj.unit.app _ ≫ (U ⋙ R).map (adj.counit.app Y)) = _
  rw [adj.right_triangle_components]
  simp [homEquiv_counit]

/-- Transposing the unit of a lifted right adjoint gives a morphism of monads. -/
def liftedMonadHom : b.toMonad ⟶ adj.toMonad where
  app X := R.map ((b.homEquiv X (U.obj (F.obj X))).symm (adj.unit.app X))
  naturality X Y f := by
    change R.map (L.map f) ≫ R.map _ = R.map _ ≫ R.map (U.map (F.map f))
    rw [← R.map_comp, ← R.map_comp, ← b.homEquiv_naturality_left_symm,
      ← b.homEquiv_naturality_right_symm]
    exact congrArg (fun g ↦ R.map ((b.homEquiv X (U.obj (F.obj Y))).symm g))
      (adj.unit_naturality f).symm
  app_η X := by
    exact (b.homEquiv_unit ..).symm.trans ((b.homEquiv X _).apply_symm_apply _)
  app_μ X := by
    let e (Z : C) := (b.homEquiv Z (U.obj (F.obj Z))).symm (adj.unit.app Z)
    have h : b.counit.app (L.obj X) ≫ e X =
        (L.map (R.map (e X)) ≫ e (R.obj (U.obj (F.obj X)))) ≫
          U.map (adj.counit.app (F.obj X)) :=
      (b.counit.naturality (e X)).symm.trans
        ((congrArg (L.map (R.map (e X)) ≫ ·)
          (adj.transpose_unit_comp_counit b (F.obj X)).symm).trans (Category.assoc _ _ _).symm)
    exact (R.map_comp _ _).symm.trans ((congrArg R.map h).trans
      ((R.map_comp _ _).trans (congrArg (· ≫ _) (R.map_comp _ _))))

@[simp]
theorem liftedMonadHom_app (X : C) :
    (adj.liftedMonadHom b).app X =
      R.map ((b.homEquiv X (U.obj (F.obj X))).symm (adj.unit.app X)) :=
  (rfl)

/-- Comparison after lifting agrees with restriction along the induced monad morphism. -/
def liftedComparisonIso :
    U ⋙ Monad.comparison b ≅
      Monad.comparison adj ⋙ Monad.algebraFunctorOfMonadHom (adj.liftedMonadHom b) :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl (R.obj (U.obj Y))) (by
    refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans ((Category.id_comp _).trans ?_)
    exact (R.map_comp _ _).symm.trans ((congrArg R.map (adj.transpose_unit_comp_counit b Y)).trans
      (Category.comp_id _).symm))) fun f ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A lift between two monadic right adjoints is an equivalence if it induces an
isomorphism of monads. -/
theorem isEquivalence_of_liftedMonadHom [(Monad.comparison adj).IsEquivalence]
    [(Monad.comparison b).IsEquivalence] [∀ X, IsIso ((adj.liftedMonadHom b).app X)] :
    U.IsEquivalence := by
  let m := adj.liftedMonadHom b
  have : IsIso m.toNatTrans := NatIso.isIso_of_isIso_app _
  let e : b.toMonad ≅ adj.toMonad :=
    MonadIso.mk (asIso m.toNatTrans) m.app_η m.app_μ
  have : (Monad.algebraFunctorOfMonadHom m).IsEquivalence :=
    (Monad.algebraEquivOfIsoMonads e.symm).isEquivalence_functor
  have := Functor.isEquivalence_of_iso (adj.liftedComparisonIso b).symm
  exact Functor.isEquivalence_of_comp_right U (Monad.comparison b)

end

section

variable {C D : Type*} [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C]
  {A : C} [MonObj A] {F : C ⥤ D} {U : D ⥤ Mod C A}
  (adj : F ⊣ U ⋙ Mod.forget (D := C) A)

/-- Extend the adjunction unit freely to obtain a morphism from the free-module monad. -/
def freeModMonadHom : (TauCeti.freeModAdjunction A).toMonad ⟶ adj.toMonad :=
  adj.liftedMonadHom (TauCeti.freeModAdjunction A)

/-- Each component acts on the image of the unit by the given module action. -/
@[simp]
theorem freeModMonadHom_app (X : C) :
    adj.freeModMonadHom.app X = A ◁ adj.unit.app X ≫ (U.obj (F.obj X)).mod.smul := by
  rw [freeModMonadHom, liftedMonadHom_app, TauCeti.freeModAdjunction_homEquiv]
  exact (congrArg Mod.Hom.hom
    (TauCeti.freeModHomEquiv_symm_apply A X (U.obj (F.obj X)) (adj.unit.app X))).trans
      (TauCeti.freeModDesc_hom _ (U.obj (F.obj X)) (adj.unit.app X))

/-- A monadic right adjoint with invertible free-module comparison identifies `D` with
the category of modules. -/
theorem isEquivalence_of_freeModMonadHom [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : U.IsEquivalence := by
  unfold freeModMonadHom at *
  exact adj.isEquivalence_of_liftedMonadHom (TauCeti.freeModAdjunction A)

end

variable {C D : Type*} [Category.{v₁} C] [Category.{v₁} D] [MonoidalCategory C]
  {A : C} [MonObj A] {F : C ⥤ D} {U : D ⥤ Mod C A}
  (adj : F ⊣ U ⋙ Mod.forget (D := C) A)

/-- **Comparison by functor-split coequalizers.** Write `G = U ⋙ Mod.forget A`.
Suppose `D` admits coequalizers of every `G`-split pair and `G` preserves and reflects them.
If the free-module comparison is invertible, the lifted functor is an equivalence. -/
theorem isEquivalence_of_GSplitCoequalizers
    [Monad.HasCoequalizerOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [Monad.PreservesColimitOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [Monad.ReflectsColimitOfIsSplitPair (U ⋙ Mod.forget (D := C) A)]
    [∀ X, IsIso (adj.freeModMonadHom.app X)] : U.IsEquivalence := by
  let : (Monad.comparison adj).IsEquivalence :=
    (Monad.monadicOfHasPreservesReflectsGSplitCoequalizers adj).eqv
  exact adj.isEquivalence_of_freeModMonadHom

end CategoryTheory.Adjunction
