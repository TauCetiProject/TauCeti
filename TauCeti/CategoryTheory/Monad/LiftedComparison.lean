/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Comparing monads along a lift of a right adjoint

Transposing the unit of one adjunction through the other gives a morphism of monads.
If both comparison functors are equivalences and the monad morphism is pointwise
invertible, the functor between the two source categories is an equivalence.
-/

public section

open CategoryTheory Functor

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃

section

variable {C D E : Type*} [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {L : C ⥤ E} {R : E ⥤ C} {F : C ⥤ D} {U : D ⥤ E} (adj : F ⊣ U ⋙ R) (b : L ⊣ R)

/-- The transpose of the unit followed by the lifted counit equals the other counit. -/
theorem homEquiv_symm_unit_comp_map_counit (Y : D) :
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
          (adj.homEquiv_symm_unit_comp_map_counit b (F.obj X)).symm).trans
            (Category.assoc _ _ _).symm)
    exact (R.map_comp _ _).symm.trans ((congrArg R.map h).trans
      ((R.map_comp _ _).trans (congrArg (· ≫ _) (R.map_comp _ _))))

@[simp]
theorem liftedMonadHom_app (X : C) :
    (adj.liftedMonadHom b).app X =
      R.map ((b.homEquiv X (U.obj (F.obj X))).symm (adj.unit.app X)) :=
  (rfl)

/-- Comparison after lifting agrees with restriction along the induced monad morphism. -/
private def liftedComparisonIso :
    U ⋙ Monad.comparison b ≅
      Monad.comparison adj ⋙ Monad.algebraFunctorOfMonadHom (adj.liftedMonadHom b) :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl (R.obj (U.obj Y))) (by
    refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans ((Category.id_comp _).trans ?_)
    exact (R.map_comp _ _).symm.trans
      ((congrArg R.map (adj.homEquiv_symm_unit_comp_map_counit b Y)).trans
      (Category.comp_id _).symm))) fun f ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A lift between two monadic right adjoints is an equivalence if it induces an
isomorphism of monads. -/
theorem isEquivalence_of_isIso_liftedMonadHom_app [(Monad.comparison adj).IsEquivalence]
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

end CategoryTheory.Adjunction
