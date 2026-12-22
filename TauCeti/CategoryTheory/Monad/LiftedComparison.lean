/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates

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

/-- The left mate of the identity on the common right adjoint. -/
private def liftedMate : TwoSquare (𝟭 C) F L U :=
  (mateEquiv (G := 𝟭 C) (H := U) adj b).symm (𝟙 (U ⋙ R))

/-- The mate of the identity commutes with the two units. -/
private theorem liftedMate_unit (X : C) :
    b.unit.app X ≫ R.map ((liftedMate adj b).app X) =
      adj.unit.app X := by
  simp [liftedMate]

/-- The mate of the identity commutes with the two counits. -/
private theorem liftedMate_counit (Y : D) :
    (liftedMate adj b).app
        (R.obj (U.obj Y)) ≫ U.map (adj.counit.app Y) = b.counit.app (U.obj Y) := by
  simpa [liftedMate] using (mateEquiv_counit_symm (G := 𝟭 C) (H := U) adj b (𝟙 (U ⋙ R)) Y).symm

/-- The mate of the identity on the lifted right adjoint induces a morphism of monads. -/
def liftedMonadHom : b.toMonad ⟶ adj.toMonad where
  app X := R.map ((liftedMate adj b).app X)
  naturality X Y f := by
    have h := (liftedMate adj b).naturality f
    have hn := congrArg R.map h
    rw [R.map_comp, R.map_comp] at hn
    dsimp only [Adjunction.toMonad]
    exact hn
  app_η X := liftedMate_unit adj b X
  app_μ X := by
    let e := liftedMate adj b
    have hc : e.app (R.obj (U.obj (F.obj X))) ≫ U.map (adj.counit.app (F.obj X)) =
        b.counit.app (U.obj (F.obj X)) := liftedMate_counit adj b (F.obj X)
    have h : b.counit.app (L.obj X) ≫ e.app X =
        (L.map (R.map (e.app X)) ≫ e.app (R.obj (U.obj (F.obj X)))) ≫
          U.map (adj.counit.app (F.obj X)) := by
      rw [Category.assoc, hc]
      exact (b.counit.naturality (e.app X)).symm
    have hm := congrArg R.map h
    rw [R.map_comp, R.map_comp, R.map_comp] at hm
    dsimp only [Adjunction.toMonad]
    exact hm

private theorem liftedMonadHom_app_mate (X : C) :
    (adj.liftedMonadHom b).app X = R.map ((liftedMate adj b).app X) := rfl

@[simp]
theorem liftedMonadHom_app (X : C) :
    (adj.liftedMonadHom b).app X =
      R.map ((b.homEquiv X (U.obj (F.obj X))).symm (adj.unit.app X)) := by
  have h : b.homEquiv X (U.obj (F.obj X))
      ((liftedMate adj b).app X) = adj.unit.app X := by
    rw [Adjunction.homEquiv_unit]
    exact liftedMate_unit adj b X
  rw [liftedMonadHom_app_mate, ← h, Equiv.symm_apply_apply]

/-- Comparison after lifting agrees with restriction along the induced monad morphism. -/
def liftedComparisonIso :
    U ⋙ Monad.comparison b ≅
      Monad.comparison adj ⋙ Monad.algebraFunctorOfMonadHom (adj.liftedMonadHom b) :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl (R.obj (U.obj Y))) (by
    have hm := congrArg R.map (liftedMate_counit adj b Y)
    rw [R.map_comp] at hm
    dsimp [Monad.comparison, Monad.algebraFunctorOfMonadHom, liftedMonadHom]
    simp only [Functor.map_id, Category.id_comp]
    exact hm.trans (Category.comp_id (R.map (b.counit.app (U.obj Y)))).symm))
    fun f ↦ by
      ext
      dsimp [Monad.comparison, Monad.algebraFunctorOfMonadHom, Monad.Algebra.isoMk]
      simp

@[simp]
theorem liftedComparisonIso_hom_app_f (Y : D) :
    ((adj.liftedComparisonIso b).hom.app Y).f = 𝟙 (R.obj (U.obj Y)) :=
  (rfl)

@[simp]
theorem liftedComparisonIso_inv_app_f (Y : D) :
    ((adj.liftedComparisonIso b).inv.app Y).f = 𝟙 (R.obj (U.obj Y)) :=
  (rfl)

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
