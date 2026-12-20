/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Free
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right

/-!
# The internal-End monad comparison

The monad induced by the transported free right-module adjunction maps
canonically to the represented action monad. This monad morphism preserves
unit and multiplication without invertibility assumptions. It is an
isomorphism when its tensor-strength components are invertible; right duals
of every object supply this condition. The general right-module adjunction
and its projection equations live with free modules.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Theorem 7.10.1.
-/
public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite
open CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped MonoidalLeftAction
namespace CategoryTheory.Adjunction
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- Tensor comparison intertwines native internal-End multiplication and action monad
multiplication. No invertibility or rigidity is assumed. -/
theorem internalHomTensorStrength_monad_mul (X : C) :
    letI := internalEndMonObj adj
    ((α_ X (R.obj m) (R.obj m)).hom ≫ X ◁ (internalEndMonObj adj).mul) ≫
      internalHomTensorStrength adj X m =
        (internalHomTensorStrength adj X m ▷ R.obj m ≫
          internalHomTensorStrength adj (R.obj (X ⊙ₗ m)) m) ≫
          R.map (adj.counit.app (X ⊙ₗ m)) := by
  let _ := internalEndMonObj adj
  rw [Category.assoc, internalEndMonObj_mul, internalHomTensorStrength_rightAction,
    internalHomComp_self_eq_strength_counit, Category.assoc]

/-- The free right-module monad maps to the action adjunction monad by tensor strength. -/
noncomputable def internalHomRightModMonadHom :
    letI := internalEndMonObj adj
    (TauCeti.freeRightModAdjunction (R.obj m)).toMonad ⟶ adj.toMonad := by
  letI := internalEndMonObj adj
  refine
    { app := fun X ↦ internalHomTensorStrength adj X m
      naturality := fun X Y f ↦ ?_
      app_η := fun X ↦ ?_
      app_μ := fun X ↦ ?_ }
  · -- The generic free-monad map tensors on the right; the action-monad map applies R.
    change f ▷ R.obj m ≫ internalHomTensorStrength adj Y m =
      internalHomTensorStrength adj X m ≫ R.map (f ⊵ₗ m)
    exact (internalHomTensorStrength_naturality_left adj f m).symm
  · -- A monad induced by an adjunction has the adjunction unit.
    change (TauCeti.freeRightModAdjunction (R.obj m)).unit.app X ≫
      internalHomTensorStrength adj X m = adj.unit.app X
    rw [TauCeti.freeRightModAdjunction_unit_app]
    -- The canonical internal-End instance identifies its monoid unit with the named one.
    change ((ρ_ X).inv ≫ X ◁ (internalEndMonObj adj).one) ≫
      internalHomTensorStrength adj X m = adj.unit.app X
    rw [Category.assoc, internalEndMonObj_one]
    exact internalHomTensorStrength_one adj X
  · rw [TauCeti.freeRightModAdjunction_toMonad_μ_app]
    -- The action-monad multiplication is R applied to its counit; the free map tensors.
    change ((α_ X (R.obj m) (R.obj m)).hom ≫ X ◁ (internalEndMonObj adj).mul) ≫
      internalHomTensorStrength adj X m =
        (internalHomTensorStrength adj X m ▷ R.obj m ≫
          internalHomTensorStrength adj (R.obj (X ⊙ₗ m)) m) ≫
          R.map (adj.counit.app (X ⊙ₗ m))
    exact internalHomTensorStrength_monad_mul adj X
/-- The monad morphism has canonical tensor strength as its component. -/
@[simp] theorem internalHomRightModMonadHom_app (X : C) :
    letI := internalEndMonObj adj
    (internalHomRightModMonadHom adj).app X = internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  rfl

/-- Componentwise invertibility of tensor strength makes the monad morphism invertible. -/
instance internalHomRightModMonadHom_isIso
    [hθ : ∀ X : C, IsIso (internalHomTensorStrength adj X m)] :
    letI := internalEndMonObj adj
    IsIso (internalHomRightModMonadHom adj) := by
  let _ := internalEndMonObj adj
  have h : IsIso ((monadToFunctor C).map (internalHomRightModMonadHom adj)) := by
    -- The forgetful functor sends a monad morphism to its underlying natural transformation.
    let t := ((monadToFunctor C).map (internalHomRightModMonadHom adj))
    let (X : C) : IsIso (t.app X) := by
      change IsIso ((internalHomRightModMonadHom adj).app X)
      rw [internalHomRightModMonadHom_app]
      exact hθ X
    exact NatIso.isIso_of_isIso_app t
  exact isIso_of_reflects_iso _ (monadToFunctor C)

/-- The monad comparison is an isomorphism when its tensor-strength components are invertible. -/
noncomputable def internalHomRightModMonadIso
    [∀ X : C, IsIso (internalHomTensorStrength adj X m)] :
    letI := internalEndMonObj adj
    (TauCeti.freeRightModAdjunction (R.obj m)).toMonad ≅ adj.toMonad := by
  let _ := internalEndMonObj adj
  exact asIso (internalHomRightModMonadHom adj)

/-- The forward monad isomorphism component is the canonical tensor strength. -/
@[simp] theorem internalHomRightModMonadIso_hom_app
    [∀ X : C, IsIso (internalHomTensorStrength adj X m)] (X : C) :
    letI := internalEndMonObj adj
    (internalHomRightModMonadIso adj).hom.app X = internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  exact internalHomRightModMonadHom_app adj X

/-- The inverse monad isomorphism component is the inverse canonical tensor strength. -/
@[simp] theorem internalHomRightModMonadIso_inv_app
    [∀ X : C, IsIso (internalHomTensorStrength adj X m)] (X : C) :
    letI := internalEndMonObj adj
    (internalHomRightModMonadIso adj).inv.app X = inv (internalHomTensorStrength adj X m) := by
  let _ := internalEndMonObj adj
  apply (cancel_mono (internalHomTensorStrength adj X m)).1
  have h := congrArg (fun f ↦ f.toNatTrans.app X)
    (internalHomRightModMonadIso adj).inv_hom_id
  simp only [MonadHom.comp_toNatTrans, MonadHom.id_toNatTrans,
    NatTrans.comp_app, NatTrans.id_app] at h
  rw [internalHomRightModMonadIso_hom_app] at h
  exact h.trans (IsIso.inv_hom_id (internalHomTensorStrength adj X m)).symm

end CategoryTheory.Adjunction
