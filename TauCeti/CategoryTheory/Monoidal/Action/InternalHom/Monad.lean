/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Free
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Monad
import all Mathlib.CategoryTheory.Adjunction.Basic
import all Mathlib.CategoryTheory.Monoidal.Opposite
import all TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# The internal-End monad comparison

The free right-module adjunction, transported from the monoidal opposite, has a
canonical morphism to the represented action monad. The comparison preserves its
unit and multiplication. This identifies the monad needed for right-module
reconstruction, rather than only comparing its underlying endofunctor.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Theorem 7.10.1.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The actual free right-module adjunction over the original category. -/
@[expose] noncomputable def internalHomFreeRightModAdjunction :
    letI := internalEndMonObj adj
    mopFunctor C ⋙ TauCeti.freeMod (mop (R.obj m)) ⊣
      Mod.forget (mop (R.obj m)) ⋙ unmopFunctor C := by
  letI := internalEndMonObj adj
  exact (mopEquiv C).toAdjunction.comp (TauCeti.freeModAdjunction (mop (R.obj m)))

/-- The transported free right-module unit inserts the internal-End unit. -/
theorem internalHomFreeRightModAdjunction_unit_app (X : C) :
    letI := internalEndMonObj adj
    (internalHomFreeRightModAdjunction adj).unit.app X =
      (ρ_ X).inv ≫ X ◁ (internalEndMonObj adj).one := by
  let _ := internalEndMonObj adj
  rw [internalHomFreeRightModAdjunction, Adjunction.comp_unit_app]
  change 𝟙 X ≫ ((TauCeti.freeModAdjunction (mop (R.obj m))).unit.app (mop X)).unmop = _
  rw [Category.id_comp, TauCeti.freeModAdjunction_unit_app_eq]
  rfl

/-- The transported free right-module monad multiplication is native multiplication. -/
theorem internalHomFreeRightModAdjunction_toMonad_mul (X : C) :
    letI := internalEndMonObj adj
    (internalHomFreeRightModAdjunction adj).toMonad.μ.app X =
      (α_ X (R.obj m) (R.obj m)).hom ≫ X ◁ (internalEndMonObj adj).mul := by
  let _ := internalEndMonObj adj
  change (Mod.forget (mop (R.obj m)) ⋙ unmopFunctor C).map
    (((mopEquiv C).toAdjunction.comp (TauCeti.freeModAdjunction (mop (R.obj m)))).counit.app
      ((TauCeti.freeMod (mop (R.obj m))).obj (mop X))) = _
  rw [Adjunction.comp_counit_app]
  have hid : (mopEquiv C).toAdjunction.counit.app
      ((Mod.forget (mop (R.obj m))).obj
        ((TauCeti.freeMod (mop (R.obj m))).obj (mop X))) =
        𝟙 (mop (X ⊗ R.obj m)) := rfl
  erw [hid, Functor.map_id, Category.id_comp]
  change ((TauCeti.freeModAdjunction (mop (R.obj m))).counit.app
    ((TauCeti.freeMod (mop (R.obj m))).obj (mop X))).hom.unmop = _
  have h := TauCeti.freeModAdjunction_toMonad_μ_app (mop (R.obj m)) (mop X)
  change ((TauCeti.freeModAdjunction (mop (R.obj m))).counit.app
    ((TauCeti.freeMod (mop (R.obj m))).obj (mop X))).hom = _ at h
  exact congrArg (fun f ↦ f.unmop) h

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
@[expose] noncomputable def internalHomRightModMonadHom :
    letI := internalEndMonObj adj
    (internalHomFreeRightModAdjunction adj).toMonad ⟶ adj.toMonad := by
  letI := internalEndMonObj adj
  refine
    { app := fun X ↦ internalHomTensorStrength adj X m
      naturality := fun X Y f ↦ ?_
      app_η := fun X ↦ ?_
      app_μ := fun X ↦ ?_ }
  · change f ▷ R.obj m ≫ internalHomTensorStrength adj Y m =
      internalHomTensorStrength adj X m ≫ R.map (f ⊵ₗ m)
    exact (internalHomTensorStrength_naturality_left adj f m).symm
  · change (internalHomFreeRightModAdjunction adj).unit.app X ≫
      internalHomTensorStrength adj X m = adj.unit.app X
    rw [internalHomFreeRightModAdjunction_unit_app]
    change ((ρ_ X).inv ≫ X ◁ (internalEndMonObj adj).one) ≫
      internalHomTensorStrength adj X m = adj.unit.app X
    rw [Category.assoc, internalEndMonObj_one]
    exact internalHomTensorStrength_one adj X
  · rw [internalHomFreeRightModAdjunction_toMonad_mul]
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

/-- Right duals make the canonical monad morphism invertible. -/
instance internalHomRightModMonadHom_isIso [∀ X : C, HasRightDual X] :
    letI := internalEndMonObj adj
    IsIso (internalHomRightModMonadHom adj) := by
  let _ := internalEndMonObj adj
  have h : IsIso ((monadToFunctor C).map (internalHomRightModMonadHom adj)) := by
    let t : ((internalHomFreeRightModAdjunction adj).toMonad : C ⥤ C) ⟶
        (adj.toMonad : C ⥤ C) := (internalHomRightModMonadHom adj).toNatTrans
    change IsIso t
    let (X : C) : IsIso (t.app X) := by
      change IsIso (internalHomTensorStrength adj X m)
      infer_instance
    exact NatIso.isIso_of_isIso_app t
  exact isIso_of_reflects_iso _ (monadToFunctor C)

/-- The actual free right-module monad and represented action monad are isomorphic. -/
noncomputable def internalHomRightModMonadIso [∀ X : C, HasRightDual X] :
    letI := internalEndMonObj adj
    (internalHomFreeRightModAdjunction adj).toMonad ≅ adj.toMonad := by
  letI := internalEndMonObj adj
  exact asIso (internalHomRightModMonadHom adj)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
