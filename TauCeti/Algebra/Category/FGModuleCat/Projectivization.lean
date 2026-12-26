/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.End
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic

/-!
# Projectivization of finitely generated modules

The identification of `Hom(A,T)` with `T` by evaluation at one is linear over `End T`.
This identifies the module obtained by applying contravariant projectivization
to the regular module.

For covariant projectivization, a right approximation by `add T` makes `Hom(T, X)`
finitely generated over `(End T)ᵐᵒᵖ`. When such approximations exist for all `X`,
`homFunctor` takes values in finitely generated modules.
-/

public section

namespace FGModuleCat

open CategoryTheory Opposite

universe u v

noncomputable section

variable {A : Type u} [Ring A] (T : FGModuleCat.{u} A)

/-- Evaluation at one identifies `Hom(A,T)`, with the postcomposition action,
with `T` as a left module over its endomorphism ring. -/
def regularHomIsoOverEnd :
    (preadditiveYonedaObj T).obj (op (of A A)) ≅ overEnd T := by
  letI := Module.compHom T (endRingEquiv T).toRingHom
  let e : (of A A ⟶ T) ≃+ T := (InducedCategory.homAddEquiv.trans
    ModuleCat.homAddEquiv).trans (LinearMap.ringLmapEquivSelf A ℤ T).toAddEquiv
  refine (e.toLinearEquiv (R := End T) ?_).toModuleIso
  intro g f
  rw [End.smul_right, overEnd_smul]
  -- Unpack the composite additive equivalence `e` to evaluate both morphisms at one.
  change (f ≫ g.asHom).hom.hom 1 = g.asHom.hom.hom (f.hom.hom 1)
  rw [hom_hom_comp, LinearMap.comp_apply]

-- Simplify these formulas before carrier normalization changes their implicit arguments.
@[simp↓]
theorem regularHomIsoOverEnd_hom_apply (f : of A A ⟶ T) :
    (regularHomIsoOverEnd T).hom f = f.hom.hom 1 := (rfl)

@[simp↓]
theorem regularHomIsoOverEnd_inv_apply (x : T) (a : A) :
    ((regularHomIsoOverEnd T).inv x).hom.hom a = a • x := (rfl)

end

open CategoryTheory.ObjectProperty TauCeti

variable {A : Type u} [Ring A] {T : FGModuleCat.{v} A}

variable (hfin : (additiveClosure T).IsContravariantlyFinite)

/-- The functor `Hom(T, -)` from finitely generated left `A`-modules to finitely generated
left modules over `(End T)ᵐᵒᵖ` when `add T` is contravariantly finite. -/
@[expose] noncomputable def homFunctor : FGModuleCat.{v} A ⥤ FGModuleCat.{v} (End T)ᵐᵒᵖ :=
  (ModuleCat.isFG _).lift (preadditiveCoyonedaObj T) fun X ↦ by
    obtain ⟨_, _, hp⟩ := isContravariantlyFinite_iff.mp hfin X
    exact isFG_preadditiveCoyonedaObj_obj_of_isRightApproximation hp

instance : (homFunctor hfin).Additive := by
  unfold homFunctor
  infer_instance

@[simp] theorem homFunctor_obj_obj (X : FGModuleCat.{v} A) :
    ((homFunctor hfin).obj X).obj = (preadditiveCoyonedaObj T).obj X := rfl

@[simp] theorem homFunctor_map_hom {X Y : FGModuleCat.{v} A} (f : X ⟶ Y) :
    ((homFunctor hfin).map f).hom = (preadditiveCoyonedaObj T).map f := rfl

/-- Forgetting finite generation recovers the module-valued coyoneda functor. -/
noncomputable def homFunctorCompιIso :
    homFunctor hfin ⋙ (ModuleCat.isFG _).ι ≅ preadditiveCoyonedaObj T :=
  (ModuleCat.isFG _).liftCompιIso _ _

@[simp] theorem homFunctorCompιIso_hom_app (X : FGModuleCat.{v} A) :
    (homFunctorCompιIso hfin).hom.app X = 𝟙 _ := by rfl

@[simp] theorem homFunctorCompιIso_inv_app (X : FGModuleCat.{v} A) :
    (homFunctorCompιIso hfin).inv.app X = 𝟙 _ := by rfl

end FGModuleCat
