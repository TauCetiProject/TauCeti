/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.End
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Evaluation at one over the endomorphism ring

The identification of `Hom(A,T)` with `T` by evaluation at one is linear over `End T`.
This identifies the module obtained by applying contravariant projectivization
to the regular module.
-/

public section

namespace FGModuleCat

open CategoryTheory Opposite

universe u

variable {A : Type u} [Ring A] (T : FGModuleCat.{u} A)

noncomputable section

/-- The underlying module of `T` with its left action by evaluation of endomorphisms. -/
abbrev overEnd : ModuleCat (End T) :=
  letI := Module.compHom T (endRingEquiv T).toRingHom
  ModuleCat.of (End T) T

/-- The endomorphism action on the underlying module is evaluation. -/
theorem overEnd_smul (g : End T) (x : T.overEnd) :
    g • x = g.asHom.hom.hom x :=
  congrArg (fun f : Module.End A T ↦ f x) (endRingEquiv_apply T g)

/-- Evaluation at one identifies `Hom(A,T)`, with the postcomposition action,
with `T` as a left module over its endomorphism ring. -/
def regularHomIsoOverEnd :
    (preadditiveYonedaObj T).obj (op (of A A)) ≅ overEnd T := by
  letI := Module.compHom T (endRingEquiv T).toRingHom
  let e : (of A A ⟶ T) ≃+ T := (InducedCategory.homAddEquiv.trans
    ModuleCat.homAddEquiv).trans (LinearMap.ringLmapEquivSelf A ℤ T).toAddEquiv
  exact (e.toLinearEquiv (R := End T) (fun g f ↦ (overEnd_smul T g (e f)).symm)).toModuleIso

@[simp]
theorem regularHomIsoOverEnd_hom_apply (f : of A A ⟶ T) :
    (regularHomIsoOverEnd T).hom f = f.hom.hom 1 := (rfl)

end

end FGModuleCat
