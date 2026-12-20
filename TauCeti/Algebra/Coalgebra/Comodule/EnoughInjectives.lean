/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Enough injectives for comodules over a flat coalgebra

Over a commutative ring, the category of comodules over a flat coalgebra has enough
injectives. The exact faithful forgetful functor has the cofree functor as right adjoint.
Consequently a cofree comodule on an injective module is injective, and an injective
presentation of the underlying module lifts to one of the comodule. No flatness or
finiteness condition is imposed on the coefficient module.

This is the construction in Jantzen, *Representations of Algebraic Groups*, Part I,
§3.9. The categorical transfer uses Mathlib's `EnoughInjectives.of_adjunction`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) (C : Type v) [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]

/-- A cofree comodule on an injective module is injective when the coalgebra is flat. -/
instance (M : ModuleCat.{max v w} R) [Injective M] :
    Injective (cofree R C M) :=
  Injective.injective_of_adjoint (cofreeAdjunction R C) M

/-- Comodules over a flat coalgebra have enough injectives, with no restriction on their
coefficient modules. The carrier universe contains those of the ring and coalgebra. -/
instance : EnoughInjectives (ComoduleCat.{u, v, max u v w} R C) :=
  EnoughInjectives.of_adjunction (cofreeAdjunction.{u, v, max u w} R C)

section Field

attribute [local instance] Comodule.cofree

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A comodule over a field is injective if and only if its coaction has a retraction. -/
theorem injective_iff_exists_retraction (V : ComoduleCat.{u, v, max v w} k C) :
    Injective V ↔ ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x := by
  let η : V ⟶ cofree k C (ModuleCat.of k V) := (cofreeAdjunction k C).unit.app V
  have hη (x : V) : η x = Comodule.coact (R := k) (C := C) x :=
    LinearMap.congr_fun (cofreeAdjunction_unit_app_toLinearMap k C V) x
  have : Mono η := inferInstanceAs (Mono ((cofreeAdjunction k C).unit.app V))
  refine ⟨fun _ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · let r := Injective.factorThru (𝟙 V) η
    refine ⟨ComoduleCat.hom k C r, fun x ↦ ?_⟩
    have h := congrArg (fun g : V ⟶ V ↦ g x) (Injective.comp_factorThru (𝟙 V) η)
    rw [ComoduleCat.comp_apply, ComoduleCat.id_apply, hη] at h
    exact h
  · have : Module.Injective k V := Module.injective_of_isSemisimpleRing k V
    have : Injective (ModuleCat.of k V) := Module.injective_object_of_injective_module k V
    have : Module.Flat k C := Module.Flat.of_free
    have h (M : ModuleCat.{max v w} k) [Injective M] : Injective (cofree k C M) :=
      inferInstance
    have := h (ModuleCat.of k V)
    exact Retract.injective
      { i := η
        r := ofHom (R := k) (C := C) r
        retract := ComoduleCat.hom_ext k C fun x ↦ by
          rw [ComoduleCat.comp_apply, ComoduleCat.ofHom_apply, hη, hr, ComoduleCat.id_apply] }

end Field

end TauCeti.ComoduleCat
