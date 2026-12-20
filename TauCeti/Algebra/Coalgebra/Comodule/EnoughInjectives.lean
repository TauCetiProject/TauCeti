/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple

/-!
# Enough injectives for comodules over a flat coalgebra

Over a commutative ring, the category of comodules over a flat coalgebra has enough
injectives. The exact faithful forgetful functor has the cofree functor as right adjoint.
Consequently a cofree comodule on an injective module is injective, and an injective
presentation of the underlying module lifts to one of the comodule. No flatness or
finiteness condition is imposed on the coefficient module.

An injective comodule admits a comodule retraction of its coaction over any commutative ring.
Conversely, a retraction gives injectivity if the coalgebra is flat and the underlying module
is injective. Over a commutative semisimple ring, `injective_iff_exists_retraction` combines
these directions without extra hypotheses.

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

section Retractions

attribute [local instance] Comodule.cofree

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- The cofree unit is a monomorphism because the underlying coaction is injective. -/
theorem mono_cofreeUnit (M : Type (max v w)) [AddCommGroup M] [Module k M] [Comodule k C M] :
    Mono (ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) M)) :=
  ConcreteCategory.mono_of_injective _ (Comodule.coact_injective (R := k) (C := C) (M := M))

/-- A comodule retraction of the coaction exhibits the comodule as a retract of
the cofree comodule on its underlying module. -/
noncomputable def retractCofreeOfRetraction (V : ComoduleCat.{u, v, max v w} k C)
    (r : Comodule.Hom k C (V ⊗[k] C) V)
    (hr : ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x) :
    Retract V (cofree k C (ModuleCat.of k V)) where
  i := ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
  r := ofHom (R := k) (C := C) r
  retract := ComoduleCat.hom_ext k C fun x ↦ by
    rw [ComoduleCat.comp_apply, ComoduleCat.ofHom_apply, ComoduleCat.ofHom_apply,
      Comodule.Hom.cofreeUnit_apply, hr, ComoduleCat.id_apply]

/-- An injective comodule admits a retraction of its coaction. -/
theorem exists_retraction_of_injective (V : ComoduleCat.{u, v, max v w} k C) [Injective V] :
    ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x := by
  let η : V ⟶ cofree k C (ModuleCat.of k V) :=
    ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
  have : Mono η := mono_cofreeUnit (k := k) (C := C) V
  refine ⟨ComoduleCat.hom k C (Injective.factorThru (𝟙 V) η), fun x ↦ ?_⟩
  have h := congrArg (fun g : V ⟶ V ↦ g x) (Injective.comp_factorThru (𝟙 V) η)
  rw [ComoduleCat.comp_apply, ComoduleCat.id_apply] at h
  exact h

/-- Over a flat coalgebra, a comodule whose underlying module is injective and whose
coaction has a comodule retraction is injective. -/
theorem injective_of_exists_retraction [Module.Flat k C]
    (V : ComoduleCat.{u, v, max v w} k C) [Injective (ModuleCat.of k V)]
    (h : ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x) : Injective V := by
  obtain ⟨r, hr⟩ := h
  -- Infer the cofree instance before substituting the bundled underlying module.
  have : Injective (cofree k C (ModuleCat.of k V)) :=
    (fun (N : ModuleCat.{max v w} k) (_ : Injective N) ↦
      (inferInstance : Injective (cofree k C N))) (ModuleCat.of k V) inferInstance
  exact (retractCofreeOfRetraction V r hr).injective

end Retractions

section Semisimple

attribute [local instance] Comodule.cofree

variable {k : Type u} [CommRing k] [IsSemisimpleRing k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A comodule over a commutative semisimple ring is injective if and only if its
coaction has a retraction. -/
theorem injective_iff_exists_retraction (V : ComoduleCat.{u, v, max v w} k C) :
    Injective V ↔ ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x := by
  have : Module.Projective k C := Module.projective_of_isSemisimpleRing k C
  have : Module.Flat k C := Module.Flat.of_projective
  exact ⟨fun _ ↦ exists_retraction_of_injective V, injective_of_exists_retraction V⟩

end Semisimple

end TauCeti.ComoduleCat
