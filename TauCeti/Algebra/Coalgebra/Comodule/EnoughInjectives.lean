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

For a bialgebra `B`, the retraction gives a comodule morphism from `B` to an injective comodule with
any prescribed fixed vector as the image of `1` (`exists_hom_apply_one_eq_of_injective`).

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
instance injective_cofree (M : ModuleCat.{max v w} R) [Injective M] :
    Injective (cofree R C M) :=
  Injective.injective_of_adjoint (cofreeAdjunction R C) M

section CofreeRetract

universe u₁ v₁ w₁

/-- An injective comodule is a retract of the cofree comodule on its underlying module. -/
noncomputable def retractCofreeOfInjective {S : Type u₁} [CommSemiring S] {D : Type v₁}
    [AddCommMonoid D] [Module S D] [Coalgebra S D]
    (X : ComoduleCat.{u₁, v₁, max v₁ w₁} S D) [Injective X] :
    Retract X (cofree S D X) := by
  letI := Comodule.cofree S D X
  let η : X ⟶ cofree S D X := ofHom (R := S) (C := D) (Comodule.Hom.cofreeUnit (R := S) (C := D) X)
  have : Mono η := ConcreteCategory.mono_of_injective η
    (Comodule.coact_injective (R := S) (C := D) (M := X))
  exact { i := η, r := Injective.factorThru (𝟙 X) η, retract := Injective.comp_factorThru _ _ }

/-- The inclusion into the cofree comodule is the bundled coaction. -/
@[simp]
theorem retractCofreeOfInjective_i {S : Type u₁} [CommSemiring S] {D : Type v₁}
    [AddCommMonoid D] [Module S D] [Coalgebra S D]
    (X : ComoduleCat.{u₁, v₁, max v₁ w₁} S D) [Injective X] :
    letI := Comodule.cofree S D X
    (retractCofreeOfInjective X).i =
      ofHom (R := S) (C := D) (Comodule.Hom.cofreeUnit (R := S) (C := D) X) :=
  (rfl)

end CofreeRetract

/-- Comodules over a flat coalgebra have enough injectives, with no restriction on their
coefficient modules. The carrier universe contains those of the ring and coalgebra. -/
instance instEnoughInjectivesOfFlat : EnoughInjectives (ComoduleCat.{u, v, max u v w} R C) :=
  EnoughInjectives.of_adjunction (cofreeAdjunction.{u, v, max u w} R C)

section Retractions

attribute [local instance] Comodule.cofree

variable {k : Type u} [CommSemiring k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- An injective comodule admits a retraction of its coaction. -/
theorem exists_retraction_of_injective (V : ComoduleCat.{u, v, max v w} k C) [Injective V] :
    ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x := by
  let η : V ⟶ cofree k C V :=
    ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
  refine ⟨ComoduleCat.hom k C (Injective.factorThru (𝟙 V) η), fun x ↦ ?_⟩
  have h := congrArg (fun g : V ⟶ V ↦ g x) (Injective.comp_factorThru (𝟙 V) η)
  rw [ComoduleCat.comp_apply, ComoduleCat.id_apply] at h
  have hη : η x = Comodule.coact (R := k) (C := C) x := by
    dsimp only [η]
    rw [ComoduleCat.ofHom_apply, Comodule.Hom.cofreeUnit_apply]
  rw [hη] at h
  exact h

/-- A fixed vector `x` of an injective comodule `V` over a bialgebra `B` is the image of `1` under a
comodule morphism `B → V`. For the regular comodule of a larger bialgebra and `x = 1`, this is a
total integral. -/
theorem exists_hom_apply_one_eq_of_injective {B : Type v} [Semiring B] [Bialgebra k B]
    (V : ComoduleCat.{u, v, max v w} k B) [Injective V] {x : V}
    (hx : Comodule.coact (R := k) (C := B) x = x ⊗ₜ[k] 1) :
    ∃ γ : Comodule.Hom k B B V, γ 1 = x := by
  obtain ⟨r, hr⟩ := exists_retraction_of_injective V
  let g : Comodule.Hom k B B (V ⊗[k] B) :=
    { toLinearMap := TensorProduct.mk k V B x
      map_coact := by
        ext b
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          Comodule.cofree_coact, ← Comodule.cofreeCoact_def, Comodule.cofreeCoact_tmul]
        induction Coalgebra.comul (R := k) b with
        | add y z hy hz => simp [hy, hz, TensorProduct.tmul_add]
        | tmul y z => simp }
  exact ⟨r.comp g, (congrArg r hx.symm).trans (hr x)⟩

/-- Over a flat coalgebra, a comodule whose underlying module is injective and whose
coaction has a comodule retraction is injective. -/
theorem injective_of_exists_retraction {k : Type u} [CommRing k]
    {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Flat k C]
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
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- A comodule over a commutative semisimple ring is injective if and only if its
coaction has a retraction. -/
theorem injective_iff_exists_retraction (V : ComoduleCat.{u, v, max v w} k C) :
    Injective V ↔ ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  have : Module.Projective k C := Module.projective_of_isSemisimpleRing k C
  have : Module.Flat k C := Module.Flat.of_projective
  exact ⟨fun _ ↦ exists_retraction_of_injective V, injective_of_exists_retraction V⟩

end Semisimple

end TauCeti.ComoduleCat
