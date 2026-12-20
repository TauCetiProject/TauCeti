/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Restriction of injective comodules

A bijective `(g ⊗ f) ∘ Δ` identifies the restriction of a cofree comodule with a cofree
comodule. This gives a retract description for restricted injectives and, over a semisimple
ring, preservation of injectivity.
-/

public section
open CategoryTheory Limits
open scoped TensorProduct
attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.ComoduleCat

universe u v w y

section

variable {k : Type u} [CommSemiring k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommMonoid D] [Module k D] [Coalgebra k D]
variable {W : Type v} [AddCommMonoid W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}

/-- The restriction of an injective is a retract of the target cofree comodule. -/
noncomputable def corestrictRetractCofree
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y} k C) [Injective V] :
    Retract ((corestrict f).obj V) (cofree k D (V ⊗[k] W)) := by
  let η : V ⟶ cofree k C V :=
    ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
  have : Mono η := ConcreteCategory.mono_of_injective η
    (Comodule.coact_injective (R := k) (C := C) (M := V))
  let r : Retract V (cofree k C V) :=
    ⟨η, Injective.factorThru (𝟙 V) η, Injective.comp_factorThru _ _⟩
  let F := corestrict.{u, v, w, max v w y} f
  letI := Comodule.Corestrict (M := V ⊗[k] C) f
  let φ : F.obj (cofree k C V) ⟶ cofree k D (V ⊗[k] W) :=
    ofHom (R := k) (C := D) (Comodule.corestrictCofreeHom V f g)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    (Comodule.corestrictCofreeHom_bijective V f g h)
  exact (r.map F).trans (Retract.ofIso (asIso φ))

end

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable {W : Type v} [AddCommMonoid W] [Module k W] {g : C →ₗ[k] W}
variable {D' : Type w} [AddCommMonoid D'] [Module k D'] [Coalgebra k D'] {f' : C →ₗc[k] D'}

/-- Restriction preserves injective comodules over a semisimple base. -/
theorem preservesInjectiveObjects_corestrict_of_bijective [IsSemisimpleRing k]
    (h : Function.Bijective (TensorProduct.map g (f' : C →ₗ[k] D') ∘ₗ Coalgebra.comul)) :
    (corestrict.{u, v, w, max v w y} f').PreservesInjectiveObjects where
  injective_obj {V} _ := by
    let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
    let : AddCommGroup D' := Module.addCommMonoidToAddCommGroup k
    have : Module.Injective k (V ⊗[k] W) := Module.injective_of_isSemisimpleRing k _
    have : Injective (ModuleCat.of k (V ⊗[k] W)) :=
      Module.injective_object_of_injective_module k _
    have : Module.Projective k D' := Module.projective_of_isSemisimpleRing k D'
    have : Module.Flat k D' := Module.Flat.of_projective
    -- Specify the universe of the adjunction: the carrier has size max v w y.
    have : Injective (cofree k D' (ModuleCat.of k (V ⊗[k] W))) :=
      Injective.injective_of_adjoint (cofreeAdjunction.{u, w, max v y} k D')
        (ModuleCat.of k (V ⊗[k] W))
    exact (corestrictRetractCofree h V).injective

end TauCeti.ComoduleCat
