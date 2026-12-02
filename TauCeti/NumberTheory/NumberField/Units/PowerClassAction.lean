/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop

/-!
# The Galois action on unit power classes

For a field `K`, a commutative ring `R` and `n : ℕ`, the ring automorphisms of `K` act on the units
of `𝓞 K` through their restrictions `RingOfIntegers.mapRingEquiv f`, hence on the group of unit
power classes `QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)` (the units modulo `n`-th powers, written
additively) and on its scalar extension `R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`.

## Main definitions

* `TauCeti.NumberField.Units.unitPowerClassAction`: the action of `K ≃+* K` on
  `R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`, as a monoid homomorphism to `R`-linear
  endomorphisms.

## Main results

* `TauCeti.NumberField.Units.unitPowerClassAction_tmul`: the action on pure tensors.
-/

public section

open NumberField TensorProduct

namespace TauCeti.NumberField.Units

/-- The Galois action of `K ≃+* K` on the scalar-extended unit power-class module
`R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)`: an automorphism `f` acts on units through its
restriction `RingOfIntegers.mapRingEquiv f` to `𝓞 K`. -/
noncomputable def unitPowerClassAction (R K : Type*) [CommRing R] [Field K] (n : ℕ) :
    (K ≃+* K) →* Module.End R (R ⊗[ℤ] QuotSMulTop (n : ℤ) (Additive (𝓞 K)ˣ)) where
  toFun f := LinearMap.baseChange R
    (QuotSMulTop.map (n : ℤ)
      (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom).toAdditive.toIntLinearMap)
  map_one' := by
    have hmap : (Units.map (RingOfIntegers.mapRingEquiv (1 : K ≃+* K)).toMonoidHom
        ).toAdditive.toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun u ↦ Additive.toMul.injective <| Units.ext <| RingOfIntegers.ext <| by simp
    rw [hmap, QuotSMulTop.map_id, LinearMap.baseChange_id, Module.End.one_eq_id]
  map_mul' f g := by
    have hcomp : (Units.map (RingOfIntegers.mapRingEquiv (f * g)).toMonoidHom
        ).toAdditive.toIntLinearMap =
        (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom).toAdditive.toIntLinearMap ∘ₗ
          (Units.map (RingOfIntegers.mapRingEquiv g).toMonoidHom).toAdditive.toIntLinearMap :=
      LinearMap.ext fun u ↦ Additive.toMul.injective <| Units.ext <| RingOfIntegers.ext <| by simp
    rw [hcomp, QuotSMulTop.map_comp, LinearMap.baseChange_comp, Module.End.mul_eq_comp]

/-- The Galois action `unitPowerClassAction` acts on pure tensors by applying `f` to the unit. -/
@[simp]
theorem unitPowerClassAction_tmul {R K : Type*} [CommRing R] [Field K]
    (n : ℕ) (f : K ≃+* K) (r : R) (u : (𝓞 K)ˣ) :
    unitPowerClassAction R K n f (r ⊗ₜ[ℤ] Submodule.Quotient.mk (Additive.ofMul u)) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk
        (Additive.ofMul (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u)) := by
  rw [unitPowerClassAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.baseChange_tmul,
    QuotSMulTop.map_apply_mk, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul]

end TauCeti.NumberField.Units
