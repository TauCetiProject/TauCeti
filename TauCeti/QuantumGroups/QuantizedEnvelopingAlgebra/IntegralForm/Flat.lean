/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition
public import TauCeti.RingTheory.TensorProduct.TriangularLift
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basis
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Triangular
import TauCeti.RingTheory.Flat.Domain

/-!
# The integral form is flat when its positive part is

Let `A = ℤ[v, v⁻¹]`, let `K` be a fraction field of `A`, and let `U_A` be Lusztig's integral form,
with parts
`U_A^-`, `U_A^0` and `U_A^+`. The Chevalley involution of `U_v` maps `U_A^+` onto `U_A^-`, and
`U_A^0` is flat over `A` (`flat_integralFormTorus`). So if `U_A^+` is flat over `A` then all three
parts are. The triangular decomposition of `U_v` then restricts to an isomorphism
`U_A^- ⊗ U_A^0 ⊗ U_A^+ ≃ U_A` of `A`-modules, and `U_A` is flat over `A`.

Flatness of `U_A^+` is a hypothesis here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralTriangularEquiv`: the isomorphism
  `U_A^- ⊗ (U_A^0 ⊗ U_A^+) ≃ₗ[A] U_A`, `x ⊗ (t ⊗ y) ↦ x t y`, when `U_A^+` is flat over `A`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.integralTriangularEquiv_toLinearMap`: the linear map
  underlying `integralTriangularEquiv` is the multiplication map `AlgHom.triangularMap`.
* `TauCeti.QuantizedEnvelopingAlgebra.triangularMap_inclusion_bijective`: the multiplication map
  `U_A^- ⊗ (U_A^0 ⊗ U_A^+) → U_A` is bijective when `U_A^+` is flat over `A`.
* `TauCeti.QuantizedEnvelopingAlgebra.flat_integralForm`: `U_A` is flat over `A` when `U_A^+` is.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.
-/

public section

open LaurentPolynomial
open scoped TensorProduct nonZeroDivisors

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y)

variable (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- `U_A^-` is flat over `ℤ[v, v⁻¹]` when `U_A^+` is. -/
instance flat_integralFormNegative [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] :
    Module.Flat ℤ[T;T⁻¹] (integralFormNegative D K) := by
  rw [← map_chevalleyInvolution_integralFormPositive]
  exact Module.Flat.of_linearEquiv ((integralFormPositive D K).equivMapOfInjective _
    (chevalleyInvolution D (laurentParameter K)).injective).symm.toLinearEquiv

variable [IsFractionRing ℤ[T;T⁻¹] K]

local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "U⁻" => Algebra.adjoin K (Set.range (f D (laurentParameter K)))
local notation "U⁰" => Algebra.adjoin K (Set.range (k D (laurentParameter K)))
local notation "U⁺" => Algebra.adjoin K (Set.range (e D (laurentParameter K)))

/-- The multiplication map `U_A^- ⊗ (U_A^0 ⊗ U_A^+) → U_v`. -/
local notation "μ" => AlgHom.triangularMap (Subalgebra.val (integralFormNegative D K))
  (Subalgebra.val (integralFormTorus D K)) (Subalgebra.val (integralFormPositive D K))

/-- The multiplication map `U_A^- ⊗ (U_A^0 ⊗ U_A^+) → U_A`. -/
local notation "μ_A" => AlgHom.triangularMap
  (Subalgebra.inclusion (integralFormNegative_le_integralForm D K))
  (Subalgebra.inclusion (integralFormTorus_le_integralForm D))
  (Subalgebra.inclusion (integralFormPositive_le_integralForm D K))

private theorem triangularMap_val_injective
    [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] : Function.Injective μ := by
  let iN : integralFormNegative D K →ₗ[ℤ[T;T⁻¹]] U⁻ :=
    (Subalgebra.inclusion (integralFormNegative_le_adjoin_f D K)).toLinearMap
  let iT : integralFormTorus D K →ₗ[ℤ[T;T⁻¹]] U⁰ :=
    (Subalgebra.inclusion (integralFormTorus_le_adjoin_k D)).toLinearMap
  let iP : integralFormPositive D K →ₗ[ℤ[T;T⁻¹]] U⁺ :=
    (Subalgebra.inclusion (integralFormPositive_le_adjoin_e D K)).toLinearMap
  have : TensorProduct.CompatibleSMul ℤ[T;T⁻¹] K U⁰ U⁺ :=
    IsLocalization.tensorProduct_compatibleSMul ℤ[T;T⁻¹]⁰ K _ _
  have : TensorProduct.CompatibleSMul ℤ[T;T⁻¹] K U⁻ (U⁰ ⊗[K] U⁺) :=
    IsLocalization.tensorProduct_compatibleSMul ℤ[T;T⁻¹]⁰ K _ _
  let j := TensorProduct.mapOfCompatibleSMul K ℤ[T;T⁻¹] ℤ[T;T⁻¹] U⁰ U⁺ ∘ₗ TensorProduct.map iT iP
  have hj : Function.Injective j :=
    TensorProduct.mapOfCompatibleSMul_comp_map_injective_of_isDomain
      (Subalgebra.inclusion_injective (integralFormTorus_le_adjoin_k D))
      (Subalgebra.inclusion_injective (integralFormPositive_le_adjoin_e D K))
  let φ := TensorProduct.mapOfCompatibleSMul K ℤ[T;T⁻¹] ℤ[T;T⁻¹] U⁻ (U⁰ ⊗[K] U⁺) ∘ₗ
    TensorProduct.map iN j
  have hφ : Function.Injective φ :=
    TensorProduct.mapOfCompatibleSMul_comp_map_injective_of_isDomain
      (Subalgebra.inclusion_injective (integralFormNegative_le_adjoin_f D K)) hj
  let t := triangularPartsEquiv (D := D) (laurentParameter_ne_zero K)
  have h : μ = (t.toLinearMap.restrictScalars ℤ[T;T⁻¹]) ∘ₗ φ :=
    TensorProduct.ext_threefold' fun x a y =>
      (AlgHom.triangularMap_tmul _ _ _ x a y).trans
        (triangularPartsEquiv_tmul (laurentParameter_ne_zero K) (iN x) (iT a) (iP y)).symm
  rw [h]
  exact t.injective.comp hφ

/-- **The triangular decomposition of `U_A`.** When `U_A^+` is flat over `A = ℤ[v, v⁻¹]`,
multiplication is an isomorphism `U_A^- ⊗ (U_A^0 ⊗ U_A^+) ≃ U_A` of `A`-modules. -/
noncomputable def integralTriangularEquiv
    [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] :
    integralFormNegative D K ⊗[ℤ[T;T⁻¹]]
      (integralFormTorus D K ⊗[ℤ[T;T⁻¹]] integralFormPositive D K) ≃ₗ[ℤ[T;T⁻¹]]
        integralForm D K :=
  (LinearEquiv.ofInjective _ (triangularMap_val_injective D K)).trans
    ((LinearEquiv.ofEq _ _ (range_triangularMap_val D
      (isGenericQuantumParameter_laurentParameter K))).trans
      (Subalgebra.toSubmoduleEquiv _))

@[simp]
theorem coe_integralTriangularEquiv_tmul [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)]
    (x : integralFormNegative D K) (t : integralFormTorus D K) (y : integralFormPositive D K) :
    (integralTriangularEquiv D K (x ⊗ₜ (t ⊗ₜ y)) : U) = (x : U) * ((t : U) * (y : U)) :=
  AlgHom.triangularMap_tmul _ _ _ x t y

/-- The linear map underlying the triangular decomposition is the multiplication map
`U_A^- ⊗ (U_A^0 ⊗ U_A^+) → U_A`. -/
@[simp]
theorem integralTriangularEquiv_toLinearMap [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] :
    (integralTriangularEquiv D K).toLinearMap = μ_A :=
  TensorProduct.ext_threefold' fun x t y => Subtype.ext (by simp)

/-- The multiplication map `U_A^- ⊗ (U_A^0 ⊗ U_A^+) → U_A` is bijective when `U_A^+` is flat over
`A = ℤ[v, v⁻¹]`. -/
theorem triangularMap_inclusion_bijective [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] :
    Function.Bijective μ_A := by
  rw [← integralTriangularEquiv_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact (integralTriangularEquiv D K).bijective

/-- The triangular coordinates of an ordered product `x t y` are `x ⊗ (t ⊗ y)`. -/
@[simp]
theorem integralTriangularEquiv_symm_mul [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)]
    (x : integralFormNegative D K) (t : integralFormTorus D K) (y : integralFormPositive D K)
    (h : (x : U) * ((t : U) * (y : U)) ∈ integralForm D K) :
    (integralTriangularEquiv D K).symm ⟨_, h⟩ = x ⊗ₜ (t ⊗ₜ y) :=
  (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))

/-- **`U_A` is flat over `ℤ[v, v⁻¹]` when `U_A^+` is.** -/
instance flat_integralForm [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] :
    Module.Flat ℤ[T;T⁻¹] (integralForm D K) :=
  Module.Flat.of_linearEquiv (integralTriangularEquiv D K).symm

end QuantizedEnvelopingAlgebra

end TauCeti
