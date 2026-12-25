/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Halves
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basis
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Triangular

/-!
# The integral form is flat when its positive part is

Let `A = ℤ[v, v⁻¹]`, let `K = Frac A`, and let `U_A` be Lusztig's integral form, with parts
`U_A^-`, `U_A^0` and `U_A^+`. The Chevalley involution of `U_v` maps `U_A^+` onto `U_A^-`, and
`U_A^0` is flat over `A` (`flat_integralFormTorus`). So if `U_A^+` is flat over `A` then all three
parts are. The triangular decomposition of `U_v` then restricts to an isomorphism
`U_A^- ⊗ U_A^0 ⊗ U_A^+ ≃ U_A` of `A`-modules, and `U_A` is flat over `A`.

Flatness of `U_A^+` is a hypothesis here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralTriangularEquiv`: the isomorphism
  `U_A^- ⊗ (U_A^0 ⊗ U_A^+) ≃ₗ[A] U_A`, `x ⊗ (t ⊗ y) ↦ x t y`, when `U_A^+` is flat over `A`.

## Main results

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

section TensorProduct

variable {R K N T P V V' W : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]
  [AddCommGroup P] [Module R P] [Module.Flat R N] [Module.Flat R T] [Module.Flat R P]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- Injective `R`-linear maps from flat `R`-modules to `K`-vector spaces, for `K = Frac R`, have an
injective triple tensor product, with values in the tensor product over `K`. -/
private theorem exists_injective_tensorProduct_map (f : N →ₗ[R] V) (g : T →ₗ[R] V')
    (h : P →ₗ[R] W) (hf : Function.Injective f) (hg : Function.Injective g)
    (hh : Function.Injective h) :
    ∃ φ : N ⊗[R] (T ⊗[R] P) →ₗ[R] V ⊗[K] (V' ⊗[K] W), Function.Injective φ ∧
      ∀ x t y, φ (x ⊗ₜ (t ⊗ₜ y)) = f x ⊗ₜ (g t ⊗ₜ h y) := by
  have : TensorProduct.CompatibleSMul R K V' W :=
    IsLocalization.tensorProduct_compatibleSMul R⁰ K _ _
  have : TensorProduct.CompatibleSMul R K V (V' ⊗[K] W) :=
    IsLocalization.tensorProduct_compatibleSMul R⁰ K _ _
  let l := (TensorProduct.equivOfCompatibleSMul R K R V' W).symm
  let l' := (TensorProduct.equivOfCompatibleSMul R K R V (V' ⊗[K] W)).symm
  have hj : Function.Injective (l.toLinearMap ∘ₗ TensorProduct.map g h) :=
    l.injective.comp (TensorProduct.map_injective_of_flat_flat_of_isDomain g h hg hh)
  exact ⟨l'.toLinearMap ∘ₗ TensorProduct.map f (l.toLinearMap ∘ₗ TensorProduct.map g h),
    l'.injective.comp (TensorProduct.map_injective_of_flat_flat_of_isDomain f _ hf hj),
    fun x t y => by simp [l, l']⟩

end TensorProduct

section Chevalley

variable (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- `U_A^-` is flat over `ℤ[v, v⁻¹]` when `U_A^+` is. -/
instance flat_integralFormNegative [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] :
    Module.Flat ℤ[T;T⁻¹] (integralFormNegative D K) := by
  rw [← map_chevalleyInvolution_integralFormPositive]
  exact Module.Flat.of_linearEquiv ((integralFormPositive D K).equivMapOfInjective _
    (chevalleyInvolution D (laurentParameter K)).injective).symm.toLinearEquiv

end Chevalley

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter 𝕂)
local notation "U⁻" => Algebra.adjoin 𝕂 (Set.range (f D (laurentParameter 𝕂)))
local notation "U⁰" => Algebra.adjoin 𝕂 (Set.range (k D (laurentParameter 𝕂)))
local notation "U⁺" => Algebra.adjoin 𝕂 (Set.range (e D (laurentParameter 𝕂)))

local notation "𝒩" => Subalgebra.toSubmodule (integralFormNegative D 𝕂)
local notation "𝒯" => Subalgebra.toSubmodule (integralFormTorus D 𝕂)
local notation "𝒫" => Subalgebra.toSubmodule (integralFormPositive D 𝕂)

/-- The multiplication map `U_A^- ⊗ (U_A^0 ⊗ U_A^+) → U_v`. -/
private noncomputable def integralTriangularMap :
    integralFormNegative D 𝕂 ⊗[ℤ[T;T⁻¹]]
      (integralFormTorus D 𝕂 ⊗[ℤ[T;T⁻¹]] integralFormPositive D 𝕂) →ₗ[ℤ[T;T⁻¹]] U :=
  Submodule.mulMap 𝒩 (𝒯 * 𝒫) ∘ₗ (Submodule.mulMap' 𝒯 𝒫).lTensor 𝒩

private theorem integralTriangularMap_tmul (x : integralFormNegative D 𝕂)
    (t : integralFormTorus D 𝕂) (y : integralFormPositive D 𝕂) :
    integralTriangularMap D (x ⊗ₜ (t ⊗ₜ y)) = (x : U) * ((t : U) * (y : U)) := by
  rfl

private theorem integralTriangularMap_injective
    [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D 𝕂)] :
    Function.Injective (integralTriangularMap D) := by
  let iN : integralFormNegative D 𝕂 →ₗ[ℤ[T;T⁻¹]] U⁻ :=
    (Subalgebra.inclusion (integralFormNegative_le_adjoin_f D 𝕂)).toLinearMap
  let iT : integralFormTorus D 𝕂 →ₗ[ℤ[T;T⁻¹]] U⁰ :=
    (Subalgebra.inclusion (integralFormTorus_le_adjoin_k D)).toLinearMap
  let iP : integralFormPositive D 𝕂 →ₗ[ℤ[T;T⁻¹]] U⁺ :=
    (Subalgebra.inclusion (integralFormPositive_le_adjoin_e D 𝕂)).toLinearMap
  obtain ⟨φ, hφ, hφ'⟩ := exists_injective_tensorProduct_map (K := 𝕂) iN iT iP
    (Subalgebra.inclusion_injective (integralFormNegative_le_adjoin_f D 𝕂))
    (Subalgebra.inclusion_injective (integralFormTorus_le_adjoin_k D))
    (Subalgebra.inclusion_injective (integralFormPositive_le_adjoin_e D 𝕂))
  let t := triangularPartsEquiv (D := D) (laurentParameter_ne_zero 𝕂)
  have h : integralTriangularMap D = (t.toLinearMap.restrictScalars ℤ[T;T⁻¹]) ∘ₗ φ :=
    TensorProduct.ext_threefold' fun x a y => by
      rw [LinearMap.comp_apply, hφ']
      exact (integralTriangularMap_tmul D x a y).trans
        (triangularPartsEquiv_tmul (laurentParameter_ne_zero 𝕂) (iN x) (iT a) (iP y)).symm
  rw [h]
  exact t.injective.comp hφ

private theorem range_integralTriangularMap :
    LinearMap.range (integralTriangularMap D) = Subalgebra.toSubmodule (integralForm D 𝕂) := by
  rw [toSubmodule_integralForm_eq_mul (isGenericQuantumParameter_laurentParameter 𝕂), mul_assoc,
    ← Submodule.mulMap_range]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
    (LinearMap.lTensor_surjective _ (Submodule.mulMap'_surjective _ _)))

/-- **The triangular decomposition of `U_A`.** When `U_A^+` is flat over `A = ℤ[v, v⁻¹]`,
multiplication is an isomorphism `U_A^- ⊗ (U_A^0 ⊗ U_A^+) ≃ U_A` of `A`-modules. -/
noncomputable def integralTriangularEquiv
    [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D 𝕂)] :
    integralFormNegative D 𝕂 ⊗[ℤ[T;T⁻¹]]
      (integralFormTorus D 𝕂 ⊗[ℤ[T;T⁻¹]] integralFormPositive D 𝕂) ≃ₗ[ℤ[T;T⁻¹]]
        integralForm D 𝕂 :=
  (LinearEquiv.ofInjective _ (integralTriangularMap_injective D)).trans
    ((LinearEquiv.ofEq _ _ (range_integralTriangularMap D)).trans
      (Subalgebra.toSubmoduleEquiv _))

@[simp]
theorem coe_integralTriangularEquiv_tmul [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D 𝕂)]
    (x : integralFormNegative D 𝕂) (t : integralFormTorus D 𝕂) (y : integralFormPositive D 𝕂) :
    (integralTriangularEquiv D (x ⊗ₜ (t ⊗ₜ y)) : U) = (x : U) * ((t : U) * (y : U)) :=
  integralTriangularMap_tmul D x t y

/-- **`U_A` is flat over `ℤ[v, v⁻¹]` when `U_A^+` is.** -/
instance flat_integralForm [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D 𝕂)] :
    Module.Flat ℤ[T;T⁻¹] (integralForm D 𝕂) :=
  Module.Flat.of_linearEquiv (integralTriangularEquiv D).symm

end QuantizedEnvelopingAlgebra

end TauCeti
