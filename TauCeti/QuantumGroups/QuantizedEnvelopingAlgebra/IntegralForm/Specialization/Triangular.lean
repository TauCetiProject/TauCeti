/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.BaseChange
public import TauCeti.RingTheory.TensorProduct.TriangularLift
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Flat
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Triangular

/-!
# The triangular decomposition of the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form inside the quantized enveloping algebra
`U_v` over the fraction field of `A`, and let `U_A⁻`, `U_A⁰` and `U_A⁺` be its negative, toral and
positive parts. Let `R` be a commutative `A`-algebra. The products `x t y` of elements `x`, `t` and
`y` in the images of `R ⊗ U_A⁻`, `R ⊗ U_A⁰` and `R ⊗ U_A⁺` span `R ⊗ U_A`. When `U_A⁺` is flat over
`A`, multiplication is an isomorphism from the tensor product over `R` of the three algebras
`R ⊗ U_A⁻`, `R ⊗ U_A⁰` and `R ⊗ U_A⁺` to `R ⊗ U_A`. Flatness of `U_A⁺` over `A` is a hypothesis
here; nothing is assumed about `R`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.specializedTriangularEquiv`: the isomorphism
  `(R ⊗ U_A⁻) ⊗ ((R ⊗ U_A⁰) ⊗ (R ⊗ U_A⁺)) ≃ₗ[R] R ⊗ U_A`, when `U_A⁺` is flat over `A`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.triangularMap_toForm_surjective`: the multiplication map
  `(R ⊗ U_A⁻) ⊗ ((R ⊗ U_A⁰) ⊗ (R ⊗ U_A⁺)) → R ⊗ U_A` is surjective, without a flatness hypothesis.
* `TauCeti.QuantizedEnvelopingAlgebra.triangularMap_toForm_bijective`: the multiplication map is
  bijective when `U_A⁺` is flat over `A`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y)

section Integral

variable (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The multiplication map `U_A⁻ ⊗ (U_A⁰ ⊗ U_A⁺) → U_A`. -/
local notation "μ" => AlgHom.triangularMap
  (Subalgebra.inclusion (integralFormNegative_le_integralForm D K))
  (Subalgebra.inclusion (integralFormTorus_le_integralForm D))
  (Subalgebra.inclusion (integralFormPositive_le_integralForm D K))

/-- The products `x t y` with `x ∈ U_A⁻`, `t ∈ U_A⁰` and `y ∈ U_A⁺` span `U_A`. -/
theorem triangularMap_inclusion_surjective [FaithfulSMul ℤ[T;T⁻¹] K] : Function.Surjective μ := by
  let S := LinearMap.range ((integralForm D K).val.toLinearMap ∘ₗ μ)
  have h : Subalgebra.toSubmodule (integralForm D K) ≤ S := by
    rw [toSubmodule_integralForm_eq_mul (isGenericQuantumParameter_laurentParameter K), mul_assoc]
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem t ht y hy => exact ⟨⟨x, hx⟩ ⊗ₜ (⟨t, ht⟩ ⊗ₜ ⟨y, hy⟩), by simp⟩
    | add z _ z' _ hz hz' => rw [mul_add]; exact S.add_mem hz hz'
  exact fun u => (h u.property).imp fun _ hw => Subtype.ext hw

/-- Multiplication `U_A⁻ ⊗ (U_A⁰ ⊗ U_A⁺) → U_A` is bijective when `U_A⁺` is flat over `A`. -/
theorem triangularMap_inclusion_bijective [IsFractionRing ℤ[T;T⁻¹] K]
    [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K)] : Function.Bijective μ := by
  have h : μ = (integralTriangularEquiv D K).toLinearMap :=
    TensorProduct.ext_threefold' fun x t y => Subtype.ext (by simp)
  rw [h]
  exact (integralTriangularEquiv D K).bijective

end Integral

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

private theorem negativeToForm_self : negativeToForm D R R = Algebra.TensorProduct.map (.id R R)
    (Subalgebra.inclusion (integralFormNegative_le_integralForm D K₀)) :=
  Algebra.TensorProduct.ext' fun r x => by simp

private theorem torusToForm_self : torusToForm D R R = Algebra.TensorProduct.map (.id R R)
    (Subalgebra.inclusion (integralFormTorus_le_integralForm (K := K₀) D)) :=
  Algebra.TensorProduct.ext' fun r x => by simp

private theorem positiveToForm_self : positiveToForm D R R = Algebra.TensorProduct.map (.id R R)
    (Subalgebra.inclusion (integralFormPositive_le_integralForm D K₀)) :=
  Algebra.TensorProduct.ext' fun r x => by simp

/-- The products `x t y` with `x`, `t` and `y` in the images of `R ⊗ U_A⁻`, `R ⊗ U_A⁰` and
`R ⊗ U_A⁺` span `R ⊗ U_A`. -/
theorem triangularMap_toForm_surjective : Function.Surjective
    ((negativeToForm D R R).triangularMap (torusToForm D R R) (positiveToForm D R R)) := by
  rw [negativeToForm_self, torusToForm_self, positiveToForm_self]
  exact (triangularMap_inclusion_surjective D K₀).triangularMap_baseChange R

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D K₀)]

/-- Multiplication `(R ⊗ U_A⁻) ⊗ ((R ⊗ U_A⁰) ⊗ (R ⊗ U_A⁺)) → R ⊗ U_A` is bijective when `U_A⁺` is
flat over `A = ℤ[v, v⁻¹]`. -/
theorem triangularMap_toForm_bijective : Function.Bijective
    ((negativeToForm D R R).triangularMap (torusToForm D R R) (positiveToForm D R R)) := by
  rw [negativeToForm_self, torusToForm_self, positiveToForm_self]
  exact (triangularMap_inclusion_bijective D K₀).triangularMap_baseChange R

/-- **The triangular decomposition of `R ⊗ U_A`.** When `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`,
multiplication is an isomorphism `(R ⊗ U_A⁻) ⊗ ((R ⊗ U_A⁰) ⊗ (R ⊗ U_A⁺)) ≃ R ⊗ U_A` of `R`-modules,
for every commutative `A`-algebra `R`. -/
noncomputable def specializedTriangularEquiv :
    NegativeBaseChange D R ⊗[R] (TorusBaseChange D R ⊗[R] PositiveBaseChange D R) ≃ₗ[R]
      IntegralFormBaseChange D R :=
  .ofBijective _ (triangularMap_toForm_bijective D R)

@[simp]
theorem specializedTriangularEquiv_tmul (x : NegativeBaseChange D R) (t : TorusBaseChange D R)
    (y : PositiveBaseChange D R) :
    specializedTriangularEquiv D R (x ⊗ₜ (t ⊗ₜ y)) =
      negativeToForm D R R x * (torusToForm D R R t * positiveToForm D R R y) :=
  AlgHom.triangularMap_tmul _ _ _ x t y

/-- The triangular coordinates of an ordered product `x t y` are `x ⊗ (t ⊗ y)`. -/
@[simp]
theorem specializedTriangularEquiv_symm_mul (x : NegativeBaseChange D R) (t : TorusBaseChange D R)
    (y : PositiveBaseChange D R) :
    (specializedTriangularEquiv D R).symm
      (negativeToForm D R R x * (torusToForm D R R t * positiveToForm D R R y)) =
        x ⊗ₜ (t ⊗ₜ y) := by
  rw [LinearEquiv.symm_apply_eq, specializedTriangularEquiv_tmul]

end TauCeti.QuantizedEnvelopingAlgebra
