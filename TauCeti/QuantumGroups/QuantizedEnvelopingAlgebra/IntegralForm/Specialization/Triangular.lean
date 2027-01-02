/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.BaseChange
public import TauCeti.RingTheory.TensorProduct.TriangularLift
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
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
* `TauCeti.QuantizedEnvelopingAlgebra.specialized_linearMap_ext_triangular`: linear maps from
  `R ⊗ U_A` are determined by their values on the `x t y`, with `y` a word in the `Eᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.triangularMap_toForm_bijective`: the multiplication map is
  bijective when `U_A⁺` is flat over `A`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedTriangularEquiv_toLinearMap`: the linear map
  underlying `specializedTriangularEquiv` is the multiplication map `AlgHom.triangularMap`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y)

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

/-- The products `x t y` with `x`, `t` and `y` in the images of `R ⊗ U_A⁻`, `R ⊗ U_A⁰` and
`R ⊗ U_A⁺` span `R ⊗ U_A`. -/
theorem triangularMap_toForm_surjective : Function.Surjective
    ((negativeToForm D R R).triangularMap (torusToForm D R R) (positiveToForm D R R)) := by
  rw [negativeToForm_self, torusToForm_self, positiveToForm_self]
  exact (triangularMap_inclusion_surjective D
    (isGenericQuantumParameter_laurentParameter K₀)).triangularMap_baseChange R

variable {D R} in
/-- An `R`-linear map from `R ⊗ U_A` is determined by its values on the products `x t y`, with `x`
and `t` in the images of `R ⊗ U_A⁻` and `R ⊗ U_A⁰`, and `y` a word in the `Eᵢ^(n)`. -/
theorem specialized_linearMap_ext_triangular {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : IntegralFormBaseChange D R →ₗ[R] M}
    (h : ∀ (x : NegativeBaseChange D R) (t : TorusBaseChange D R) (w : List (ι × ℕ)),
      f (negativeToForm D R R x * (torusToForm D R R t *
          positiveToForm D R R (w.map fun p => positiveDividedE D R p.1 p.2).prod)) =
        g (negativeToForm D R R x * (torusToForm D R R t *
          positiveToForm D R R (w.map fun p => positiveDividedE D R p.1 p.2).prod))) : f = g := by
  rw [← LinearMap.cancel_right (triangularMap_toForm_surjective D R)]
  refine TensorProduct.ext (LinearMap.ext fun x => TensorProduct.ext (LinearMap.ext fun t => ?_))
  refine LinearMap.ext_on_range
    (Algebra.span_range_list_prod_eq_top (adjoin_range_positiveDividedE D R)) fun w => ?_
  simpa using h x t w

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

/-- The linear map underlying the triangular decomposition is the multiplication map
`(R ⊗ U_A⁻) ⊗ ((R ⊗ U_A⁰) ⊗ (R ⊗ U_A⁺)) → R ⊗ U_A`. -/
@[simp]
theorem specializedTriangularEquiv_toLinearMap : (specializedTriangularEquiv D R).toLinearMap =
    (negativeToForm D R R).triangularMap (torusToForm D R R) (positiveToForm D R R) :=
  LinearMap.ext fun x => by
    rw [LinearEquiv.coe_toLinearMap, specializedTriangularEquiv, LinearEquiv.ofBijective_apply]

@[simp]
theorem specializedTriangularEquiv_tmul (x : NegativeBaseChange D R) (t : TorusBaseChange D R)
    (y : PositiveBaseChange D R) :
    specializedTriangularEquiv D R (x ⊗ₜ (t ⊗ₜ y)) =
      negativeToForm D R R x * (torusToForm D R R t * positiveToForm D R R y) := by
  rw [specializedTriangularEquiv, LinearEquiv.ofBijective_apply, AlgHom.triangularMap_tmul]

/-- The triangular coordinates of an ordered product `x t y` are `x ⊗ (t ⊗ y)`. -/
@[simp]
theorem specializedTriangularEquiv_symm_mul (x : NegativeBaseChange D R) (t : TorusBaseChange D R)
    (y : PositiveBaseChange D R) :
    (specializedTriangularEquiv D R).symm
      (negativeToForm D R R x * (torusToForm D R R t * positiveToForm D R R y)) =
        x ⊗ₜ (t ⊗ₜ y) := by
  rw [LinearEquiv.symm_apply_eq, specializedTriangularEquiv_tmul]

end TauCeti.QuantizedEnvelopingAlgebra
