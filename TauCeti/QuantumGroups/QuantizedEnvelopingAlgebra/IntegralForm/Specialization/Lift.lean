/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.BaseChange
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.Triangular

/-!
# Homomorphisms from the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form with negative, toral and positive parts
`U_A⁻`, `U_A⁰` and `U_A⁺`, and let `R` be a commutative `A`-algebra. Suppose that `U_A⁺` is flat
over `A`. This file shows that homomorphisms `ρN`, `ρT`, `ρP` from `R ⊗ U_A⁻`, `R ⊗ U_A⁰` and
`R ⊗ U_A⁺` to an `R`-algebra `C` come from a unique homomorphism `R ⊗ U_A → C`, if the images of
the generators `Fⱼ^(n)`, `[K_y; c choose m]` and `Eⱼ^(n)` satisfy the commutation relations of
`R ⊗ U_A` between different parts. The relations inside each part, such as the quantum Serre
relations, are already contained in the existence of `ρN`, `ρT` and `ρP`. The commutation of the
`K_y` with the `Fⱼ^(n)` and `Eⱼ^(n)` is not a hypothesis: it follows from that of the
`[K_y; c choose m]`, which generate `R ⊗ U_A⁰`.

Nothing is assumed about `R`, which need not be flat over `A` and in which the image of `v` may be a
root of unity. Flatness of `U_A⁺` is a hypothesis here. It holds in finite type
(`TauCeti.CartanDatum.IsFiniteType.projective_integralFormPositive`). It implies flatness of `U_A⁻`,
and `U_A⁰` is always flat, so there is no further hypothesis on these two parts.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_integralFormBaseChange_algHom`: the extension
  theorem.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- **Homomorphisms from the specialized integral form.** Suppose that `U_A⁺` is flat over
`A = ℤ[v, v⁻¹]`. Homomorphisms `ρN`, `ρT`, `ρP` from `R ⊗ U_A⁻`, `R ⊗ U_A⁰`, `R ⊗ U_A⁺` to an
`R`-algebra `C` come from a unique homomorphism `R ⊗ U_A → C`, if the images of the `Fⱼ^(n)`, the
`[K_y; c choose m]` and the `Eⱼ^(n)` satisfy the commutation relations of `R ⊗ U_A`. -/
theorem existsUnique_integralFormBaseChange_algHom
    [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D (FractionRing ℤ[T;T⁻¹]))]
    {C : Type*} [Semiring C] [Algebra R C]
    (ρN : NegativeBaseChange D R →ₐ[R] C) (ρT : TorusBaseChange D R →ₐ[R] C)
    (ρP : PositiveBaseChange D R →ₐ[R] C)
    (hBF : ∀ y c m j (n : ℕ), ρT (torusBinomial D R y c m) * ρN (negativeDividedF D R j n) =
      ρN (negativeDividedF D R j n) *
        ρT (torusBinomial D R y (c - n * D.pairing (D.root j) y) m))
    (hEB : ∀ y c m j (n : ℕ), ρP (positiveDividedE D R j n) * ρT (torusBinomial D R y c m) =
      ρT (torusBinomial D R y (c - n * D.pairing (D.root j) y) m) *
        ρP (positiveDividedE D R j n))
    (hEF_ne : ∀ i j, i ≠ j → ∀ a b,
      Commute (ρP (positiveDividedE D R i a)) (ρN (negativeDividedF D R j b)))
    (hEF : ∀ i a b, ρP (positiveDividedE D R i a) * ρN (negativeDividedF D R i b) =
      ∑ t ∈ range (min a b + 1), ρN (negativeDividedF D R i (b - t)) *
        ρT (torusBinomialPow D R (D.symmetrizer i) (D.coroot i) (2 * t - a - b) t) *
          ρP (positiveDividedE D R i (a - t))) :
    ∃! Φ : IntegralFormBaseChange D R →ₐ[R] C, Φ.comp (negativeToForm D R R) = ρN ∧
      Φ.comp (torusToForm D R R) = ρT ∧ Φ.comp (positiveToForm D R R) = ρP := by
  refine (triangularMap_toForm_bijective D R).existsUnique_algHom_of_triangularMap
    (adjoin_range_negativeDividedF D R) (adjoin_range_torusBinomial D R)
    (adjoin_range_positiveDividedE D R) ?_ ?_ ?_
  · rintro _ ⟨⟨y, c, m⟩, rfl⟩ _ ⟨⟨j, n⟩, rfl⟩
    refine ⟨torusBinomial D R y (c - n * D.pairing (D.root j) y) m, ?_, hBF y c m j n⟩
    simpa using specializedToralBinomial_mul_specializedDividedF D R y c m j n
  · rintro _ ⟨⟨j, n⟩, rfl⟩ _ ⟨⟨y, c, m⟩, rfl⟩
    refine ⟨torusBinomial D R y (c - n * D.pairing (D.root j) y) m, ?_, hEB y c m j n⟩
    simpa using specializedDividedE_mul_specializedToralBinomial D R y c m j n
  · rintro _ ⟨⟨i, a⟩, rfl⟩ _ ⟨⟨j, b⟩, rfl⟩
    obtain rfl | hij := eq_or_ne i j
    · refine ⟨(range (min a b + 1)).toList.map fun t => (negativeDividedF D R i (b - t),
        torusBinomialPow D R (D.symmetrizer i) (D.coroot i) (2 * t - a - b) t,
        positiveDividedE D R i (a - t)), ?_, ?_, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨t, -, rfl⟩
        exact ⟨(i, a - t), rfl⟩
      · simpa [Function.comp_def, Finset.sum_map_toList, mul_assoc] using
          specializedDividedE_mul_specializedDividedF D R i a b
      · simpa [Function.comp_def, Finset.sum_map_toList, mul_assoc] using hEF i a b
    · refine ⟨[(negativeDividedF D R j b, 1, positiveDividedE D R i a)], ?_, ?_, ?_⟩
      · simp only [List.mem_singleton]
        rintro _ rfl
        exact ⟨(i, a), rfl⟩
      · simpa using (commute_specializedDividedE_specializedDividedF (D := D) (R := R) hij a b).eq
      · simpa using (hEF_ne i j hij a b).eq

end TauCeti.QuantizedEnvelopingAlgebra
