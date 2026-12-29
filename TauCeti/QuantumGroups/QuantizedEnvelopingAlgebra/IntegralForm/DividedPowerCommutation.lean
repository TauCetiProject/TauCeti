/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation

/-!
# Commutation of divided powers in the specialized integral form

Let `A = ℤ[v, v⁻¹]` and let `U_R = R ⊗_A U_A` be the specialization of Lusztig's integral form at a
commutative `A`-algebra `R`. This file proves the commutation formulas of `Eᵢ^(a)` and `Fᵢ^(b)` in
`U_R`, in both orders, and that `Eᵢ^(a)` and `Fⱼ^(b)` commute for `i ≠ j`. The toral
factor `[Kᵢ; c choose t]`, in the parameter `vᵢ = v^(dᵢ)`, is the element
`specializedToralBinomialPow` of `U_R`, the image of an element of `U_A`. So the formulas hold for
every `R`, also when the image of `v` in `R` is a root of unity.

## Main results

* `specializedDividedE_mul_specializedDividedF`:
  `Eᵢ^(a) Fᵢ^(b) = ∑_t Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)`.
* `specializedDividedF_mul_specializedDividedE`:
  `Fᵢ^(a) Eᵢ^(b) = ∑_t Eᵢ^(b-t) [Kᵢ⁻¹; 2t-a-b choose t] Fᵢ^(a-t)`.
* `commute_specializedDividedE_specializedDividedF`: `Eᵢ^(a)` and `Fⱼ^(b)` commute for `i ≠ j`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 3.
-/

public section

open LaurentPolynomial TensorProduct Finset

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v₀" => laurentParameter (FractionRing ℤ[T;T⁻¹])

omit [DecidableEq ι] in
variable {D} in
private theorem quantumFactorial_pow_symmetrizer_ne_zero (i : ι) (n : ℕ) :
    quantumFactorial (v₀ ^ D.symmetrizer i) n ≠ 0 :=
  quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K₀).pow (D.symmetrizer_pos i)) n

/-- **Lusztig's commutation formula** in `U_R`:
`Eᵢ^(a) Fᵢ^(b) = ∑_{t ≤ min a b} Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)`, with the toral binomial
in the parameter `vᵢ`. -/
theorem specializedDividedE_mul_specializedDividedF (i : ι) (a b : ℕ) :
    specializedDividedE D R i a * specializedDividedF D R i b =
      ∑ t ∈ range (min a b + 1), specializedDividedF D R i (b - t) *
        specializedToralBinomialPow D R (D.symmetrizer i) (D.coroot i) (2 * t - a - b) t *
          specializedDividedE D R i (a - t) := by
  simp only [specializedDividedE_def, specializedDividedF_def, specializedToralBinomialPow_def,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
  refine congrArg _ (Subtype.ext ?_)
  simpa [D.simpleTorus_def] using quantumDividedPower_e_mul_quantumDividedPower_f (D := D)
    (q := v₀) i a b (quantumFactorial_pow_symmetrizer_ne_zero i _)

/-- **Lusztig's commutation formula** in `U_R`, in the other order:
`Fᵢ^(a) Eᵢ^(b) = ∑_{t ≤ min a b} Eᵢ^(b-t) [Kᵢ⁻¹; 2t-a-b choose t] Fᵢ^(a-t)`, with the toral
binomial in the parameter `vᵢ`. It is the image of the first formula under the Chevalley
involution. -/
theorem specializedDividedF_mul_specializedDividedE (i : ι) (a b : ℕ) :
    specializedDividedF D R i a * specializedDividedE D R i b =
      ∑ t ∈ range (min a b + 1), specializedDividedE D R i (b - t) *
        specializedToralBinomialPow D R (D.symmetrizer i) (-D.coroot i) (2 * t - a - b) t *
          specializedDividedF D R i (a - t) := by
  simp only [specializedDividedE_def, specializedDividedF_def, specializedToralBinomialPow_def,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
  refine congrArg _ (Subtype.ext ?_)
  have h := congrArg (chevalleyInvolution D v₀)
    (quantumDividedPower_e_mul_quantumDividedPower_f (D := D) (q := v₀) i a b
      (quantumFactorial_pow_symmetrizer_ne_zero i _))
  simpa [D.simpleTorus_def] using h

variable {D R} in
/-- `Eᵢ^(a)` and `Fⱼ^(b)` commute in `U_R` for `i ≠ j`. -/
theorem commute_specializedDividedE_specializedDividedF {i j : ι} (hij : i ≠ j) (a b : ℕ) :
    Commute (specializedDividedE D R i a) (specializedDividedF D R j b) := by
  rw [commute_iff_eq, specializedDividedE_def, specializedDividedF_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_e_mul_quantumDividedPower_f_of_ne hij _ _ a b))

end QuantizedEnvelopingAlgebra

end TauCeti
