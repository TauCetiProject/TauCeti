/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantumInteger.HigherSerre
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# Higher-order Serre relations in the quantized enveloping algebra

For `i ≠ j` and `m > -aᵢⱼ` this file proves, in `U` when `[m]ᵢ! ≠ 0`,

  `Eⱼ Eᵢ^(m) = ∑_(s ≤ -aᵢⱼ) (-1)^(-aᵢⱼ-s) [m-1-s choose -aᵢⱼ-s]ᵢ Eᵢ^(m-s) Eⱼ Eᵢ^(s)`,

its mirror image for `Eᵢ^(m) Eⱼ`, and the same formulas for the `Fᵢ`. The sum runs over
`s < 1 - aᵢⱼ` (`CartanDatum.serreLength`) for every `m`. The coefficients lie in `ℤ[v, v⁻¹]`, so the
formulas for the specialized divided powers hold in every specialization `U_R` of Lusztig's integral
form, without a condition on `[m]ᵢ!`. At a root of unity where `m = ℓᵢ ≥ 1 - aᵢⱼ`, the powers
`Eᵢ^(s)` on the right of `Eⱼ` in `U_R` therefore all have `s < ℓᵢ`.

## Main results

* `e_mul_quantumDividedPower_e_eq_sum`, `quantumDividedPower_e_mul_e_eq_sum`, and the versions for
  `f`: the relations in `U`, for `[m]ᵢ! ≠ 0`.
* `specializedDividedE_one_mul_eq_sum`, `specializedDividedE_mul_one_eq_sum`, and the versions for
  `specializedDividedF`: the relations in `U_R`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 7.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

section Field

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i j : ι}

/-- **Higher-order Serre relations** for the raising generators: `Eⱼ Eᵢ^(m)` is a combination of the
products `Eᵢ^(m-s) Eⱼ Eᵢ^(s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem e_mul_quantumDividedPower_e_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    e D q j * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m - s) * e D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s) :=
  mul_quantumDividedPower_eq_sum_of_serre
    ((serreSum_def D q (e D q) i j).symm.trans
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the raising generators: `Eᵢ^(m) Eⱼ` is a combination of the
products `Eᵢ^(s) Eⱼ Eᵢ^(m-s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem quantumDividedPower_e_mul_e_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m * e D q j =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s * e D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m - s)) :=
  quantumDividedPower_mul_eq_sum_of_serre
    ((serreSum_def D q (e D q) i j).symm.trans
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the lowering generators: `Fⱼ Fᵢ^(m)` is a combination of
the products `Fᵢ^(m-s) Fⱼ Fᵢ^(s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem f_mul_quantumDividedPower_f_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    f D q j * quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m - s) * f D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s) :=
  mul_quantumDividedPower_eq_sum_of_serre
    ((serreSum_def D q (f D q) i j).symm.trans
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

/-- **Higher-order Serre relations** for the lowering generators: `Fᵢ^(m) Fⱼ` is a combination of
the products `Fᵢ^(s) Fⱼ Fᵢ^(m-s)` with `s ≤ -aᵢⱼ`, for `m > -aᵢⱼ` with `[m]ᵢ! ≠ 0`. -/
theorem quantumDividedPower_f_mul_f_eq_sum (hij : i ≠ j) {m : ℕ} (hm : D.serreLength i j ≤ m)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) m ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m * f D q j =
      ∑ s ∈ range (D.serreLength i j), ((-1 : K) ^ (D.serreLength i j - 1 - s) *
        quantumBinomial (q ^ D.symmetrizer i) (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s * f D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m - s)) :=
  quantumDividedPower_mul_eq_sum_of_serre
    ((serreSum_def D q (f D q) i j).symm.trans
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero_of_le hm hfac))) hm hfac

end Field

/-! ### The relations in a specialization -/

section Specialization

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {i j : ι} [DecidableEq ι] (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- **Higher-order Serre relations** in `U_R`: the formula for `Eⱼ Eᵢ^(m)` for `m > -aᵢⱼ`. -/
theorem specializedDividedE_one_mul_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedE D R j 1 * specializedDividedE D R i m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedE D R i (m - s) * specializedDividedE D R j 1 *
            specializedDividedE D R i s) := by
  simp only [specializedDividedE_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    e_mul_quantumDividedPower_e_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Eᵢ^(m) Eⱼ` for `m > -aᵢⱼ`. -/
theorem specializedDividedE_mul_one_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedE D R i m * specializedDividedE D R j 1 =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedE D R i s * specializedDividedE D R j 1 *
            specializedDividedE D R i (m - s)) := by
  simp only [specializedDividedE_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    quantumDividedPower_e_mul_e_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Fⱼ Fᵢ^(m)` for `m > -aᵢⱼ`. -/
theorem specializedDividedF_one_mul_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedF D R j 1 * specializedDividedF D R i m =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedF D R i (m - s) * specializedDividedF D R j 1 *
            specializedDividedF D R i s) := by
  simp only [specializedDividedF_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    f_mul_quantumDividedPower_f_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

/-- **Higher-order Serre relations** in `U_R`: the formula for `Fᵢ^(m) Fⱼ` for `m > -aᵢⱼ`. -/
theorem specializedDividedF_mul_one_eq_sum (hij : i ≠ j) {m : ℕ}
    (hm : D.serreLength i j ≤ m) :
    specializedDividedF D R i m * specializedDividedF D R j 1 =
      ∑ s ∈ range (D.serreLength i j), ((-1 : ℤ[T;T⁻¹]) ^ (D.serreLength i j - 1 - s) *
        laurentQuantumBinomialAt D i (m - 1 - s) (D.serreLength i j - 1 - s)) •
          (specializedDividedF D R i s * specializedDividedF D R j 1 *
            specializedDividedF D R i (m - s)) := by
  simp only [specializedDividedF_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine one_tmul_eq_sum_smul D R ?_
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D (FractionRing ℤ[T;T⁻¹])
  simpa [quantumDividedPower_one (hv j).sub_inv_ne_zero] using
    quantumDividedPower_f_mul_f_eq_sum (D := D) hij hm (quantumFactorial_ne_zero (hv i) m)

end Specialization

end TauCeti.QuantizedEnvelopingAlgebra
