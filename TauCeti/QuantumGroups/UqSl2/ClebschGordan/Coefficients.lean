/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

/-!
# Closed formulas for the quantum Clebsch–Gordan highest vectors

The normalized coefficients of the signed ladder tensor highest vectors are ratios of
quantum factorials, or equivalently of symmetric quantum binomial coefficients. These
formulas give the coordinates of each highest vector directly, without iterating its
recurrence or assuming a tensor decomposition.

The factorial solution follows A. Virelizier, *Quantum groups*, Section 4.1, printed
page 14. His positive type-1 ladder basis and quantum integers are rescaled to the native
symmetric convention, and the leading coefficient is normalized to one. The right sign
contributes `(-δ)^i`; the left sign cancels in the highest-vector recurrence. The closed
formulas use a generic complex parameter, so the factorial denominators are nonzero. The
zero-tail lemma holds at every parameter.
-/

public noncomputable section

open Finset TauCeti.BialgebraModule TauCeti.UqSl2.LadderModule

namespace TauCeti.UqSl2

variable {q : ℂ}

/-- The normalized Clebsch–Gordan coefficients in factorial form. The bounds ensure that
both descending and ascending factorial indices have their intended integer values. -/
theorem clebschGordanCoeff_eq_quantumFactorial (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (δ : ℤˣ) {j i : ℕ} (hj : j ≤ n) (hi : i ≤ m) :
    clebschGordanCoeff q m n δ j i =
      (-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
        (quantumFactorial q (n - j + i) * quantumFactorial q (m - i)) /
          (quantumFactorial q (n - j) * quantumFactorial q m) := by
  induction i with
  | zero => simp [quantumFactorial_ne_zero hq]
  | succ i ih =>
    have hden := quantumInteger_ne_zero hq (r := (m : ℤ) - i) (by omega)
    have hmfac := quantumFactorial_succ q (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at hmfac
    have hnfac := quantumFactorial_succ q (n - j + i)
    have hcastn : ((n - j + i : ℕ) : ℤ) + 1 = (n : ℤ) - j + i + 1 := by omega
    have hcastm : ((m - (i + 1) : ℕ) : ℤ) + 1 = (m : ℤ) - i := by omega
    rw [hcastn] at hnfac
    rw [hcastm] at hmfac
    have hexp : ((i + 1 : ℕ) : ℤ) * m - (i + 1 : ℕ) * ((i + 1 : ℕ) - (1 : ℤ)) =
        ((i : ℤ) * m - i * (i - 1)) + ((m : ℤ) - 2 * i) := by push_cast; ring
    rw [clebschGordanCoeff_succ, ih (by omega),
      show n - j + (i + 1) = n - j + i + 1 by omega, hnfac, hmfac, hexp,
      zpow_add₀ hq.ne_zero, pow_succ]
    field_simp [quantumFactorial_ne_zero hq, hden]

/-- The normalized coefficients vanish once the left ladder index is exceeded.
This uses the defining division-by-zero convention and holds at every parameter. -/
theorem clebschGordanCoeff_eq_zero_of_lt {m n : ℕ} {δ : ℤˣ} {j i : ℕ} (hi : m < i) :
    clebschGordanCoeff q m n δ j i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [clebschGordanCoeff_succ]
    by_cases h : m < i
    · rw [ih h, mul_zero]
    · have him : i = m := by omega
      subst i
      simp

/-- The normalized coefficients are ratios of symmetric quantum binomial coefficients.
The zero denominator beyond the left ladder makes this valid for every `i`. -/
theorem clebschGordanCoeff_eq_quantumBinomial (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (δ : ℤˣ) {j i : ℕ} (hj : j ≤ n) :
    clebschGordanCoeff q m n δ j i =
      (-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
        quantumBinomial q (n - j + i) i / quantumBinomial q m i := by
  by_cases hi : i ≤ m
  · rw [clebschGordanCoeff_eq_quantumFactorial hq m n δ hj hi,
      quantumBinomial_eq_div (quantumFactorial_ne_zero hq _) (by omega : i ≤ n - j + i),
      quantumBinomial_eq_div (quantumFactorial_ne_zero hq _) hi]
    simp only [Nat.add_sub_cancel_right]
    field_simp [quantumFactorial_ne_zero hq]
  · rw [clebschGordanCoeff_eq_zero_of_lt (by omega : m < i),
      quantumBinomial_eq_zero_of_lt q (by omega : m < i)]
    simp

variable [Fact (q ≠ 0)]

/-- An explicit symmetric quantum-binomial formula for the signed tensor highest vector.
For `j ≤ m`, `e_smul_clebschGordanVector` makes it an `E`-annihilated vector of weight
`εδ q^(m+n-2j)` without assuming a Clebsch–Gordan decomposition. -/
theorem clebschGordanVector_eq_sum_quantumBinomial (hq : IsGenericQuantumParameter q)
    (m : ℕ) (ε : ℤˣ) (n : ℕ) (δ : ℤˣ) {j : ℕ} (hjn : j ≤ n) :
    clebschGordanVector q m ε n δ j = ∑ i ∈ range (j + 1),
      ((-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
        quantumBinomial q (n - j + i) i / quantumBinomial q m i) •
          tmul ℂ (UqSl2 q) (vec q m ε i) (vec q n δ (j - i)) := by
  rw [clebschGordanVector_def]
  exact sum_congr rfl fun i _ ↦ by
    rw [clebschGordanCoeff_eq_quantumBinomial hq m n δ hjn]

end TauCeti.UqSl2
