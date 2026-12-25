/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.QuantumInteger.Lucas.EvenOrder

import Mathlib.Tactic
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Quantum integers and binomials at roots of unity: checks

These are checks of quantum integers, quantum factorials and quantum binomials at roots of unity.

* At `q = i` in `ℂ`, `[2]_i = i + i⁻¹ = 0`, so `[2]_i! = 0` and `i` is not a generic quantum
  parameter. The non-symmetric integer `1 + q²` is `q [2]_q` if `q ≠ 0` and `q² ≠ 1`; it also
  vanishes at `q = i`, but at `q = 2` it is `5`, while `[2]_2 = 5/2`.
* At a primitive fifth root of unity `ζ`, `[5 choose 1]_ζ = [5]_ζ = 0`, which agrees with the
  side `[0 choose 1]_ζ (1 choose 0) = 0` of the quantum Lucas theorem.
* The values `[n choose r]_ζ` for `n, r ≤ 2l` at a primitive `2l`-th root of unity
  `ζ` in any field, for `l = 2` and `l = 3`. The tables are computed from the Pascal recurrence.
  The quantum Lucas theorem gives the same values for all `n` and `r`, by
  `TauCeti.quantumBinomial_mul_add_mul_add_of_isPrimitiveRoot_two_mul`.
-/

public section

namespace TauCeti.QuantumIntegerChecks

/-! ### The parameter `q = i` -/

/-- `[2]_i = 0`. -/
theorem quantumInteger_I_two : quantumInteger Complex.I 2 = 0 := by
  have h : Complex.I - Complex.I⁻¹ ≠ 0 := by simp [← two_mul]
  simp [quantumInteger_two h]

/-- `[2]_i! = 0`. -/
theorem quantumFactorial_I_two : quantumFactorial Complex.I 2 = 0 :=
  quantumFactorial_eq_zero_iff.2 ⟨1, one_lt_two, by simpa using quantumInteger_I_two⟩

/-- `i` is not a generic quantum parameter. -/
theorem not_isGenericQuantumParameter_I : ¬ IsGenericQuantumParameter Complex.I := fun h ↦
  quantumFactorial_ne_zero h 2 quantumFactorial_I_two

/-- The non-symmetric integer `1 + q²` is `q [2]_q` when `q² ≠ 1` and `q ≠ 0`, that is, when
`q - q⁻¹ ≠ 0`. -/
example {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) : 1 + q ^ 2 = q * quantumInteger q 2 := by
  simpa [Finset.sum_range_succ] using sum_range_pow_two_mul_eq_pow_mul_quantumInteger hq 1

/-- `1 + q²` vanishes at `q = i`. At `q = 2` it is `5`, while `[2]_2 = 5/2`. -/
example : 1 + Complex.I ^ 2 = 0 ∧ (1 + 2 ^ 2 : ℚ) = 5 ∧ quantumInteger (2 : ℚ) 2 = 5 / 2 := by
  refine ⟨by simp, by norm_num, ?_⟩
  rw [quantumInteger_two (by norm_num)]
  norm_num

/-! ### A primitive fifth root of unity -/

/-- At a primitive fifth root of unity `ζ`, `[5 choose 1]_ζ`, `[5]_ζ` and the side
`[0 choose 1]_ζ (1 choose 0)` of the quantum Lucas theorem all vanish. -/
example {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    quantumBinomial ζ 5 1 = 0 ∧ quantumInteger ζ 5 = 0 ∧
      quantumBinomial ζ 0 1 * (Nat.choose 1 0 : K) = 0 := by
  have h2 : IsPrimitiveRoot (ζ ^ 2) 5 := hζ.pow_of_coprime 2 (by norm_num)
  exact ⟨quantumBinomial_eq_zero_of_dvd_of_not_dvd h2 dvd_rfl (by norm_num),
    (quantumInteger_eq_zero_iff_dvd (hζ.ne_zero (by norm_num)) h2 5).2 (by norm_num), by simp⟩

/-! ### Tables at primitive roots of unity of order `4` and `6` -/

variable {K : Type*} [Field K] {ζ : K}

/-- The values `[n choose r]_ζ`, `n, r ≤ 4`, at a primitive fourth root of unity `ζ`, computed from
the Pascal recurrence. The row index is `n` and the column index is `r`. -/
theorem quantumBinomial_table_four (hζ : IsPrimitiveRoot ζ 4) :
    (Matrix.of fun n r : Fin 5 ↦ quantumBinomial ζ n r) =
      !![1, 0, 0, 0, 0;
         1, 1, 0, 0, 0;
         1, 0, 1, 0, 0;
         1, -1, -1, 1, 0;
         1, 0, 2, 0, 1] := by
  have hinv := hζ.inv_eq_neg
  have h2 := hζ.sq_eq_neg_one
  ext n r
  fin_cases n <;> fin_cases r <;>
    simp [quantumBinomial_succ_succ, hinv] <;> grind

/-- The values `[n choose r]_ζ`, `n, r ≤ 6`, at a primitive sixth root of unity `ζ`, computed from
the Pascal recurrence. The row index is `n` and the column index is `r`. -/
theorem quantumBinomial_table_six (hζ : IsPrimitiveRoot ζ 6) :
    (Matrix.of fun n r : Fin 7 ↦ quantumBinomial ζ n r) =
      !![1, 0, 0, 0, 0, 0, 0;
         1, 1, 0, 0, 0, 0, 0;
         1, 1, 1, 0, 0, 0, 0;
         1, 0, 0, 1, 0, 0, 0;
         1, -1, 0, -1, 1, 0, 0;
         1, -1, 1, 1, -1, 1, 0;
         1, 0, 0, -2, 0, 0, 1] := by
  have hinv := hζ.inv_eq_one_sub
  have h2 := hζ.sq_eq_sub_one
  ext n r
  fin_cases n <;> fin_cases r <;>
    simp [quantumBinomial_succ_succ, hinv] <;> grind

end TauCeti.QuantumIntegerChecks
