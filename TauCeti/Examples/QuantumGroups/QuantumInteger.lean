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

/-!
# Quantum integers and binomials at roots of unity: checks

These are checks from §0.2 and §0.3 of the roadmap QuantumEnvelopingAlgebras.

* §0.2: at `q = i` in `ℂ`, `[2]_i = i + i⁻¹ = 0`, so `[2]_i! = 0` and `i` is not a generic quantum
  parameter. The non-symmetric integer `1 + q²` is `q [2]_q` if `q ≠ 0` and `q² ≠ 1`; it also
  vanishes at `q = i`, but at `q = 2` it is `5`, while `[2]_2 = 5/2`.
* §0.3: at a primitive fifth root of unity `ζ`, `[5 choose 1]_ζ = [5]_ζ = 0`, which agrees with the
  side `[0 choose 1]_ζ (1 choose 0) = 0` of the quantum Lucas theorem.
* §0, Examples: the values `[n choose r]_ζ` for `n, r ≤ 2l` at a primitive `2l`-th root of unity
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
theorem one_add_sq_eq_mul_quantumInteger_two {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) :
    1 + q ^ 2 = q * quantumInteger q 2 := by
  have := ne_zero_of_sub_inv_ne_zero hq
  rw [quantumInteger_two hq]
  field_simp
  ring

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

private theorem inv_eq_neg (hζ : IsPrimitiveRoot ζ 4) : ζ⁻¹ = -ζ ∧ ζ ^ 2 = -1 := by
  have h2 : ζ ^ 2 = -1 := (hζ.pow (b := 2) (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  exact ⟨inv_eq_of_mul_eq_one_right (by linear_combination -h2), h2⟩

private theorem inv_eq_one_sub (hζ : IsPrimitiveRoot ζ 6) : ζ⁻¹ = 1 - ζ ∧ ζ ^ 2 = ζ - 1 := by
  have h3 : ζ ^ 3 = -1 := (hζ.pow (b := 2) (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  have h1 : ζ + 1 ≠ 0 := fun h ↦ hζ.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num) (by
    linear_combination (ζ - 1) * h)
  have h2 : ζ ^ 2 = ζ - 1 := by
    have := (mul_eq_zero.1 (show (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 by linear_combination h3))
    linear_combination this.resolve_left h1
  exact ⟨inv_eq_of_mul_eq_one_right (by linear_combination -h2), h2⟩

/-- The values `[n choose r]_ζ`, `n, r ≤ 4`, at a primitive fourth root of unity `ζ`, computed from
the Pascal recurrence. The row index is `n` and the column index is `r`. -/
theorem quantumBinomial_table_four (hζ : IsPrimitiveRoot ζ 4) :
    (Matrix.of fun n r : Fin 5 ↦ quantumBinomial ζ n r) =
      !![1, 0, 0, 0, 0;
         1, 1, 0, 0, 0;
         1, 0, 1, 0, 0;
         1, -1, -1, 1, 0;
         1, 0, 2, 0, 1] := by
  obtain ⟨hinv, h2⟩ := inv_eq_neg hζ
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
  obtain ⟨hinv, h2⟩ := inv_eq_one_sub hζ
  ext n r
  fin_cases n <;> fin_cases r <;>
    simp [quantumBinomial_succ_succ, hinv] <;> grind

end TauCeti.QuantumIntegerChecks
