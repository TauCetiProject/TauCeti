/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.JointResidues

/-!
# Examples of joint residue laws

All examples use the uniform probability measure on `{1, …, N}` and the moduli `![2, 3]` or
`![4, 9]`, indexed by `Fin 2`.

* For `N = 5` and moduli `2, 3` the residue pair `(0, 0)` has probability `0`, since no sample
  point is divisible by `6`, while `(1, 1)` has probability `1 / 5`. The absolute errors against
  `1 / 6` sum to `1 / 3`.
* For `N = 6` and moduli `2, 3`, and for `N = 36` and moduli `4, 9`, the sample covers a complete
  period and every residue pair is equally likely; the moduli need not be prime.
* For `N = 2` and moduli `4, 9` the absolute errors sum to `17 / 9 = 2 (1 - 2 / 36)`.
* For the empty family of moduli the single residue tuple has probability `1`.
-/

public section

open MeasureTheory TauCeti.Probability

open scoped Function -- for the `on` notation in `Pairwise (Nat.Coprime on q)`

namespace TauCeti.JointResiduesExamples

/-- The moduli `2` and `3` are positive. -/
local instance neZero_two_three (i : Fin 2) : NeZero (![2, 3] i) :=
  ⟨by fin_cases i <;> decide⟩

/-- The moduli `4` and `9` are positive. -/
local instance neZero_four_nine (i : Fin 2) : NeZero (![4, 9] i) :=
  ⟨by fin_cases i <;> decide⟩

/-- The moduli `2` and `3` are coprime. -/
theorem pairwise_coprime_two_three : Pairwise (Nat.Coprime on ![2, 3]) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The moduli `4` and `9` are coprime. -/
theorem pairwise_coprime_four_nine : Pairwise (Nat.Coprime on ![4, 9]) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

-- For `N = 5` no sample point is divisible by both `2` and `3`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real
    {n | ∀ i, (n : ZMod (![2, 3] i)) = (0 : ∀ i, ZMod (![2, 3] i)) i} = 0 := by
  rw [empiricalMeasure_add_one_real_forall_natCast_eq pairwise_coprime_two_three, map_zero,
    ite_eq_right (by decide)]
  simp [Fin.prod_univ_two]

-- For `N = 5` the residue pair `(1, 1)` modulo `(2, 3)` is hit only at `1`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real
    {n | ∀ i, (n : ZMod (![2, 3] i)) = (1 : ∀ i, ZMod (![2, 3] i)) i} = 1 / 5 := by
  rw [empiricalMeasure_add_one_real_forall_natCast_eq pairwise_coprime_two_three, map_one]
  simp [Fin.prod_univ_two]
  norm_num

-- For `N = 5` and moduli `2, 3` the absolute errors sum to `1 / 3`.
example : ∑ a : ∀ i, ZMod (![2, 3] i),
    |(empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | ∀ i, (n : ZMod (![2, 3] i)) = a i} -
      ∏ i, ((![2, 3] i : ℕ) : ℝ)⁻¹| = 1 / 3 := by
  rw [sum_abs_empiricalMeasure_add_one_real_forall_natCast_eq_sub_prod_inv
    pairwise_coprime_two_three]
  simp [Fin.prod_univ_two]
  norm_num

-- For `N = 6` the sample covers a complete period modulo `2` and `3`.
example (a : ∀ i, ZMod (![2, 3] i)) :
    (empiricalMeasure (· + 1) 5 : Measure ℕ).real {n | ∀ i, (n : ZMod (![2, 3] i)) = a i} =
      1 / 6 := by
  rw [empiricalMeasure_add_one_real_forall_natCast_eq_of_dvd pairwise_coprime_two_three
    (by simp [Fin.prod_univ_two])]
  simp [Fin.prod_univ_two]
  norm_num

-- For `N = 36` the sample covers a complete period modulo the composite moduli `4` and `9`.
example (a : ∀ i, ZMod (![4, 9] i)) :
    (empiricalMeasure (· + 1) 35 : Measure ℕ).real {n | ∀ i, (n : ZMod (![4, 9] i)) = a i} =
      1 / 36 := by
  rw [empiricalMeasure_add_one_real_forall_natCast_eq_of_dvd pairwise_coprime_four_nine
    (by simp [Fin.prod_univ_two])]
  simp [Fin.prod_univ_two]
  norm_num

-- For `N = 2` and moduli `4, 9` the absolute errors sum to `17 / 9`, close to the maximum `2`.
example : ∑ a : ∀ i, ZMod (![4, 9] i),
    |(empiricalMeasure (· + 1) 1 : Measure ℕ).real {n | ∀ i, (n : ZMod (![4, 9] i)) = a i} -
      ∏ i, ((![4, 9] i : ℕ) : ℝ)⁻¹| = 17 / 9 := by
  rw [sum_abs_empiricalMeasure_add_one_real_forall_natCast_eq_sub_prod_inv
    pairwise_coprime_four_nine]
  simp [Fin.prod_univ_two]
  norm_num

-- For the empty family of moduli the single residue tuple has probability `1`.
example (q : Fin 0 → ℕ) [∀ i, NeZero (q i)] (m : ℕ) (a : ∀ i, ZMod (q i)) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i, (n : ZMod (q i)) = a i} = 1 := by
  rw [empiricalMeasure_add_one_real_forall_natCast_eq_of_dvd (fun i => i.elim0) (by simp)]
  simp

end TauCeti.JointResiduesExamples
