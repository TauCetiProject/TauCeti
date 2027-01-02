/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.Remainder
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Products of factors near `1` and the exponential of a sum

In a commutative Banach algebra, for instance `ℝ` or `ℂ`, if `‖1 + z i‖ ≤ 1` for every
`i ∈ s`, then

```text
‖∏ i ∈ s, (1 + z i) - exp (∑ i ∈ s, z i)‖ ≤ ∑ i ∈ s, ‖z i‖ ^ 2 / 2
```

(`TauCeti.norm_prod_one_add_sub_exp_sum_le`). The number of factors does not enter the bound.
For real factors `1 - p i`, see `Real.abs_prod_one_sub_sub_exp_neg_sum_le`. If all `p i` are equal
to `u`, with `0 ≤ u ≤ 2`, this bounds `exp (-(m * u)) - (1 - u) ^ m` by `m * u ^ 2 / 2`
(`Real.exp_neg_mul_sub_one_sub_pow_le`); `u = t / m` gives a uniform error estimate for bounded
`t ≥ 0`.

## References

* The case of real `z i` between `-1` and `0` is from LML
  (https://github.com/anhhuyalex/LML at commit e91b765fa8654af77bed60ceb34a45c2e8bb05bb,
  Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Analysis/SpecialFunctions/ExpProductApproximation.lean`.
-/

public section

open Finset NormedSpace

namespace TauCeti

/-- **A product of factors in the unit ball is close to the exponential of a sum.** In a commutative
Banach algebra, if `‖1 + z i‖ ≤ 1` for every `i ∈ s`, then `∏ i ∈ s, (1 + z i)` differs from
`exp (∑ i ∈ s, z i)` by at most `∑ i ∈ s, ‖z i‖ ^ 2 / 2`. The norm of `1` is arbitrary. -/
theorem norm_prod_one_add_sub_exp_sum_le {ι A : Type*} [NormedCommRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] (s : Finset ι) {z : ι → A} (hz : ∀ i ∈ s, ‖1 + z i‖ ≤ 1) :
    ‖∏ i ∈ s, (1 + z i) - exp (∑ i ∈ s, z i)‖ ≤ ∑ i ∈ s, ‖z i‖ ^ 2 / 2 := by
  let +nondep : NormedAlgebra ℝ A := normedAlgebraReal A
  -- Multiplication by `exp (∑ i ∈ s, z i)` does not increase the norm.
  have hexp (s : Finset ι) (hz : ∀ i ∈ s, ‖1 + z i‖ ≤ 1) (x : A) :
      ‖exp (∑ i ∈ s, z i) * x‖ ≤ ‖x‖ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      simp only [mem_cons, forall_eq_or_imp] at hz
      rw [sum_cons, exp_add, mul_assoc]
      simpa using (norm_exp_smul_mul_le_of_norm_one_add_le_one hz.1 zero_le_one _).trans (ih hz.2)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    simp only [mem_cons, forall_eq_or_imp] at hz
    rw [prod_cons, sum_cons, sum_cons, exp_add, add_comm (‖z j‖ ^ 2 / 2)]
    -- Compare through `(1 + z j) * exp (∑ i ∈ s, z i)`.
    refine (norm_mul_sub_le_left (1 + z j) _ (exp (∑ i ∈ s, z i)) _).trans (add_le_add ?_ ?_)
    · exact (mul_le_of_le_one_left (norm_nonneg _) hz.1).trans (ih hz.2)
    · have h2 : ‖exp (z j) - (1 + z j)‖ ≤ ‖z j‖ ^ 2 / 2 := by
        simpa [sum_range_succ] using
          norm_exp_sub_sum_range_le_of_forall_norm_pow_mul_exp_smul_le (a := z j) (n := 2)
            fun t ht ↦ by
              rw [mul_comm]
              exact (norm_exp_smul_mul_le_of_norm_one_add_le_one hz.1 ht.1 _).trans
                (norm_pow_le' _ two_pos)
      rw [← sub_mul, mul_comm]
      exact (hexp s hz.2 _).trans (by rwa [norm_sub_rev])

end TauCeti

/-- For real `p i` with `|1 - p i| ≤ 1`, that is, `0 ≤ p i ≤ 2`, the product `∏ i ∈ s, (1 - p i)`
differs from `exp (-∑ i ∈ s, p i)` by at most `∑ i ∈ s, p i ^ 2 / 2`. If the `p i` are probabilities
of independent events, the product is the probability that none of them occurs. -/
theorem Real.abs_prod_one_sub_sub_exp_neg_sum_le {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, |1 - p i| ≤ 1) :
    |∏ i ∈ s, (1 - p i) - Real.exp (-∑ i ∈ s, p i)| ≤ ∑ i ∈ s, p i ^ 2 / 2 := by
  simpa [sub_eq_add_neg, Real.exp_eq_exp_ℝ] using
    TauCeti.norm_prod_one_add_sub_exp_sum_le s (z := fun i ↦ -p i)
      (by simpa [sub_eq_add_neg] using hp)

/-- The error in approximating `exp (-(m * u))` by `(1 - u) ^ m` for `0 ≤ u ≤ 2` is at most
`m * u ^ 2 / 2`. -/
theorem Real.exp_neg_mul_sub_one_sub_pow_le {u : ℝ} (hu : 0 ≤ u) (hu₂ : u ≤ 2) (m : ℕ) :
    Real.exp (-(m * u)) - (1 - u) ^ m ≤ m * u ^ 2 / 2 := by
  have h := Real.abs_prod_one_sub_sub_exp_neg_sum_le (Finset.range m) (p := fun _ ↦ u)
    fun _ _ ↦ abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_sub_comm] at h
  simpa [mul_div_assoc] using (le_abs_self _).trans h
