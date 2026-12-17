/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Eulerian numbers and Stirling numbers of the second kind

Worpitzky's identity `xⁿ = ∑ₖ A(n, k) C(x + k, n)` in the symmetric form, and the resulting
expression of the Stirling numbers of the second kind through the Eulerian numbers.

## Main results

* `TauCeti.pow_eq_sum_eulerianNumber_mul_add_choose` — Worpitzky's identity
  `xⁿ = ∑ₖ A(n, k) C(x + k, n)` for `x : ℕ`.
* `TauCeti.pow_eq_sum_sum_eulerianNumber_mul_choose_mul_choose` — the expansion of `xⁿ` in the
  binomial basis `C(x, j)` with coefficients `∑ₖ A(n, k) C(k, n - j)`.
* `TauCeti.X_pow_eq_sum_sum_eulerianNumber_mul_choose_mul_descPochhammer` — the same expansion
  of `Xⁿ` as a polynomial over a field of characteristic zero, in the falling-factorial basis.
* `TauCeti.factorial_mul_stirlingSecond_eq_sum_eulerianNumber` — for `m ≤ n`,
  `m! S(n, m) = ∑ₖ A(n, k) C(k, n - m)`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  §6.2, (6.37) and (6.39).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- **Worpitzky's identity**, symmetric form: `xⁿ = ∑ₖ A(n, k) C(x + k, n)` for `x : ℕ`
(Graham–Knuth–Patashnik, (6.37)). It follows from
`TauCeti.add_one_pow_eq_sum_eulerianNumber_mul_choose` by the symmetry of the Eulerian numbers. -/
theorem pow_eq_sum_eulerianNumber_mul_add_choose (n x : ℕ) :
    x ^ n = ∑ k ∈ range (n + 1), eulerianNumber n k * (x + k).choose n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [sum_range_succ']
    simp [eulerianNumber_eq_zero_of_sub_one_lt]
  rw [sum_range_succ, eulerianNumber_eq_zero_of_le hn le_rfl, zero_mul, add_zero]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_pow hn.ne']
    refine (sum_eq_zero fun k hk => ?_).symm
    rw [zero_add, Nat.choose_eq_zero_of_lt (mem_range.1 hk), mul_zero]
  obtain ⟨q, rfl⟩ : ∃ q, x = q + 1 := ⟨x - 1, by omega⟩
  rw [add_one_pow_eq_sum_eulerianNumber_mul_choose n q,
    ← sum_range_reflect (fun k => eulerianNumber n k * (q + 1 + k).choose n) n]
  have h1 : ∑ j ∈ range (q + 1), eulerianNumber n j * (n + q - j).choose n =
      ∑ j ∈ range (n + q + 1), eulerianNumber n j * (n + q - j).choose n :=
    sum_subset (range_subset_range.2 (by omega)) fun j hj hjq => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj hjq; omega), mul_zero]
  have h2 : ∑ j ∈ range n, eulerianNumber n j * (n + q - j).choose n =
      ∑ j ∈ range (n + q + 1), eulerianNumber n j * (n + q - j).choose n :=
    sum_subset (range_subset_range.2 (by omega)) fun j _ hjn => by
      rw [eulerianNumber_eq_zero_of_le hn (by rw [mem_range] at hjn; omega), zero_mul]
  rw [h1, ← h2]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [eulerianNumber_symm (n := n) (q := j) hj]
  congr 2
  omega

/-- The expansion of `xⁿ` in the binomial basis: `xⁿ = ∑ⱼ (∑ₖ A(n, k) C(k, n - j)) C(x, j)` for
`x : ℕ`, by Worpitzky's identity and Vandermonde's convolution. -/
theorem pow_eq_sum_sum_eulerianNumber_mul_choose_mul_choose (n x : ℕ) :
    x ^ n = ∑ j ∈ range (n + 1),
      (∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j)) * x.choose j := by
  rw [pow_eq_sum_eulerianNumber_mul_add_choose]
  simp_rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

/-- The expansion of `Xⁿ` in the falling-factorial basis over a field of characteristic zero, with
the Eulerian coefficients `(∑ₖ A(n, k) C(k, n - j)) / j!`. -/
theorem X_pow_eq_sum_sum_eulerianNumber_mul_choose_mul_descPochhammer {K : Type*} [Field K]
    [CharZero K] (n : ℕ) :
    (X ^ n : K[X]) = ∑ j ∈ range (n + 1),
      C (((∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j) : ℕ) : K) /
        (j.factorial : K)) * descPochhammer K j := by
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → K)) Nat.cast_injective fun x => ?_)
  simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have h := congrArg (Nat.cast : ℕ → K) (pow_eq_sum_sum_eulerianNumber_mul_choose_mul_choose n x)
  push_cast at h ⊢
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  have hf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [← mul_assoc, div_mul_cancel₀ _ hf]

/-- **Eulerian to Stirling**: for `m ≤ n`, `m! S(n, m) = ∑ₖ A(n, k) C(k, n - m)`
(Graham–Knuth–Patashnik, (6.39)). Both sides are the `m`-th coordinate of `Xⁿ` in the
falling-factorial basis, computed from `TauCeti.X_pow_eq_sum_stirlingSecond_mul_descPochhammer`
and from Worpitzky's identity. -/
theorem factorial_mul_stirlingSecond_eq_sum_eulerianNumber {n m : ℕ} (hmn : m ≤ n) :
    m.factorial * Nat.stirlingSecond n m =
      ∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - m) := by
  have h1 := eq_sum_coeff_mul_stirlingSecond (N := n) (c := fun j => (Nat.stirlingSecond n j : ℚ))
    (f := X ^ n) (by simpa using X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R := ℚ) n) hmn
  have h2 := eq_sum_coeff_mul_stirlingSecond (N := n)
    (c := fun j => ((∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j) : ℕ) : ℚ) /
      (j.factorial : ℚ)) (f := X ^ n)
    (X_pow_eq_sum_sum_eulerianNumber_mul_choose_mul_descPochhammer n) hmn
  have h3 := h1.trans h2.symm
  have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [eq_div_iff hf] at h3
  exact_mod_cast (mul_comm _ _).trans h3

end TauCeti
