/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Worpitzky's identity in symmetric form

Worpitzky's identity `xⁿ = ∑ₖ A(n, k) C(x + k, n)` for the Eulerian numbers, and the resulting
expansions of `xⁿ` in the binomial basis and of `Xⁿ` in the falling-factorial basis.

## Main results

* `TauCeti.pow_eq_sum_eulerianNumber_mul_add_choose` — Worpitzky's identity
  `xⁿ = ∑ₖ A(n, k) C(x + k, n)` for `x : ℕ`.
* `TauCeti.pow_eq_sum_sum_eulerianNumber_mul_choose_mul_choose` — the expansion of `xⁿ` in the
  binomial basis `C(x, j)` with coefficients `∑ₖ A(n, k) C(k, n - j)`.
* `TauCeti.X_pow_eq_sum_sum_eulerianNumber_mul_choose_div_factorial_mul_descPochhammer` — the
  same expansion of `Xⁿ` as a polynomial over a division ring of characteristic zero, in the
  falling-factorial basis.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  §6.2, (6.37).

Worpitzky's identity was formalized earlier, for binomial rings, by B. Braams in `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/Stirling/Eulerian.lean`
(`COMB.pow_eq_sum_eulerian_mul_choose`).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- **Worpitzky's identity**, symmetric form: `xⁿ = ∑ₖ A(n, k) C(x + k, n)` for `x : ℕ`
(Graham–Knuth–Patashnik, (6.37)). This is the reflected form of
`TauCeti.add_one_pow_eq_sum_eulerianNumber_mul_choose`. -/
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
`x : ℕ`. -/
theorem pow_eq_sum_sum_eulerianNumber_mul_choose_mul_choose (n x : ℕ) :
    x ^ n = ∑ j ∈ range (n + 1),
      (∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j)) * x.choose j := by
  rw [pow_eq_sum_eulerianNumber_mul_add_choose]
  simp_rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

/-- The expansion of `Xⁿ` in the falling-factorial basis over a division ring of characteristic
zero, with the Eulerian coefficients `(∑ₖ A(n, k) C(k, n - j)) / j!`. -/
theorem X_pow_eq_sum_sum_eulerianNumber_mul_choose_div_factorial_mul_descPochhammer {K : Type*}
    [DivisionRing K] [CharZero K] (n : ℕ) :
    (X ^ n : K[X]) = ∑ j ∈ range (n + 1),
      C (((∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j) : ℕ) : K) /
        (j.factorial : K)) * descPochhammer K j := by
  have hℚ : (X ^ n : ℚ[X]) = ∑ j ∈ range (n + 1),
      C (((∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j) : ℕ) : ℚ) /
        (j.factorial : ℚ)) * descPochhammer ℚ j := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun x => ?_)
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    have h := congrArg (Nat.cast : ℕ → ℚ) (pow_eq_sum_sum_eulerianNumber_mul_choose_mul_choose n x)
    push_cast at h ⊢
    rw [h]
    refine sum_congr rfl fun j _ => ?_
    have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    rw [← mul_assoc, div_mul_cancel₀ _ hf]
  have h := congrArg (Polynomial.map (Rat.castHom K)) hℚ
  simp only [Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C,
    descPochhammer_map, map_div₀, map_natCast] at h
  exact h

end TauCeti
