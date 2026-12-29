/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Raising an upper and the lower parameter of `₂F₁` together

This file compares `₂F₁(a, b; c; z)` with `₂F₁(a, b + 1; c + 1; z)`. Gauss's relation

`₂F₁(a, b + 1; c + 1; z) - ₂F₁(a, b; c; z) = a (c - b) / (c (c + 1)) z ₂F₁(a + 1, b + 1; c + 2; z)`

is the step from which the continued fractions for ratios of contiguous hypergeometric functions
are built: its right side is again of the same kind, with the roles of `a` and `b` exchanged. For
nonnegative real parameters and argument in `[0, 1)` the series have nonnegative terms, and
comparing them term by term bounds the growth of `₂F₁` under this shift.

## Main results

* `TauCeti.ordinaryHypergeometric_add_one_add_one_sub`: Gauss's relation above.
* `TauCeti.ordinaryHypergeometricCoefficient_add_one_add_one_sub`,
  `TauCeti.mul_ordinaryHypergeometricCoefficient_add_one_add_one`: the difference and the ratio of
  the coefficients of `₂F₁(a, b + 1; c + 1; ·)` and `₂F₁(a, b; c; ·)`.
* `TauCeti.mul_ordinaryHypergeometric_add_one_add_one_le`:
  `b ₂F₁(a, b + 1; c + 1; x) ≤ c ₂F₁(a, b; c; x)` for `a ≥ 0`, `0 ≤ b ≤ c`, `0 ≤ x < 1`.
* `TauCeti.mul_ordinaryHypergeometric_add_one_add_one_add_two_le`:
  `a b ₂F₁(a + 1, b + 1; c + 2; x) ≤ c (c + 1) ₂F₁(a, b; c; x)` for `0 ≤ a ≤ c + 1`, `0 ≤ b ≤ c`,
  `0 ≤ x < 1`.

## References

* C. F. Gauss, *Disquisitiones generales circa seriem infinitam*, 1813.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland, W. B. Jones, *Handbook of Continued Fractions
  for Special Functions*, Springer, 2008, §15.3.
-/

public section

namespace TauCeti

section Coefficient

variable {K : Type*} [Field K]

/-- The coefficient form of Gauss's relation `TauCeti.ordinaryHypergeometric_add_one_add_one_sub`:
if `c` is none of `0, -1, …, -(n + 1)`, the coefficients of index `n + 1` of
`₂F₁(a, b + 1; c + 1; ·)` and `₂F₁(a, b; c; ·)` differ by `a (c - b) / (c (c + 1))` times the
coefficient of index `n` of `₂F₁(a + 1, b + 1; c + 2; ·)`. -/
theorem ordinaryHypergeometricCoefficient_add_one_add_one_sub [CharZero K] (a b : K) {c : K} {n : ℕ}
    (hc : ∀ k ≤ n + 1, c ≠ -(k : K)) :
    ordinaryHypergeometricCoefficient a (b + 1) (c + 1) (n + 1) -
        ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * (c - b) / (c * (c + 1)) *
        ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 2) n := by
  have hc0 : c ≠ 0 := by simpa using hc 0 (Nat.zero_le _)
  have hc10 : c + 1 ≠ 0 := fun h => hc 1 (by omega) (by simpa using eq_neg_of_add_eq_zero_left h)
  have hcn : c + 1 + n ≠ 0 := fun h => hc (n + 1) le_rfl
    (eq_neg_of_add_eq_zero_left (by push_cast; linear_combination h))
  have hP : (ascPochhammer K n).eval (c + 2) ≠ 0 := by
    have h : (ascPochhammer K (n + 2)).eval c ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, hk, hkc⟩
      exact hc k (by omega) (by rw [hkc, neg_neg])
    exact_mod_cast ascPochhammer_eval_add_ne_zero_of_add_le (i := 2) (by omega) h
  have hf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : c + 1 + 1 = c + 2 := by ring
  -- `(c + 1)ₙ = (c + 1) (c + 2)ₙ / (c + 1 + n)`
  have hshift : (ascPochhammer K n).eval (c + 1) =
      (c + 1) * (ascPochhammer K n).eval (c + 2) / (c + 1 + n) := by
    rw [eq_div_iff hcn, ← ascPochhammer_eval_succ, h2]
  simp only [ordinaryHypergeometricCoefficient_eq_div, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, ascPochhammer_succ_eval_left n a, ascPochhammer_succ_eval_left n b,
    ascPochhammer_succ_eval_left n c, ascPochhammer_succ_eval_left n (c + 1),
    ascPochhammer_succ_eval n (b + 1), h2, hshift]
  field_simp
  ring

/-- If `c` is none of `0, -1, …, -n`, the coefficients `cₙ'` of `₂F₁(a, b + 1; c + 1; ·)` and `cₙ`
of `₂F₁(a, b; c; ·)` satisfy `b (c + n) cₙ' = c (b + n) cₙ`. -/
theorem mul_ordinaryHypergeometricCoefficient_add_one_add_one (a b : K) {c : K} {n : ℕ}
    (hc : ∀ k ≤ n, c ≠ -(k : K)) :
    b * (c + n) * ordinaryHypergeometricCoefficient a (b + 1) (c + 1) n =
      c * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  have h : (ascPochhammer K (n + 1)).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkc⟩
    exact hc k (by omega) (by rw [hkc, neg_neg])
  have hP := ascPochhammer_eval_ne_zero_of_le n.le_succ h
  have hP1 : (ascPochhammer K n).eval (c + 1) ≠ 0 := by
    exact_mod_cast ascPochhammer_eval_add_ne_zero_of_add_le (i := 1) (by omega) h
  have key : b * (c + n) * ((ascPochhammer K n).eval (b + 1) / (ascPochhammer K n).eval (c + 1)) =
      c * (b + n) * ((ascPochhammer K n).eval b / (ascPochhammer K n).eval c) := by
    field_simp
    linear_combination (ascPochhammer K n).eval c * (c + n) * ascPochhammer_eval_succ n b -
      (ascPochhammer K n).eval b * (b + n) * ascPochhammer_eval_succ n c
  -- The factor `(a)ₙ / n!` is common to both sides, so `n!` need not be invertible.
  simp only [ordinaryHypergeometricCoefficient]
  linear_combination (n.factorial : K)⁻¹ * (ascPochhammer K n).eval a * key

end Coefficient

/-- **Gauss's relation for raising an upper and the lower parameter.** On the open unit ball of a
complete normed division algebra, if `c` is not a nonpositive integer, the difference
`₂F₁(a, b + 1; c + 1; z) - ₂F₁(a, b; c; z)` is `a (c - b) / (c (c + 1)) z` times
`₂F₁(a + 1, b + 1; c + 2; z)`. -/
theorem ordinaryHypergeometric_add_one_add_one_sub {𝕂 𝔸 : Type*} [RCLike 𝕂]
    [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (a b : 𝕂) {c : 𝕂}
    (hc : ∀ k : ℕ, c ≠ -k) {z : 𝔸} (hz : ‖z‖ < 1) :
    ₂F₁ a (b + 1) (c + 1) z - ₂F₁ a b c z =
      (a * (c - b) / (c * (c + 1))) • (z * ₂F₁ (a + 1) (b + 1) (c + 2) z) := by
  have h := (hasSum_ordinaryHypergeometric a (b + 1) (c + 1) hz).sub
    (hasSum_ordinaryHypergeometric a b c hz)
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_zero,
    Polynomial.eval_one, sub_self, sub_zero] at h
  simp only [← ordinaryHypergeometricCoefficient_eq_div, ← sub_smul,
    ordinaryHypergeometricCoefficient_add_one_add_one_sub a b fun k _ => hc k] at h
  refine h.unique ((((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 2) hz).mul_left
    z).const_smul _).congr_fun fun n => ?_)
  rw [mul_smul_comm, ← pow_succ', smul_smul]

section Real

variable {a b c x : ℝ}

/-- For `a ≥ 0`, `0 ≤ b ≤ c` and `0 ≤ x < 1`,
`b ₂F₁(a, b + 1; c + 1; x) ≤ c ₂F₁(a, b; c; x)`. The inequality holds coefficient by coefficient,
because `(b + n)/(c + n) ≤ 1`. -/
theorem mul_ordinaryHypergeometric_add_one_add_one_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : b * ₂F₁ a (b + 1) (c + 1) x ≤ c * ₂F₁ a b c x := by
  have hc := hb.trans hbc
  rcases hc.eq_or_lt with rfl | hc'
  · simp [le_antisymm hbc hb]
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  refine hasSum_le (fun n => ?_) ((hasSum_ordinaryHypergeometric a (b + 1) (c + 1) hx).mul_left b)
    ((hasSum_ordinaryHypergeometric a b c hx).mul_left c)
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc b (ordinaryHypergeometricCoefficient _ _ _ _),
    ← mul_assoc c]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
  have hcn : 0 < c + n := by positivity
  refine le_of_mul_le_mul_left ?_ hcn
  have h := mul_ordinaryHypergeometricCoefficient_add_one_add_one a b
    (n := n) fun k _ => Real.ne_neg_natCast_of_pos hc' k
  have h0 := mul_nonneg hc (ordinaryHypergeometricCoefficient_nonneg ha hb hc n)
  linarith [mul_le_mul_of_nonneg_right (add_le_add_left hbc (n : ℝ)) h0]

/-- For `0 ≤ a ≤ c + 1`, `0 ≤ b ≤ c` and `0 ≤ x < 1`,
`a b ₂F₁(a + 1, b + 1; c + 2; x) ≤ c (c + 1) ₂F₁(a, b; c; x)`: raise `b` and `c`, then `a` and
`c + 1`, by `TauCeti.mul_ordinaryHypergeometric_add_one_add_one_le`. -/
theorem mul_ordinaryHypergeometric_add_one_add_one_add_two_le (ha : 0 ≤ a) (hac : a ≤ c + 1)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    a * b * ₂F₁ (a + 1) (b + 1) (c + 2) x ≤ c * (c + 1) * ₂F₁ a b c x := by
  have h₁ := mul_ordinaryHypergeometric_add_one_add_one_le ha hb hbc hx0 hx1
  have h₂ := mul_ordinaryHypergeometric_add_one_add_one_le (add_nonneg hb zero_le_one) ha hac
    hx0 hx1
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_symm (b + 1) a,
    show c + 1 + 1 = c + 2 by ring] at h₂
  linarith [mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ c + 1)]

end Real

end TauCeti
