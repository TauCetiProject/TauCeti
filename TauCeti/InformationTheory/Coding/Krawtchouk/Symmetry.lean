/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Krawtchouk
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic

/-!
# The symmetry of the Krawtchouk values

For words of length `n` over `q` letters, the Krawtchouk values `K_w(j) = krawtchouk q n w j`
satisfy the symmetry

`(q - 1)ʲ C(n, j) K_w(j) = (q - 1)ʷ C(n, w) K_j(w)`,

with no restriction on `w` and `j` (`TauCeti.pow_mul_choose_mul_krawtchouk_comm`). For binary words
it reads `C(n, j) K_w(j) = C(n, w) K_j(w)` (`TauCeti.choose_mul_krawtchouk_two_comm`). It exchanges
the degree and the argument of a Krawtchouk value, so a bound on `K_w` along all arguments
`j` is the same as a bound on all degrees at the fixed argument `w`.

The symmetry is deduced from the symmetry `K_s(x) = K_x(s)` of the hypergeometric Krawtchouk
polynomial `TauCeti.krawtchoukPolynomial` (`TauCeti.krawtchoukPolynomial_comm`), through the
comparison of the two normalizations: for `q ≠ 1` and `s ≤ n`,
`K_x(s) = (q - 1)ˣ C(n, x) K_s(x; (q - 1) / q, n)`
(`TauCeti.krawtchouk_eq_mul_krawtchoukPolynomial`). For `q = 1` both sides of the symmetry are
read off from `K_w(0) = (q - 1)ʷ C(n, w)` (`TauCeti.krawtchouk_zero_right`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland (1977), Chapter 5, §7.
-/

public section

namespace TauCeti

open Finset

/-- The Krawtchouk value at the zero word: `K_w(0) = (q - 1)ʷ C(n, w)`, the number of words of
weight `w`. -/
@[simp]
theorem krawtchouk_zero_right (q n w : ℕ) :
    krawtchouk q n w 0 = (q - 1 : ℤ) ^ w * n.choose w := by
  simp [krawtchouk_def, sum_range_succ']

/-- The coding-theory Krawtchouk value `K_x(s)` in terms of the hypergeometric Krawtchouk
polynomial at `p = (q - 1) / q`: for `q ≠ 1` and `s ≤ n`,
`K_x(s) = (q - 1)ˣ C(n, x) K_s(x; (q - 1) / q, n)`. -/
theorem krawtchouk_eq_mul_krawtchoukPolynomial {q n s : ℕ} (hq : q ≠ 1) (hs : s ≤ n) (x : ℕ) :
    (krawtchouk q n x s : ℝ) =
      ((q : ℝ) - 1) ^ x * n.choose x * krawtchoukPolynomial n s (((q : ℝ) - 1) / q) x := by
  have hq' : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hq)
  have hp : 1 - (((q : ℝ) - 1) / q)⁻¹ = -((q : ℝ) - 1)⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  rw [mul_assoc, choose_mul_krawtchoukPolynomial n s x hs, hp,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, krawtchouk_def, Int.cast_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 ha))
  simp only [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add, neg_pow ((q : ℝ) - 1)⁻¹, inv_pow]
  field_simp

/-- **Symmetry of the Krawtchouk values**: `(q - 1)ʲ C(n, j) K_w(j) = (q - 1)ʷ C(n, w) K_j(w)`.
Both sides vanish when `w` or `j` exceeds the length `n`. -/
theorem pow_mul_choose_mul_krawtchouk_comm (q n w j : ℕ) :
    (q - 1 : ℤ) ^ j * n.choose j * krawtchouk q n w j =
      (q - 1 : ℤ) ^ w * n.choose w * krawtchouk q n j w := by
  rcases le_or_gt j n with hj | hj
  · rcases le_or_gt w n with hw | hw
    · rcases eq_or_ne q 1 with rfl | hq
      · rcases eq_or_ne j 0 with rfl | hj0 <;> rcases eq_or_ne w 0 with rfl | hw0 <;>
          simp [*]
      · refine Int.cast_injective (α := ℝ) ?_
        push_cast
        rw [krawtchouk_eq_mul_krawtchoukPolynomial hq hj,
          krawtchouk_eq_mul_krawtchoukPolynomial hq hw, krawtchoukPolynomial_comm]
        ring
    · simp [Nat.choose_eq_zero_of_lt hw, krawtchouk_eq_zero_of_lt q n w j hj hw]
  · rcases le_or_gt w n with hw | hw
    · simp [Nat.choose_eq_zero_of_lt hj, krawtchouk_eq_zero_of_lt q n j w hw hj]
    · simp [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt hw]

/-- **Symmetry of the binary Krawtchouk values**: `C(n, j) K_w(j) = C(n, w) K_j(w)`. -/
theorem choose_mul_krawtchouk_two_comm (n w j : ℕ) :
    n.choose j * krawtchouk 2 n w j = n.choose w * krawtchouk 2 n j w := by
  simpa using pow_mul_choose_mul_krawtchouk_comm 2 n w j

end TauCeti
