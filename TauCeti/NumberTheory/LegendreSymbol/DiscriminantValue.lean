/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# The real discriminant character on the natural numbers

For an integer `D`, the function `χ_D : ℕ → ℝ` is `0` at `0` and, at `n > 0`, the product over the
primes `p ∣ n` of `c(D, p) ^ v_p(n)`, where `c(D, p)` is the Jacobi symbol `(D / p)` for odd `p`
and `c(D, 2)` is `1` for `D ≡ 1, 7 mod 8`, `-1` for `D ≡ 3, 5 mod 8` and `0` for even `D`, that
is, `χ₈ D`. For `n > 0` this is the Kronecker symbol `(D / n)` as a real number, and it is defined
here through `TauCeti.kroneckerSym`; the product over the prime factors is
`TauCeti.discriminantValue_eq_prod`.

The value at `0` is `0` for every `D`, whereas `(D / 0) = 1` for `D = ±1`. So for a discriminant
`D ≡ 0, 1 mod 4` other than `0` and `1` the function is the Kronecker character
`TauCeti.kroneckerChar` of modulus `|D|`, restricted to the natural numbers; for `D = 1` it differs
from the trivial character of modulus one at `n = 0`, and it is not periodic modulo one. The
comparison with the character of a fundamental discriminant is
`TauCeti.Multiquadratic.discriminantValue_eq_fundamentalDiscriminantChar`, in
`TauCeti/NumberTheory/Multiquadratic/FundamentalDiscriminant/Values.lean`.

## Main definitions

* `TauCeti.discriminantValue D n`: the real number `χ_D(n)`.

## Main results

* `TauCeti.discriminantValue_of_ne_zero`: `χ_D(n) = (D / n)` for `n ≠ 0`.
* `TauCeti.discriminantValue_eq_prod`: the product formula over the prime
  factors of `n ≠ 0`.
* `TauCeti.discriminantValue_eq_jacobiSym_of_odd`: at odd `n` it is the Jacobi symbol.
* `TauCeti.discriminantValue_mul`: complete multiplicativity, including at
  zero arguments.
* `TauCeti.discriminantValue_eq_kroneckerChar`: for a discriminant `D ≡ 0, 1 mod 4` other than
  `0` and `1` it is the Kronecker character of modulus `|D|`.

## References

* M. Jutila, *On mean values of Dirichlet polynomials with real characters*, Acta Arith. 27
  (1975), 191–198: the notation before Theorem 1.
-/

public section

open Finset ZMod

namespace TauCeti

variable {D : ℤ} {m n : ℕ}

/-- The real discriminant character `χ_D` on the natural numbers: `0` at `0`, and the Kronecker
symbol `(D / n)` at `n > 0`. -/
noncomputable def discriminantValue (D : ℤ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (kroneckerSym D n : ℝ)

/-- `χ_D(0) = 0` for every `D`. -/
@[simp]
theorem discriminantValue_zero (D : ℤ) : discriminantValue D 0 = 0 := by
  rw [discriminantValue]
  exact ite_eq_left rfl

/-- At `n ≠ 0`, `χ_D(n)` is the Kronecker symbol `(D / n)`. -/
theorem discriminantValue_of_ne_zero (D : ℤ) (hn : n ≠ 0) :
    discriminantValue D n = kroneckerSym D n := by
  rw [discriminantValue]
  exact ite_eq_right hn

/-- When `D ≠ ±1`, `χ_D(n)` is the Kronecker symbol `(D / n)` for every `n`, including `n = 0`,
where both are `0`. -/
theorem discriminantValue_eq_kroneckerSym (hD : D.natAbs ≠ 1) (n : ℕ) :
    discriminantValue D n = kroneckerSym D n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : ¬(D = 1 ∨ D = -1) := by omega
    rw [discriminantValue_zero, Nat.cast_zero, kroneckerSym_zero_right, ite_eq_right h1,
      Int.cast_zero]
  · exact discriminantValue_of_ne_zero D hn

/-- `χ_D(1) = 1`. -/
@[simp]
theorem discriminantValue_one (D : ℤ) : discriminantValue D 1 = 1 := by
  rw [discriminantValue_of_ne_zero D one_ne_zero, Nat.cast_one, kroneckerSym_one_right,
    Int.cast_one]

/-- `χ_D(2) = χ₈ D`: it is `1` for `D ≡ 1, 7 mod 8`, `-1` for `D ≡ 3, 5 mod 8` and `0` for even
`D`. -/
@[simp]
theorem discriminantValue_two (D : ℤ) : discriminantValue D 2 = (χ₈ D : ℤ) := by
  rw [discriminantValue_of_ne_zero D two_ne_zero, Nat.cast_ofNat, kroneckerSym_two_right]

/-- At an odd `n`, `χ_D(n)` is the Jacobi symbol `(D / n)`. -/
theorem discriminantValue_eq_jacobiSym_of_odd (D : ℤ) (hn : Odd n) :
    discriminantValue D n = jacobiSym D n := by
  rw [discriminantValue_of_ne_zero D hn.pos.ne',
    kroneckerSym_eq_jacobiSym D hn]

/-- `χ_D` is completely multiplicative on the natural numbers, including at zero arguments. -/
@[simp]
theorem discriminantValue_mul (D : ℤ) (m n : ℕ) :
    discriminantValue D (m * n) = discriminantValue D m * discriminantValue D n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [discriminantValue_of_ne_zero D (mul_ne_zero hm hn), discriminantValue_of_ne_zero D hm,
    discriminantValue_of_ne_zero D hn, Nat.cast_mul,
    kroneckerSym_mul_right D (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hn), Int.cast_mul]

/-- `χ_D(n ^ k) = χ_D(n) ^ k`, including at `n = 0` and at `k = 0`. -/
@[simp]
theorem discriminantValue_pow (D : ℤ) (n k : ℕ) :
    discriminantValue D (n ^ k) = discriminantValue D n ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hk]
  rw [discriminantValue_of_ne_zero D (pow_ne_zero k hn), discriminantValue_of_ne_zero D hn,
    Nat.cast_pow, kroneckerSym_pow_right, Int.cast_pow]

/-- **The product formula.** For `n ≠ 0`, `χ_D(n) = ∏_{p ∣ n} c(D, p) ^ v_p(n)`, where
`c(D, 2) = χ₈ D` and `c(D, p)` is the Jacobi symbol `(D / p)` for an odd prime `p`. -/
theorem discriminantValue_eq_prod (D : ℤ) (hn : n ≠ 0) :
    discriminantValue D n = ∏ p ∈ n.primeFactors,
      ((if p = 2 then (χ₈ D : ℤ) else jacobiSym D p : ℤ) : ℝ) ^ n.factorization p := by
  have hmult (x y : ℕ) (_ : x.Coprime y) :
      discriminantValue D (x * y) = discriminantValue D x * discriminantValue D y :=
    discriminantValue_mul D x y
  rw [Nat.multiplicative_factorization (discriminantValue D) hmult (discriminantValue_one D) hn,
    Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [discriminantValue_pow D p]
  congr 1
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [discriminantValue_two, ite_eq_left rfl]
  · rw [discriminantValue_eq_jacobiSym_of_odd D (hpp.odd_of_ne_two hp2), ite_eq_right hp2]

/-- **Comparison with the Kronecker character.** For a discriminant `D ≡ 0, 1 mod 4` other than
`0` and `1`, `χ_D(n)` is the value of the Kronecker character of modulus `|D|` at the class of `n`,
for every natural number `n`. For `D = 1` the two differ at `n = 0`. -/
theorem discriminantValue_eq_kroneckerChar (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (h1 : D ≠ 1) (n : ℕ) :
    discriminantValue D n = kroneckerChar ℝ D hD hD₀ (n : ZMod D.natAbs) := by
  have habs : D.natAbs ≠ 1 := by
    rcases hD with h | h <;> rw [Int.ModEq] at h <;> omega
  rw [discriminantValue_eq_kroneckerSym habs, kroneckerChar_natCast]

/-! ### Examples -/

/-- `χ_5(2) = -1` and `χ_8(2) = 0`. -/
example : discriminantValue 5 2 = -1 ∧ discriminantValue 8 2 = 0 := by
  constructor <;> rw [discriminantValue_two] <;> norm_num [ZMod.χ₈_int_eq_if_mod_eight]

/-- `χ_8(3) = -1`, the Jacobi symbol `(8 / 3)`. -/
example : discriminantValue 8 3 = -1 := by
  rw [discriminantValue_eq_jacobiSym_of_odd 8 (by decide)]
  norm_num

/-- `χ_1(0) = 0`, whereas the Kronecker character of `D = 1`, of modulus one, is `1` at the class
of `0`: the comparison with the Kronecker character needs `D ≠ 1`. -/
example : discriminantValue 1 0 = 0 ∧
    kroneckerChar ℝ 1 (Or.inr rfl) one_ne_zero ((0 : ℕ) : ZMod (1 : ℤ).natAbs) = 1 :=
  ⟨discriminantValue_zero 1, by rw [kroneckerChar_natCast]; simp⟩

/-- `χ_1(1) = 1` while `χ_1(0) = 0`: the zero extension is not periodic modulo one. -/
example : discriminantValue 1 1 = 1 ∧ discriminantValue 1 0 ≠ discriminantValue 1 1 := by
  simp

end TauCeti
