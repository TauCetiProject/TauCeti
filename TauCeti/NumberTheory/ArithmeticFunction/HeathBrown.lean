/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticFunction.TruncatedMoebius
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.NumberTheory.ArithmeticFunction.Defs

/-!
# Heath-Brown's identity

For a cutoff `z : ℕ`, the truncated Möbius function `ArithmeticFunction.truncMoebius z` (`μ_z`)
convolves with `ζ` to `ArithmeticFunction.truncatedMoebiusDivisorSum z`, so `1 - ζ * μ_z` vanishes
below `z + 1`. Consequently its `K`-th Dirichlet convolution power `(1 - ζ * μ_z) ^ K` vanishes
below `(z + 1) ^ K`. Expanding `f * (1 - ζ * μ_z) ^ K = 0` for `n < (z + 1) ^ K` by the binomial
theorem yields the general truncation identity

`f(n) = ∑_{j = 1}^K (-1)^{j - 1} C(K, j) (f * ζ * μ_z ^ j * ζ ^ (j - 1))(n)`.

Specializing to `f = Λ` (using `Λ * ζ = log`) gives **Heath-Brown's identity**

`Λ(n) = ∑_{j = 1}^K (-1)^{j - 1} C(K, j) (μ_z ^ j * ζ ^ (j - 1) * log)(n)`

for all `n ≤ z ^ K`, and specializing to `f = μ` (using `μ * ζ = 1`) gives the companion identity
for `μ(n)` for all `n < (z + 1) ^ K`.

## Main results

* `ArithmeticFunction.apply_eq_sum_truncMoebius`: general binomial truncation identity for any
  arithmetic function over a ring for `n < (z + 1) ^ K`.
* `ArithmeticFunction.heathBrown_identity`: Heath-Brown's identity for `Λ(n)` for `n ≤ z ^ K`.
* `ArithmeticFunction.moebius_eq_sum_truncMoebius`: the companion Heath-Brown identity for `μ(n)`
  for `n < (z + 1) ^ K`.

## References

* D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan identity*,
  Canadian Journal of Mathematics **34** (1982), no. 6, 1365–1377, Lemma 1.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**
  (2004), Proposition 13.3.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- General binomial truncation identity: for any arithmetic function `f` over a ring and any
`n < (z + 1) ^ K`,
`f(n) = ∑_{j = 1}^K (-1)^{j - 1} C(K, j) (f * ζ * μ_z ^ j * ζ ^ (j - 1))(n)`. -/
theorem apply_eq_sum_truncMoebius {R : Type*} [Ring R] (f : ArithmeticFunction R)
    {K z n : ℕ} (hn : n < (z + 1) ^ K) :
    f n = ∑ j ∈ Icc 1 K, (-1 : R) ^ (j - 1) * (K.choose j : R) *
      (f * (ζ : ArithmeticFunction R) * (truncMoebius z : ArithmeticFunction R) ^ j *
        (ζ : ArithmeticFunction R) ^ (j - 1)) n := by
  set u : ArithmeticFunction R :=
    (ζ : ArithmeticFunction R) * (truncMoebius z : ArithmeticFunction R)
  have hvan : ∀ m < z + 1, (1 - u) m = 0 := fun m hm ↦ by
    rw [sub_apply, zeta_mul_truncMoebius_apply_of_le (Nat.lt_succ_iff.mp hm), sub_self]
  have hzero : (f * (1 - u) ^ K) n = 0 :=
    mul_apply_eq_zero_of_lt_mul (M := 1) (fun m hm ↦ by simp [Nat.lt_one_iff.mp hm])
      (fun m hm ↦ pow_apply_eq_zero_of_lt_pow hvan hm) (by rwa [one_mul])
  have hexp : (1 - u) ^ K =
      1 + ∑ j ∈ Icc 1 K, ((-1 : ℤ) ^ j * (K.choose j : ℤ)) • u ^ j := by
    rw [sub_eq_neg_add, (Commute.one_right (-u)).add_pow,
      sum_range_eq_add_Ico _ (Nat.succ_pos K), Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero]
    exact congrArg (1 + ·) <| sum_congr rfl fun j _ ↦ by
      rw [← neg_one_zsmul u, smul_pow, ← nsmul_eq_mul', ← natCast_zsmul, ← mul_zsmul,
        mul_comm (K.choose j : ℤ)]
  rw [hexp, mul_add, mul_one, add_apply, Finset.mul_sum, _root_.sum_apply] at hzero
  have hcomm : Commute (ζ : ArithmeticFunction R) (truncMoebius z : ArithmeticFunction R) :=
    coe_zeta_mul_comm
  rw [eq_neg_of_add_eq_zero_left hzero, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
  have hu : f * u ^ j = f * (ζ : ArithmeticFunction R) *
      (truncMoebius z : ArithmeticFunction R) ^ j * (ζ : ArithmeticFunction R) ^ (j - 1) := by
    rw [hcomm.mul_pow, ← mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 hj1) (ζ : ArithmeticFunction R),
      mul_assoc (ζ : ArithmeticFunction R), ((hcomm.pow_left (j - 1)).pow_right j).eq,
      ← mul_assoc, ← mul_assoc]
  have hsign : -(-1 : R) ^ j = (-1 : R) ^ (j - 1) := by
    rw [← mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 hj1) (-1 : R), neg_one_mul, neg_neg]
  rw [mul_smul_comm, hu, _root_.smul_apply, zsmul_eq_mul]
  push_cast
  rw [← neg_mul, ← neg_mul, hsign]

/-- **Heath-Brown's identity** for the von Mangoldt function: for all natural numbers `K`, `z`, and
`n ≤ z ^ K`,
`Λ(n) = ∑_{j = 1}^K (-1)^{j - 1} C(K, j) (μ_z ^ j * ζ ^ (j - 1) * log)(n)`. -/
theorem heathBrown_identity (K z n : ℕ) (hnz : n ≤ z ^ K) :
    Λ n = ∑ j ∈ Icc 1 K, (-1 : ℝ) ^ (j - 1) * (K.choose j : ℝ) *
      ((truncMoebius z : ArithmeticFunction ℝ) ^ j *
        (ζ : ArithmeticFunction ℝ) ^ (j - 1) * log) n := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [pow_zero] at hnz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hnz with rfl | rfl <;> simp
  · rw [apply_eq_sum_truncMoebius (Λ : ArithmeticFunction ℝ)
      (hnz.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self z) hK))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [vonMangoldt_mul_zeta]
    congr 2
    ring

/-- **Companion Heath-Brown identity for the Möbius function**: over any ring `R` and for any
`n < (z + 1) ^ K`, `μ(n) = ∑_{j = 1}^K (-1)^{j - 1} C(K, j) (μ_z ^ j * ζ ^ (j - 1))(n)`. -/
theorem moebius_eq_sum_truncMoebius {R : Type*} [Ring R] {K z n : ℕ}
    (hn : n < (z + 1) ^ K) :
    (μ : ArithmeticFunction R) n = ∑ j ∈ Icc 1 K, (-1 : R) ^ (j - 1) * (K.choose j : R) *
      ((truncMoebius z : ArithmeticFunction R) ^ j * (ζ : ArithmeticFunction R) ^ (j - 1)) n := by
  rw [apply_eq_sum_truncMoebius (μ : ArithmeticFunction R) hn]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coe_moebius_mul_coe_zeta, one_mul]

/-! ### Examples -/

example (z n : ℕ) (hnz : n ≤ z) :
    Λ n = ((truncMoebius z : ArithmeticFunction ℝ) * log) n := by
  have h := heathBrown_identity 1 z n (by simpa using hnz)
  simpa only [Icc_self, sum_singleton, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one, one_mul, pow_one] using h

example : Λ 4 = 2 * ((truncMoebius 2 : ArithmeticFunction ℝ) * log) 4 -
    ((truncMoebius 2 : ArithmeticFunction ℝ) ^ 2 * (ζ : ArithmeticFunction ℝ) * log) 4 := by
  have h := heathBrown_identity 2 2 4 (by decide)
  rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)] at h
  simpa [pow_one, pow_zero, mul_one, one_mul, sub_eq_add_neg] using h

end ArithmeticFunction
