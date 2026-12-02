/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import TauCeti.Algebra.Ring.Commutator

/-!
# Moving powers across powers under an additive shift

If `a * x = x * (a + c)` and `c` commutes with `x`, then moving `a ^ m` across `x ^ n` accumulates
`n` copies of the shift: `a ^ m * x ^ n = x ^ n * (a + n • c) ^ m`. When the shift is a central
scalar `h` of an algebra, the binomial theorem expands the right-hand side in the ordered products
`x ^ n * a ^ k`.

## Main results

* `TauCeti.Associative.pow_mul_pow_eq_pow_mul_add_nsmul_pow`: moving a power across a power.
* `TauCeti.Associative.pow_mul_pow_eq_sum_smul`: the binomial expansion of `x ^ b * y ^ c` in
  ordered products when `x * y = y * (x + h)` for a scalar `h`.
* `TauCeti.Associative.pow_mul_eq_sum_of_mul_eq_add`: the binomial expansion for a sequence
  whose consecutive terms satisfy a commutation recurrence.
-/

open Finset

public section

namespace TauCeti.Associative

theorem _root_.Commute.mul_pow_eq_add_of_mul_eq_add {A : Type*} [Semiring A]
    {c x d : A} (hc : Commute c x) (h : d * x = x * d + c) (m : ℕ) :
    d * x ^ m = x ^ m * d + m • (c * x ^ (m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hshift : x * (m • (c * x ^ (m - 1))) = m • (c * x ^ m) := by
        cases m with
        | zero => simp
        | succ m =>
            rw [mul_smul_comm, Nat.add_sub_cancel]
            rw [← mul_assoc x c, ← hc.eq, mul_assoc, ← pow_succ']
      calc
        d * x ^ (m + 1) = (x * d + c) * x ^ m := by rw [pow_succ', ← mul_assoc, h]
        _ = x * (d * x ^ m) + c * x ^ m := by rw [add_mul, mul_assoc]
        _ = (x * x ^ m) * d + (m • (c * x ^ m) + c * x ^ m) := by
          rw [ih, mul_add, hshift, mul_assoc, add_assoc]
        _ = x ^ (m + 1) * d + (m + 1) • (c * x ^ (m + 1 - 1)) := by
          rw [pow_succ' x, Nat.add_sub_cancel, succ_nsmul]


/-- **Moving a power across a power accumulates the additive shift.** If `a * x = x * (a + c)`
and `c` commutes with `x`, then `a ^ m * x ^ n = x ^ n * (a + n • c) ^ m`. -/
theorem pow_mul_pow_eq_pow_mul_add_nsmul_pow {A : Type*} [Semiring A] {a x c : A}
    (h : a * x = x * (a + c)) (hc : Commute c x) (m n : ℕ) :
    a ^ m * x ^ n = x ^ n * (a + n • c) ^ m := by
  have hsc : SemiconjBy (x ^ n) (a + n • c) a := (mul_pow_eq_pow_mul_add_nsmul h hc n).symm
  exact (hsc.pow_right m).eq.symm

/-- **Ordered expansion of `x ^ b y ^ c`.** If `x y = y (x + h)` in an `S`-algebra, then
`x ^ b y ^ c` is the combination `∑ n ∈ [0, b], (b choose n) c ^ n h ^ n y ^ c x ^ (b - n)` of
ordered products. -/
theorem pow_mul_pow_eq_sum_smul {S A : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
    {x y : A} {h : S} (hxy : x * y = y * (x + algebraMap S A h)) (b c : ℕ) :
    x ^ b * y ^ c =
      ∑ n ∈ range (b + 1), (b.choose n * c ^ n * h ^ n : S) • (y ^ c * x ^ (b - n)) := by
  -- Move `x ^ b` across `y ^ c`, then expand `(c h + x) ^ b`: its summands commute, as `h` is
  -- central.
  rw [pow_mul_pow_eq_pow_mul_add_nsmul_pow hxy (Algebra.commute_algebraMap_left h y),
    ← map_nsmul, add_comm, (Algebra.commute_algebraMap_left _ x).add_pow, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [← map_pow, mul_assoc, ← Algebra.smul_def, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul S,
    mul_smul_comm, smul_smul, smul_pow]
  congr 1
  ring

/-- If left multiplication by `d` sends each `f i` to `f i * d + f (i + 1)`,
then left multiplication of `f 0` by `d ^ n` has the corresponding binomial expansion. -/
theorem pow_mul_eq_sum_of_mul_eq_add {A : Type*} [Semiring A] {d : A} {f : ℕ → A}
    (h : ∀ i, d * f i = f i * d + f (i + 1)) (n : ℕ) :
    d ^ n * f 0 = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (f ij.1 * d ^ ij.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, ih,
        sum_antidiagonal_choose_succ_nsmul (fun i j ↦ f i * d ^ j) n]
      simp only [mul_sum, mul_smul_comm, ← mul_assoc d, h, add_mul, smul_add, sum_add_distrib,
        pow_succ' d]
      simp only [mul_assoc]
      congr 1
      exact sum_congr rfl fun ij hij ↦ by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

end TauCeti.Associative
