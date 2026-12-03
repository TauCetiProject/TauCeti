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
* `TauCeti.Associative.pow_mul_pow_eq_sum_of_commutator_eq`: ordering powers under a central
  commutator relation.
-/

public section

open Finset

namespace TauCeti.Associative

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

/-- If `d * x = x * d + c` and `c` commutes with both factors, then `d ^ n * x ^ m` can be
written with `x` before `d`. The coefficient of the term with `i` contractions is
`n.choose i * m.descFactorial i`; it vanishes for `i > m`. Taking `c` to be the scalar `π⁻¹`
gives the formula of Kedlaya, *Fourier transforms and p-adic Weil II*, Lemma 4.1.2. -/
theorem pow_mul_pow_eq_sum_of_commutator_eq {A : Type*} [Semiring A] {d x c : A}
    (hdx : d * x = x * d + c) (hdc : Commute d c) (hxc : Commute x c) (n m : ℕ) :
    d ^ n * x ^ m =
      ∑ i ∈ range (n + 1), n.choose i •
        (m.descFactorial i • (x ^ (m - i) * d ^ (n - i) * c ^ i)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ m =>
      have hsingle : d * x ^ (m + 1) = x ^ (m + 1) * d + (m + 1) • (x ^ m * c) := by
        simpa only [Nat.add_sub_cancel] using
          TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hdx hxc (m + 1)
      have hstep : d ^ (n + 1) * x ^ (m + 1) =
          d ^ n * x ^ (m + 1) * d + (m + 1) • (d ^ n * x ^ m * c) := by
        rw [pow_succ d, mul_assoc, hsingle, mul_add, mul_smul_comm]
        simp only [mul_assoc]
      have hpascal := sum_choose_succ_nsmul
        (fun i j ↦ (m + 1).descFactorial i • (x ^ (m + 1 - i) * d ^ j * c ^ i)) n
      rw [hstep, hpascal, ih (m + 1), ih m]
      simp only [sum_mul, smul_sum, smul_mul_assoc]
      congr 1
      · refine sum_congr rfl fun i hi ↦ ?_
        have hsub : n + 1 - i = n - i + 1 := by
          have hmem : i < n + 1 := mem_range.mp hi
          omega
        simp only [hsub, pow_succ, mul_assoc, ((hdc.pow_right i).symm).eq]
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_descFactorial_succ, pow_succ c, ← mul_assoc]
        simp only [smul_smul, Nat.mul_left_comm (m + 1)]

end TauCeti.Associative
