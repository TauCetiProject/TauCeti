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
* `TauCeti.Associative.pow_mul_pow_eq_sum_smul_of_mul_eq_add`: normal ordering for powers under
  a central scalar commutator.
* `TauCeti.Associative.pow_mul_pow_eq_sum_of_commutator_eq`: ordering powers under a central
  commutator relation.
-/

open Finset

public section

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

/-- Normal ordering for powers under the Weyl relation `d * x = x * d + c • 1`.
The coefficient at `i` is `n.choose i * m.descFactorial i` times the scalar `c ^ i`;
the natural factor is also `n.choose i * m.choose i * i.factorial`.
Taking `c = π⁻¹` gives the formula in Kedlaya, *Fourier transforms and p-adic Weil II*,
Lemma 4.1.2, without a condition on the powers of `π`. -/
theorem pow_mul_pow_eq_sum_smul_of_mul_eq_add {K A : Type*}
    [CommSemiring K] [Semiring A] [Algebra K A]
    {d x : A} {c : K} (h : d * x = x * d + c • 1) (n m : ℕ) :
    d ^ n * x ^ m = ∑ i ∈ range (min n m + 1),
      (n.choose i * m.descFactorial i) • (c ^ i • (x ^ (m - i) * d ^ (n - i))) := by
  have hc : Commute (algebraMap K A c) x := Algebra.commutes c x
  have hrel : d * x = x * d + algebraMap K A c := by
    simpa only [Algebra.smul_def, mul_one] using h
  have hpow (k : ℕ) : d * x ^ k = x ^ k * d + k • (c • x ^ (k - 1)) := by
    rw [Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hrel hc.symm k,
      ← (Algebra.commutes c _), ← Algebra.smul_def]
  let f (i : ℕ) : A := m.descFactorial i • (c ^ i • x ^ (m - i))
  have step (i : ℕ) : d * f i = f i * d + f (i + 1) := by
    simp only [f, mul_smul_comm, hpow, smul_add, smul_mul_assoc]
    congr 1
    -- Advance the descending factorial and the scalar power separately.
    rw [Nat.descFactorial_succ, Nat.mul_comm (m - i), mul_smul]
    rw [← Nat.sub_sub, pow_succ, mul_smul, smul_comm (c ^ i) (m - i)]
  have hf : f 0 = x ^ m := by simp [f]
  rw [← hf, Associative.pow_mul_eq_sum_of_mul_eq_add step,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n.choose i • (f i * d ^ j))]
  simp only [f, smul_mul_assoc, ← mul_smul]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left n m))) fun i hi hmin ↦ ?_
  simp only [mem_range, Nat.lt_succ_iff] at hi hmin
  have hm : m < i := lt_of_not_ge fun hmi ↦ hmin (le_min hi hmi)
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.mul_zero, zero_smul]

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
