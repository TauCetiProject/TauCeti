/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination

/-!
# Digits of `j + b * y`, factorials of digits, cyclic shifts of digits and redundant words

For a digit `j < b`, the base-`b` digits of `j + b * y` are `j` followed by the digits of `y`.
This gives the digit sum and the products over the digits of `j + b * y` in terms of those of
`y`. The product of the factorials of the base-`p` digits of `n` is prime to `p`, since every
digit is less than `p`. These facts index the digit induction in Stickelberger's congruence.

For `0 ≤ a < b ^ f - 1`, multiplication by `b` modulo `b ^ f - 1` cyclically shifts the `f`
base-`b` digits of `a`. Summing the `f` shifts `b ^ i * a % (b ^ f - 1)`, every digit of `a`
occurs once in every position, so `(b - 1) ∑_{i < f} (b ^ i * a % (b ^ f - 1)) = (b ^ f - 1) s(a)`
with `s(a)` the digit sum of `a`; equivalently `s(a) = (b - 1) ∑_{i < f} {b ^ i a / (b ^ f - 1)}`.
For `a = (b ^ f - 1) / m * t` this reads `m s(a) = (b - 1) ∑_{i < f} (b ^ i t % m)`. With `b = p`
and `b ^ f = q` the size of a finite field, this identity turns the digit-sum valuation of Gauss
sums into the exponents `t` of Stickelberger's element `∑ t σ_t⁻¹`.

Allowing the digits `0, …, 2b`, every `z ≤ 2 b ^ n` with `n ≥ 1` is the base-`b` value of a word
of length exactly `n`. Such redundant words of a fixed length let an automaton append the same
suffix of length `n` to two prefixes and reach every offset in the doubled interval `[0, 2 b ^ n]`,
as in Krebs's proof of Cobham's theorem.

The word with digits `d 0, …, d (n - 1)` has the value `∑_{k < n} d k * b ^ k`, and when every
digit is less than `b` its digit `i` is read back as `(∑_{k < n} d k * b ^ k) / b ^ i % b`. This is
how a table of `n` fields is packed in one natural number and read again.

## Main results

* `Nat.ofDigits_div_pow_mod`: digit `i` of `Nat.ofDigits b L`, for digits less than `b`, is
  `L.getD i 0`.
* `Nat.ofDigits_map_range`: `Nat.ofDigits b ((List.range n).map d) = ∑_{k < n} d k * b ^ k`.
* `Nat.sum_range_mul_pow_lt`, `Nat.sum_range_mul_pow_div_pow_mod`: for digits `d k < b`, the sum
  `∑_{k < n} d k * b ^ k` is less than `b ^ n`, and its digit `i` is `d i` if `i < n` and `0`
  otherwise.
* `Nat.div_pow_pow_mod_pow_div_pow_mod`: when the digits of `M` are split into blocks of `n`
  digits, digit `k < n` of block `i` is digit `n * i + k` of `M`.
* `Nat.sumMapDigits`, `Nat.sumMapDigits_eq_sum`, `Nat.sumMapDigits_sum_mul_pow`: the sum of a
  function of the lowest `N` digits of a number, in a form the kernel evaluates quickly, and its
  value on a packed word `∑_k d k * b ^ k`.

* `Nat.exists_length_eq_ofDigits_eq_of_le_two_mul_pow`: for `n ≥ 1`, every `z ≤ 2 b ^ n` is the
  value of a word of length `n` with digits at most `2b`.
* `Nat.eq_and_eq_of_add_mul_eq`: the digit `j < b` and the quotient `y` are determined by
  `j + b * y`.
* `Nat.sum_digits_add_mul`: the digit sum of `j + b * y` is `j` plus the digit sum of `y`.
* `Nat.sum_digits_of_lt`: a digit `j < b` is its own digit sum.
* `Nat.sum_digits_add_pow_mul`: for `r < b ^ t`, the digit sum of `r + b ^ t * q` is the digit
  sum of `r` plus that of `q`.
* `Nat.length_digits_le_add_length_digits_div_pow`: dividing by `b ^ h` removes at most `h`
  base-`b` digits.
* `Nat.prod_map_digits_add_mul`: `∏ g(dᵢ)` over the digits of `j + b * y` is `g j` times the
  product over the digits of `y`, whenever `g 0 = 1`.
* `Nat.Prime.not_dvd_prod_factorial_digits`: `p` does not divide the product of the factorials of
  the base-`p` digits of `n`.
* `Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits`: Legendre's identity
  `(b - 1) ∑_{i < f} ⌊a / b ^ (i + 1)⌋ = a - s(a)` for `a < b ^ f`, summed over a fixed range.
* `Nat.monotone_sub_sum_digits`: `n - s(n)` is monotone in `n`.
* `Nat.pow_mul_mod_pow_add_sub_one`: `b ^ i * a % (b ^ (i + k) - 1)` is the cyclic shift
  `a / b ^ k + b ^ i * (a % b ^ k)` of the digits of `a < b ^ (i + k) - 1`.
* `Nat.sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits`: the sum of the cyclic shifts,
  `(b - 1) ∑_{i < f} (b ^ i * a % (b ^ f - 1)) = (b ^ f - 1) s(a)` for `a < b ^ f - 1`.
* `Nat.sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits_div_mul`: for `m ∣ b ^ f - 1` and `t < m`,
  `(b - 1) ∑_{i < f} (b ^ i * t % m) = m s((b ^ f - 1) / m * t)`.

`Nat.sum_digits_add_pow_mul` and `Nat.monotone_sub_sum_digits` state facts used in
`POLY/Irreducibility/Coleman.lean` of B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>).

## References

* S. A. Katre, *Gauss–Jacobi sums and Stickelberger's theorem*, §3.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2.
* Thijmen J. P. Krebs, *A more reasonable proof of Cobham's theorem*, 2018, arXiv:1801.06704, §3.
-/

public section

namespace Nat

/-- Mapping canonical digits into `Fin b` and then taking their values recovers the digits. -/
theorem map_val_map_ofNat_digits {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    ((digits b n).map (Fin.ofNat b)).map Fin.val = digits b n := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (digits b n)]
  exact List.map_congr_left fun d hd ↦ mod_eq_of_lt (digits_lt_base hb hd)

/-- **Short redundant words cover a doubled radix interval.** For `n ≥ 1`, every `z ≤ 2 b ^ n` is
the base-`b` value, read least significant digit first, of a word of length exactly `n` with digits
at most `2b`. The upper endpoint `2 b ^ n` is included; for `n = 0` only `z = 0` is the value of a
word of length `n`. -/
theorem exists_length_eq_ofDigits_eq_of_le_two_mul_pow {b n z : ℕ} (hn : 0 < n)
    (hz : z ≤ 2 * b ^ n) :
    ∃ w : List (Fin (2 * b + 1)), w.length = n ∧ ofDigits b (w.map Fin.val) = z := by
  induction n, hn using le_induction generalizing z with
  | base => exact ⟨[⟨z, by simpa using lt_succ_of_le hz⟩], rfl, ofDigits_singleton⟩
  | succ n _ ih =>
    -- Split off the last digit `z % b`; the quotient `z / b` is at most `2 b ^ n`.
    obtain ⟨w, hw, hwz⟩ := ih (z := z / b) (Nat.div_le_of_le_mul (hz.trans_eq (by ring)))
    have hr : z % b < 2 * b + 1 := by
      rcases eq_zero_or_pos b with rfl | hb
      · simp_all
      · have := mod_lt z hb
        omega
    refine ⟨⟨z % b, hr⟩ :: w, by simp [hw], ?_⟩
    rw [List.map_cons, ofDigits_cons, hwz, mod_add_div]

/-- Base `b` digits are unique: `j + b * y` with a digit `j < b` determines `j` and `y`. -/
theorem eq_and_eq_of_add_mul_eq {b j y j' y' : ℕ} (hj : j < b) (hj' : j' < b)
    (h : j + b * y = j' + b * y') : j = j' ∧ y = y' := by
  have hb : 0 < b := by omega
  have h₁ := (Nat.div_mod_unique (a := j + b * y) hb).2 ⟨rfl, hj⟩
  have h₂ := (Nat.div_mod_unique (a := j + b * y) hb).2 ⟨h.symm, hj'⟩
  omega

/-- The digit sum of `j + b * y`, for a digit `j < b`, is `j` plus the digit sum of `y`. -/
theorem sum_digits_add_mul {b j : ℕ} (hj : j < b) (y : ℕ) :
    (digits b (j + b * y)).sum = j + (digits b y).sum := by
  obtain _ | _ | b := b
  · omega
  · obtain rfl : j = 0 := by omega
    simp
  rcases eq_or_ne j 0 with rfl | hj0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rw [digits_add _ (by omega) 0 y hj (Or.inr hy0)]
    simp
  rw [digits_add _ (by omega) j y hj (Or.inl hj0)]
  simp

/-- A digit `j < b` is its own base-`b` digit sum: the case `y = 0` of `Nat.sum_digits_add_mul`. -/
theorem sum_digits_of_lt {b j : ℕ} (hj : j < b) : (digits b j).sum = j := by
  simpa using sum_digits_add_mul hj 0

/-- The digit sum of `r + b ^ t * q`, for `r < b ^ t`, is the digit sum of `r` plus that of
`q`. When `1 < b` and `0 < q`, the base-`b` digits of `r + b ^ t * q` are those of `r`,
padded to length `t`, followed by those of `q`. -/
theorem sum_digits_add_pow_mul {b t r : ℕ} (hr : r < b ^ t) (q : ℕ) :
    (digits b (r + b ^ t * q)).sum = (digits b r).sum + (digits b q).sum := by
  induction t generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ t ih =>
    have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
    have hrb : r % b < b := Nat.mod_lt r hb
    have hrt : r / b < b ^ t := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hsplit : r + b ^ (t + 1) * q = r % b + b * (r / b + b ^ t * q) := by
      conv_lhs => rw [← Nat.mod_add_div r b]
      ring
    rw [hsplit, sum_digits_add_mul hrb, ih hrt, ← add_assoc, ← sum_digits_add_mul hrb,
      Nat.mod_add_div]

/-- Dividing by `b ^ h` removes at most `h` base-`b` digits:
`(digits b n).length ≤ h + (digits b (n / b ^ h)).length`. -/
theorem length_digits_le_add_length_digits_div_pow {b : ℕ} (hb : 1 < b) (n h : ℕ) :
    (digits b n).length ≤ h + (digits b (n / b ^ h)).length := by
  rw [digits_length_le_iff hb, pow_add]
  calc n < b ^ h * (n / b ^ h + 1) := lt_mul_div_succ n (pow_pos (zero_lt_one.trans hb) h)
    _ ≤ b ^ h * b ^ (digits b (n / b ^ h)).length :=
      Nat.mul_le_mul_left _ (lt_base_pow_length_digits hb)

/-- The product of `g` over the digits of `j + b * y`, for a digit `j < b` and `g 0 = 1`, is
`g j` times the product of `g` over the digits of `y`. -/
theorem prod_map_digits_add_mul {M : Type*} [Monoid M] {g : ℕ → M} (hg : g 0 = 1) {b j : ℕ}
    (hj : j < b) (y : ℕ) :
    ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod := by
  obtain _ | _ | b := b
  · omega
  · obtain rfl : j = 0 := by omega
    simp [hg]
  rcases eq_or_ne j 0 with rfl | hj0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp [hg]
    rw [digits_add _ (by omega) 0 y hj (Or.inr hy0)]
    simp
  rw [digits_add _ (by omega) j y hj (Or.inl hj0)]
  simp

/-- A prime `p` does not divide the product of the factorials of the base-`p` digits of `n`. -/
theorem Prime.not_dvd_prod_factorial_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ ((digits p n).map factorial).prod := by
  rw [hp.prime.dvd_prod_iff]
  rintro ⟨_, hm, hdvd⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
  exact absurd (hp.dvd_factorial.1 hdvd) (not_le.2 (digits_lt_base hp.one_lt hd))

open Finset in
/-- **Legendre's identity over a fixed range.** For `a < b ^ f`,
`(b - 1) ∑_{i < f} ⌊a / b ^ (i + 1)⌋ = a - s(a)`, where `s(a)` is the base-`b` digit sum of `a`.
This is `Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits` with the sum extended by zero terms
from `log b a + 1` to `f`. -/
theorem sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits {b f a : ℕ} (ha : a < b ^ f) :
    (b - 1) * ∑ i ∈ range f, a / b ^ (i + 1) = a - (digits b a).sum := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hb : 1 < b := by
    by_contra hb
    interval_cases b <;> rcases f with _ | f <;> simp at ha <;> omega
  rw [← sub_one_mul_sum_log_div_pow_eq_sub_sum_digits]
  congr 1
  refine (sum_subset (range_subset_range.2 (log_lt_of_lt_pow ha0 ha)) fun j _ hj => ?_).symm
  rw [mem_range, not_lt] at hj
  exact div_eq_of_lt <| (lt_pow_succ_log_self hb a).trans_le <|
    Nat.pow_le_pow_right (by omega) (by omega)

/-- The quantity `n - s(n)`, where `s(n)` is the base-`b` digit sum of `n`, is monotone in `n`.
For a prime `b = p` it is `(p - 1) v_p(n!)` (`Nat.Prime.sub_one_mul_multiplicity_factorial`), and
for `b ≤ 1` it is identically zero. -/
theorem monotone_sub_sum_digits (b : ℕ) : Monotone fun n ↦ n - (digits b n).sum := by
  intro x y hxy
  rcases lt_or_ge 1 b with hb | hb
  · have key (n : ℕ) (hn : n ≤ y) :
        (b - 1) * ∑ i ∈ Finset.range y, n / b ^ (i + 1) = n - (digits b n).sum :=
      sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits (hn.trans_lt (Nat.lt_pow_self hb))
    simp only [← key x hxy, ← key y le_rfl]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ ↦ Nat.div_le_div_right hxy)
  · have hs (n : ℕ) : (digits b n).sum = n := by
      obtain _ | _ | b := b
      · rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [digits_zero_succ' hn]
      · simp [digits_one]
      · omega
    simp [hs]

/-- **Multiplication by `b ^ i` shifts digits cyclically modulo `b ^ (i + k) - 1`.** For
`a < b ^ (i + k) - 1`, `b ^ i * a % (b ^ (i + k) - 1) = a / b ^ k + b ^ i * (a % b ^ k)`: the top
`i` digits of `a` move to the bottom. -/
theorem pow_mul_mod_pow_add_sub_one {b i k a : ℕ} (ha : a < b ^ (i + k) - 1) :
    b ^ i * a % (b ^ (i + k) - 1) = a / b ^ k + b ^ i * (a % b ^ k) := by
  rw [pow_add] at ha ⊢
  generalize b ^ i = u at ha ⊢
  generalize b ^ k = w at ha ⊢
  have hw : w ≠ 0 := by rintro rfl; simp at ha
  have hA : a / w < u := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hB : a % w < w := mod_lt _ (Nat.pos_of_ne_zero hw)
  rw [← div_add_mod a w] at ha ⊢
  rw [mul_add_div (Nat.pos_of_ne_zero hw), mul_add_mod_self_left,
    div_eq_of_lt hB, mod_eq_of_lt hB, add_zero]
  generalize a / w = A at *
  generalize a % w = B at *
  -- Write `u = A + 1 + X` and `w = B + 1 + Y`; then `a < u w - 1` says `X` or `Y` is positive.
  obtain ⟨X, rfl⟩ : ∃ X, u = A + 1 + X := ⟨u - 1 - A, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, w = B + 1 + Y := ⟨w - 1 - B, by omega⟩
  have h1 : 1 ≤ (A + 1 + X) * (B + 1 + Y) := one_le_iff_ne_zero.2 (by positivity)
  have key : (A + 1 + X) * ((B + 1 + Y) * A + B) =
      (A + (A + 1 + X) * B) + ((A + 1 + X) * (B + 1 + Y) - 1) * A := by
    zify [h1]
    ring
  rw [key, add_mul_mod_self_left, mod_eq_of_lt]
  rw [Nat.lt_sub_iff_add_lt] at ha ⊢
  rcases Y with _ | Y
  · rcases X with _ | X
    · nlinarith
    · nlinarith
  · nlinarith

open Finset in
/-- **The sum of the cyclic shifts of the digits.** For `a < b ^ f - 1`,
`(b - 1) ∑_{i < f} (b ^ i * a % (b ^ f - 1)) = (b ^ f - 1) s(a)`, where `s(a)` is the base-`b`
digit sum of `a`. Equivalently `s(a) = (b - 1) ∑_{i < f} {b ^ i a / (b ^ f - 1)}`, with `{·}` the
fractional part. -/
theorem sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits {b f a : ℕ} (ha : a < b ^ f - 1) :
    (b - 1) * ∑ i ∈ range f, b ^ i * a % (b ^ f - 1) = (b ^ f - 1) * (digits b a).sum := by
  have hb : 1 < b := by
    by_contra hb
    interval_cases b <;> rcases f with _ | f <;> simp at ha
  have hN : b ^ f = (b ^ f - 1) + 1 := by have := one_le_pow f b (by omega); omega
  generalize b ^ f - 1 = N at ha hN ⊢
  -- Each shift is `b ^ i * a` minus `N` times the quotient of `a` by `b ^ (f - i)`.
  have hterm (i : ℕ) (hi : i ∈ range f) :
      b ^ i * a % N + N * (a / b ^ (f - 1 - i + 1)) = b ^ i * a := by
    obtain ⟨k, rfl⟩ : ∃ k, f = i + k := ⟨f - i, by rw [mem_range] at hi; omega⟩
    have hmod := pow_mul_mod_pow_add_sub_one (b := b) (i := i) (k := k) (a := a) (by omega)
    rw [show b ^ (i + k) - 1 = N by omega] at hmod
    rw [show i + k - 1 - i + 1 = k by rw [mem_range] at hi; omega, hmod]
    have hNz : ((b : ℤ) ^ i * b ^ k) = N + 1 := by rw [← pow_add]; exact_mod_cast hN
    conv_rhs => rw [← div_add_mod a (b ^ k)]
    generalize a / b ^ k = A
    generalize a % b ^ k = B
    zify
    linear_combination (-A : ℤ) * hNz
  -- Summing, `∑ shifts + N ∑ ⌊a / b ^ (j + 1)⌋ = a ∑ b ^ i`; conclude by Legendre's identity.
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun j => a / b ^ (j + 1)) f,
    ← sum_mul] at hsum
  have hgeom := geom_sum_mul_of_one_le hb.le f
  rw [hN, Nat.add_sub_cancel] at hgeom
  have hleg := sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits (show a < b ^ f by omega)
  have hs := digit_sum_le b a
  generalize ∑ i ∈ range f, b ^ i * a % N = S at hsum ⊢
  generalize ∑ i ∈ range f, a / b ^ (i + 1) = T at hsum hleg
  generalize ∑ i ∈ range f, b ^ i = G at hsum hgeom
  generalize (digits b a).sum = s at hs hleg ⊢
  generalize b - 1 = c at hgeom hleg ⊢
  zify [hs] at hsum hgeom hleg ⊢
  linear_combination (c : ℤ) * hsum + (a : ℤ) * hgeom - (N : ℤ) * hleg

open Finset in
/-- **The digit sum of `(b ^ f - 1) / m * t`.** If `m ∣ b ^ f - 1` and `t < m`, then
`(b - 1) ∑_{i < f} (b ^ i * t % m) = m s((b ^ f - 1) / m * t)`, where `s` is the base-`b` digit
sum. -/
theorem sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits_div_mul {b f m t : ℕ}
    (hm : m ∣ b ^ f - 1) (ht : t < m) :
    (b - 1) * ∑ i ∈ range f, b ^ i * t % m = m * (digits b ((b ^ f - 1) / m * t)).sum := by
  obtain ⟨d, hd⟩ := hm
  have hm0 : 0 < m := by omega
  rw [hd, Nat.mul_div_cancel_left _ hm0]
  rcases eq_zero_or_pos d with rfl | hd0
  · -- If `b ^ f - 1 = 0` then `b ≤ 1` or `f = 0`, and both sides vanish.
    have : b - 1 = 0 ∨ f = 0 := by
      by_contra h
      have := le_self_pow (by omega : f ≠ 0) b
      omega
    rcases this with h | rfl <;> simp [*]
  have h := sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits (a := d * t) (b := b) (f := f)
    (by rw [hd, mul_comm m d]; exact mul_lt_mul_of_pos_left ht hd0)
  simp_rw [hd, mul_comm m d, mul_left_comm _ d t, mul_mod_mul_left, ← mul_sum,
    mul_left_comm _ d, mul_assoc d m] at h
  exact Nat.eq_of_mul_eq_mul_left hd0 h

/-- **Digit `i` of a word.** If every digit of `L` is less than `b`, then the base-`b` digit `i`
of `Nat.ofDigits b L` is entry `i` of `L`, and `0` beyond the end of `L`. -/
theorem ofDigits_div_pow_mod {b : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x < b) (i : ℕ) :
    ofDigits b L / b ^ i % b = L.getD i 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- No digit is less than zero, so the word is empty.
    obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx ↦ by simpa using hL x hx
    simp
  -- Dividing by `b ^ i` drops `i` digits, and the remainder modulo `b` is the head of the rest.
  rw [ofDigits_div_pow_eq_ofDigits_drop i hb L hL, ofDigits_mod_eq_head!,
    List.head!_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  rcases lt_or_ge i L.length with hi | hi
  · simp [hi, Nat.mod_eq_of_lt (hL _ (List.getElem_mem hi))]
  · simp [hi]

/-- The word whose digits are the values `d 0, …, d (n - 1)` of a function has the value
`∑_{k < n} d k * b ^ k`. -/
theorem ofDigits_map_range (b : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    ofDigits b ((List.range n).map d) = ∑ k ∈ Finset.range n, d k * b ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, ofDigits_append, ih, Finset.sum_range_succ]
    simp [mul_comm]

/-- A sum `∑_{k < n} d k * b ^ k` with digits `d k < b` is less than `b ^ n`. -/
theorem sum_range_mul_pow_lt {b n : ℕ} {d : ℕ → ℕ} (hd : ∀ k < n, d k < b) :
    ∑ k ∈ Finset.range n, d k * b ^ k < b ^ n := by
  rcases lt_or_ge 1 b with hb | hb
  · simpa [ofDigits_map_range] using
      ofDigits_lt_base_pow_length (l := (List.range n).map d) hb (by simpa using hd)
  · -- For `b ≤ 1` every digit is zero, and there is no digit at all unless `b = 1`.
    have hzero : ∀ k ∈ Finset.range n, d k * b ^ k = 0 := fun k hk ↦ by
      have hk0 : d k = 0 := by have := hd k (Finset.mem_range.1 hk); omega
      rw [hk0, zero_mul]
    rw [Finset.sum_eq_zero hzero]
    rcases n with _ | n
    · simp
    · exact pow_pos (by have := hd 0 (by omega); omega) _

/-- **Digit `i` of a sum `∑_{k < n} d k * b ^ k`** with digits `d k < b`: it is `d i` if `i < n`,
and `0` otherwise. -/
theorem sum_range_mul_pow_div_pow_mod {b n : ℕ} {d : ℕ → ℕ} (hd : ∀ k < n, d k < b) (i : ℕ) :
    (∑ k ∈ Finset.range n, d k * b ^ k) / b ^ i % b = if i < n then d i else 0 := by
  rw [← ofDigits_map_range, ofDigits_div_pow_mod (by simpa using hd)]
  split_ifs with hi <;> simp [List.getD_eq_getElem?_getD, hi]

/-- **Digit `k` of block `i`.** Split the base-`b` digits of `M` into blocks of `n` digits, so
that block `i` is `M / (b ^ n) ^ i % b ^ n`. Then digit `k < n` of block `i` is digit `n * i + k`
of `M`. -/
theorem div_pow_pow_mod_pow_div_pow_mod (b M i : ℕ) {n k : ℕ} (hk : k < n) :
    M / (b ^ n) ^ i % b ^ n / b ^ k % b = M / b ^ (n * i + k) % b := by
  -- Write `n = k + (d + 1)`. The quotient by `b ^ k` of a remainder modulo `b ^ k * b ^ (d + 1)` is
  -- the quotient by `b ^ k` modulo `b ^ (d + 1)`, and `b` divides `b ^ (d + 1)`.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simp [pow_add, pow_mul, mul_assoc, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

/-! ### Summing a function of the digits -/

/-- **A function of the lowest `N` base-`b` digits of `V`, summed.** `Nat.sumMapDigits b g V i N` is
`∑_{k < N} g (i + k) (V / b ^ k % b)` (`Nat.sumMapDigits_eq_sum`): digit `k` of `V` is read with the
label `i + k`. It peels off one digit at a time with `Nat.mod` and `Nat.div`, as a structural
recursion on `N` written with these operations themselves, so that the kernel evaluates it in few
reduction steps. -/
@[expose]
def sumMapDigits (b : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | V, i, N + 1 => Nat.add (g i (Nat.mod V b)) (sumMapDigits b g (Nat.div V b) (i + 1) N)

@[simp]
theorem sumMapDigits_zero (b : ℕ) (g : ℕ → ℕ → ℕ) (V i : ℕ) : sumMapDigits b g V i 0 = 0 := by
  rw [sumMapDigits]

theorem sumMapDigits_succ (b : ℕ) (g : ℕ → ℕ → ℕ) (V i N : ℕ) :
    sumMapDigits b g V i (N + 1) = g i (V % b) + sumMapDigits b g (V / b) (i + 1) N := by
  rw [sumMapDigits]
  rfl

/-- `Nat.sumMapDigits b g V i N` is the sum of `g (i + k)` of the base-`b` digit `k` of `V`, over
`k < N`. -/
theorem sumMapDigits_eq_sum (b : ℕ) (g : ℕ → ℕ → ℕ) (V i N : ℕ) :
    sumMapDigits b g V i N = ∑ k ∈ Finset.range N, g (i + k) (V / b ^ k % b) := by
  induction N generalizing V i with
  | zero => simp
  | succ N ih =>
    rw [sumMapDigits_succ, ih, Finset.sum_range_succ', add_comm]
    simp [Nat.div_div_eq_div_mul, pow_succ', add_assoc, add_comm 1]

/-- **The digits of a packed word, summed.** If every `d k` is less than `b`, then the base-`b`
digit `k` of `∑_k d k * b ^ k` is `d k`, so `Nat.sumMapDigits` applied to this word sums
`g (i + k) (d k)`. -/
theorem sumMapDigits_sum_mul_pow {b n : ℕ} (g : ℕ → ℕ → ℕ) (i : ℕ) {d : Fin n → ℕ}
    (hd : ∀ k, d k < b) :
    sumMapDigits b g (∑ k : Fin n, d k * b ^ (k : ℕ)) i n = ∑ k : Fin n, g (i + k) (d k) := by
  rw [sumMapDigits_eq_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ g (i + k) (_ / b ^ k % b))]
  -- `finFunctionFinEquiv` recovers the digits `d k` from the packed word.
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (g (i + k)) ?_
  have h := congrArg (fun x : Fin n → Fin b ↦ (x k : ℕ))
    (finFunctionFinEquiv.symm_apply_apply (fun k ↦ ⟨d k, hd k⟩ : Fin n → Fin b))
  simpa only [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_apply] using h

-- The endpoint has a redundant most-significant-first representation [4, 0].
example : ofDigits 2 (([4, 0] : List ℕ).reverse) = 2 * 2 ^ 2 := by decide

-- Positive length matters, even though leading zero digits are allowed.
example : ¬ ∃ w : List (Fin 5), w.length = 0 ∧ ofDigits 2 (w.map Fin.val) = 2 := by
  simp

-- Zero has a representation at every positive prescribed length.
example {n : ℕ} (hn : 0 < n) :
    ∃ w : List (Fin 5), w.length = n ∧ ofDigits 2 (w.map Fin.val) = 0 :=
  exists_length_eq_ofDigits_eq_of_le_two_mul_pow (b := 2) hn (zero_le _)

end Nat
