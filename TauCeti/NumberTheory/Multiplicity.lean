/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Bezout.LinearCongruence

/-!
# Exact `p`-adic valuations of differences of powers

This file complements Mathlib's lifting-the-exponent lemmas in
`Mathlib/NumberTheory/Multiplicity.lean`. The valuation of `n` at `p` is Mathlib's
`multiplicity p n` on `ℕ`.

## Exact valuations of `a ^ k - b ^ k`

Let `p` be a prime not dividing `a * b` and let `d` be the order of `a / b` modulo `p`, so that
`p ∣ a ^ k - b ^ k` exactly when `d ∣ k`. The first group of results computes the exact power of
`p` dividing `a ^ k - b ^ k` for every positive multiple `k` of `d`, in terms of `a ^ d - b ^ d`
and `k`.

* For an odd prime `p` with `p ∤ d` and `b < a`,
  `v_p(a ^ k - b ^ k) = v_p(a ^ d - b ^ d) + v_p(k)`.
* For `p = 2` the bases are odd and `d = 1`: `v₂(a ^ k - b ^ k) = v₂(a - b)` for odd `k`, and
  `v₂(a ^ k - b ^ k) + 1 = v₂(a ^ 2 - b ^ 2) + v₂(k)` for `b < a` and even `k ≠ 0`.

The order `d` enters only through `p ∣ a ^ d - b ^ d` and `p ∤ d`, so the statements are phrased
with an arbitrary `d` subject to these hypotheses. They are the lifting-the-exponent input for the
valuation of two-variable cyclotomic values and for the nonprimitive prime divisors of
`a ^ n - b ^ n` in the Bang–Zsigmondy theorem. All of them reduce to Mathlib's
`emultiplicity_pow_sub_pow_of_prime`, `Nat.multiplicity_pow_sub_pow` and
`Nat.multiplicity_pow_two_sub_pow`.

## The divisibility `2 ^ r ∣ 3 ^ r - 1`

By lifting the exponent, `v₂(3 ^ r - 1) = 1` for odd `r` and `v₂(3 ^ r - 1) = v₂(r) + 2` for even
`r ≠ 0`. Comparing with `r` shows that `2 ^ r ∣ 3 ^ r - 1` only for `r ∈ {0, 1, 2, 4}`. This is the
arithmetic step in Adams and Atiyah's K-theoretic proof that a map `S^(4r-1) → S^(2r)` of odd
Hopf invariant exists only for `r ∈ {1, 2, 4}`.

## Lifting a residue so that `b ^ n - 1` has exact `p`-adic valuation

Let `p` be a prime and `n` a natural number prime to `p`. If `b₀ ^ n ≡ 1 (mod p ^ k)`, then `b₀`
can be moved within its residue class modulo `p ^ k` so that `p ^ k` divides `b ^ n - 1` exactly,
that is, so that `b ^ n - 1` has `p`-adic valuation exactly `k`.

In the computation of the generator rank of the absolute Galois group of a `p`-adic field
(NSW (7.4.1)), this chooses the exponent through which a generator of tame inertia acts on the
`p`-power roots of unity.

## The geometric sum `1 + a + ⋯ + a ^ (p - 1)`

If `a ≡ 1 (mod p)`, and moreover `a ≡ 1 (mod 4)` when `p = 2`, then `p ^ 2` does not divide
`1 + a + ⋯ + a ^ (p - 1)`. An automorphism of order `p` fixing the `p`-th roots of unity (the
fourth roots of unity when `p = 2`) acts on a `p`-power root of unity `η` by such an exponent `a`,
so the product of the `p` conjugates of `η` is `η ^ (1 + a + ⋯ + a ^ (p - 1))`.

The congruence `i * (1 + k + ⋯ + k ^ (p - 1)) ≡ -l (mod p ^ m)`, with `k ≢ 1` and
`l * k ≡ l` modulo `p ^ m`, has no solution `i` only if `p = 2`, `k ≡ -1` and `l ≡ 2 ^ (m - 1)`.

## Main statements

* `Nat.multiplicity_pow_sub_pow_of_not_dvd`: for any prime `p` with `p ∣ x - y`, `p ∤ x` and
  `p ∤ n`, the valuations of `x ^ n - y ^ n` and `x - y` at `p` agree.
* `Nat.multiplicity_pow_sub_pow_of_dvd_pow_sub_pow`: for an odd prime `p` and `y < x` with
  `p ∣ x ^ d - y ^ d`, `p ∤ x`, `p ∤ d` and `d ∣ n ≠ 0`,
  `v_p(x ^ n - y ^ n) = v_p(x ^ d - y ^ d) + v_p(n)`.
* `Nat.multiplicity_pow_two_sub_pow_of_odd`: for odd `x`, `y` and odd `n`,
  `v₂(x ^ n - y ^ n) = v₂(x - y)`.
* `Nat.multiplicity_pow_two_sub_pow_of_even`: for odd `y < x` and even `n ≠ 0`,
  `v₂(x ^ n - y ^ n) + 1 = v₂(x ^ 2 - y ^ 2) + v₂(n)`.
* `Nat.multiplicity_two_pow_two_pow_sub_one_of_mod_four_eq_three`: for `q ≡ 3 mod 4`,
  `v₂(q ^ (2 ^ (k + 1)) - 1) = v₂(q + 1) + k + 1`.
* `Nat.two_pow_dvd_three_pow_sub_one_iff`: `2 ^ r ∣ 3 ^ r - 1` exactly for `r ∈ {0, 1, 2, 4}`.
* `Int.not_sq_dvd_geom_sum`, `Nat.not_sq_dvd_geom_sum`: `p ^ 2 ∤ 1 + a + ⋯ + a ^ (p - 1)` when
  `a ≡ 1 (mod p)`, and `a ≡ 1 (mod 4)` if `p = 2`.
* `Int.eq_two_and_dvd_of_forall_not_dvd`: if `k ≢ 1` and `l * k ≡ l` modulo `p ^ m`, and
  `i * (1 + k + ⋯ + k ^ (p - 1))` is never `-l`, then `p = 2`, `k ≡ -1` and `l ≡ 2 ^ (m - 1)`.
* `Nat.geom_sum_not_dvd_prime_pow`: when `1 < a`, `a ≡ 1 (mod p)`, and `a ≡ 1 (mod 4)` if `p = 2`,
  the geometric sum `1 + a + ⋯ + a ^ (p - 1)` divides no prime power `l ^ k` (`l` prime).
* `Nat.exists_geom_sum_prime_pow_eq`: under the same congruences, `p` divides
  `1 + a + ⋯ + a ^ (p ^ t - 1)` exactly `t` times.
* `TauCeti.exists_modEq_pow_sub_one_eq_mul`: the lift with `b ^ n - 1 = p ^ k * c`, `p ∤ c`.

## References

* G. D. Birkhoff and H. S. Vandiver, *On the integral divisors of `a ^ n - b ^ n`*, Ann. of
  Math. (2) 5 (1904), 173–180, Theorem III, p. 175.
* Ö. Avcı, *Large Zsigmondy primes*, arXiv:2011.06136v2 (2023), Lemma 2.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, proof of (7.4.1).
* J. F. Adams and M. F. Atiyah, *K-theory and the Hopf invariant*, Quart. J. Math. Oxford (2)
  17 (1966), 31–38.
-/

public section

namespace Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- For any prime `p`, including `p = 2`, with `p ∣ x - y` and `p ∤ x`, raising to an exponent
`n` prime to `p` does not change the valuation at `p`: `v_p(x ^ n - y ^ n) = v_p(x - y)`. No
ordering of `x` and `y` is needed, since both sides vanish when `x ≤ y`. -/
theorem multiplicity_pow_sub_pow_of_not_dvd {x y n : ℕ} (hxy : p ∣ x - y) (hx : ¬p ∣ x)
    (hn : ¬p ∣ n) : multiplicity p (x ^ n - y ^ n) = multiplicity p (x - y) := by
  obtain hyx | hxy' := le_total y x
  · apply multiplicity_eq_of_emultiplicity_eq
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity,
      Nat.cast_sub (Nat.pow_le_pow_left hyx n), Nat.cast_sub hyx]
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hyx] at hxy
    push_cast
    exact emultiplicity_pow_sub_pow_of_prime (Nat.prime_iff_prime_int.mp hp.out) hxy
      (by exact_mod_cast hx) (by exact_mod_cast hn)
  · rw [Nat.sub_eq_zero_of_le hxy', Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left hxy' n)]

/-- **Lifting the exponent** from an intermediate exponent `d`: for an odd prime `p` and `y < x`
with `p ∣ x ^ d - y ^ d`, `p ∤ x` and `p ∤ d`, every nonzero multiple `n` of `d` satisfies
`v_p(x ^ n - y ^ n) = v_p(x ^ d - y ^ d) + v_p(n)`. Taking for `d` the order of `x / y` modulo
`p` gives the valuation of `x ^ n - y ^ n` at every exponent `n` it divides. -/
theorem multiplicity_pow_sub_pow_of_dvd_pow_sub_pow (hp1 : Odd p) {x y d n : ℕ} (hyx : y < x)
    (hxy : p ∣ x ^ d - y ^ d) (hx : ¬p ∣ x) (hd : ¬p ∣ d) (hdn : d ∣ n) (hn : n ≠ 0) :
    multiplicity p (x ^ n - y ^ n) = multiplicity p (x ^ d - y ^ d) + multiplicity p n := by
  obtain ⟨m, rfl⟩ := hdn
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
  rw [pow_mul, pow_mul, multiplicity_pow_sub_pow hp1 (Nat.pow_lt_pow_left hyx hd0) hxy
      (fun h => hx (hp.out.dvd_of_dvd_pow h)) hm0, multiplicity_mul hd0 hm0,
    multiplicity_eq_zero_of_not_dvd hd, zero_add]

/-- For odd `x` and `y` and an odd exponent `n`, `v₂(x ^ n - y ^ n) = v₂(x - y)`. -/
theorem multiplicity_pow_two_sub_pow_of_odd {x y n : ℕ} (hx : Odd x) (hy : Odd y)
    (hn : Odd n) : multiplicity 2 (x ^ n - y ^ n) = multiplicity 2 (x - y) :=
  multiplicity_pow_sub_pow_of_not_dvd (even_iff_two_dvd.mp (Nat.Odd.sub_odd hx hy))
    hx.not_two_dvd_nat hn.not_two_dvd_nat

/-- **Lifting the exponent** at `p = 2` for an even exponent: for odd `y < x` and even `n ≠ 0`,
`v₂(x ^ n - y ^ n) + 1 = v₂(x ^ 2 - y ^ 2) + v₂(n)`. The odd-prime formula of
`Nat.multiplicity_pow_sub_pow_of_dvd_pow_sub_pow` fails here: at `(x, y, n) = (3, 1, 2)` it would
give `v₂(8) = v₂(2) + v₂(2) = 2`, not `3`. -/
theorem multiplicity_pow_two_sub_pow_of_even {x y n : ℕ} (hyx : y < x) (hx : Odd x)
    (hy : Odd y) (hn : Even n) (hn0 : n ≠ 0) :
    multiplicity 2 (x ^ n - y ^ n) + 1 = multiplicity 2 (x ^ 2 - y ^ 2) + multiplicity 2 n := by
  rw [Nat.sq_sub_sq, multiplicity_mul (by omega) (by omega),
    multiplicity_pow_two_sub_pow hyx (even_iff_two_dvd.mp (Nat.Odd.sub_odd hx hy))
      hx.not_two_dvd_nat hn0 hn]

/-- For `q ≡ 3 mod 4`, `v₂(q ^ (2 ^ (k + 1)) - 1) = v₂(q + 1) + k + 1`: the factor `q - 1`
contributes exactly one `2`, and each squaring one more. -/
theorem multiplicity_two_pow_two_pow_sub_one_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3)
    (k : ℕ) : multiplicity 2 (q ^ 2 ^ (k + 1) - 1) = multiplicity 2 (q + 1) + (k + 1) := by
  have hq₁ : 1 < q := by omega
  -- Since `4 ∤ q - 1`, the factor `q - 1` of `q ^ 2 - 1` has valuation exactly one.
  have hval₁ : multiplicity 2 (q - 1) = 1 := by
    have h (j : ℕ) := Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := j)
      (by decide) (Nat.sub_ne_zero_of_lt hq₁)
    have h₁ : 1 ≤ multiplicity 2 (q - 1) := (h 1).mp (by norm_num; omega)
    have h₂ : ¬ 2 ≤ multiplicity 2 (q - 1) := fun h₂ ↦ by have := (h 2).mpr h₂; omega
    omega
  have hval := multiplicity_pow_two_sub_pow_of_even hq₁ (Nat.odd_iff.mpr (by omega)) odd_one
    (even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))) (by positivity : (2 ^ (k + 1) : ℕ) ≠ 0)
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa only [one_pow] using Nat.sq_sub_sq q 1
  rw [one_pow, one_pow, hsq, multiplicity_mul (by omega) (by omega), hval₁,
    multiplicity_pow_self (by decide : (2 : ℕ) ≠ 0) (by simp)] at hval
  omega

/-- `2 ^ r` divides `3 ^ r - 1` exactly when `r ∈ {0, 1, 2, 4}`. For odd `r` the valuation
`v₂(3 ^ r - 1)` is `1`; for even `r ≠ 0` it is `v₂(r) + 2`, which is at least `r` only for
`r ∈ {2, 4}`. -/
theorem two_pow_dvd_three_pow_sub_one_iff {r : ℕ} :
    2 ^ r ∣ 3 ^ r - 1 ↔ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> norm_num⟩
  rcases eq_or_ne r 0 with rfl | hr
  · exact .inl rfl
  have h3 : 1 < 3 ^ r := Nat.one_lt_pow hr (by norm_num)
  have hle : r ≤ multiplicity 2 (3 ^ r - 1) :=
    (pow_dvd_iff_le_multiplicity (by norm_num) (by omega)).mp h
  rcases r.even_or_odd with hev | hodd
  · -- `v₂(3 ^ r - 1) = v₂(r) + 2`, while `2 ^ v₂(r) ≤ r`, so `v₂(r) ≤ 2` and `r ≤ 4`.
    have hv := multiplicity_pow_two_sub_pow_of_even (by norm_num : 1 < 3) (by decide) odd_one hev hr
    rw [one_pow, show 3 ^ 2 - 1 ^ 2 = 2 ^ 3 by norm_num,
      multiplicity_pow_self (by norm_num) (by norm_num)] at hv
    have hpow : 2 ^ multiplicity 2 r ≤ r := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 r)
    have hv2 : multiplicity 2 r ≤ 2 := by
      by_contra! h3
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3
      have := Nat.lt_two_pow_self (n := m)
      rw [hm, pow_add] at hpow
      omega
    obtain ⟨k, hk⟩ := hev
    omega
  · have hv := multiplicity_pow_two_sub_pow_of_odd (by decide : Odd 3) odd_one hodd
    rw [one_pow, show 3 - 1 = 2 by norm_num, multiplicity_self (by norm_num)] at hv
    omega

/-- If `a ≡ 1 (mod p)`, and moreover `a ≡ 1 (mod 4)` when `p = 2`, then `p ^ 2` does not divide
`1 + a + ⋯ + a ^ (p - 1)`, for an integer `a`. The condition at `p = 2` is needed: `1 + 3 = 4`. -/
theorem _root_.Int.not_sq_dvd_geom_sum {a : ℤ} (ha : a ≡ 1 [ZMOD p])
    (h2 : p = 2 → a ≡ 1 [ZMOD 4]) : ¬(p : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range p, a ^ i := by
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · have h4 : a % 4 = 1 := h2 rfl
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Nat.cast_ofNat]
    omega
  -- for odd `p`, Mathlib's `emultiplicity_geom_sum₂_eq_one` gives the valuation `1`
  intro h
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hxy : (p : ℤ) ∣ a - 1 := ha.symm.dvd
  have hx : ¬(p : ℤ) ∣ a := fun hpa ↦ hpZ.not_dvd_one ((dvd_sub_right hpa).1 hxy)
  have hv := emultiplicity_geom_sum₂_eq_one hpZ hodd hxy hx
  simp only [one_pow, mul_one] at hv
  rw [pow_dvd_iff_le_emultiplicity, hv] at h
  exact absurd h (by norm_num)

/-- If `a ≡ 1 (mod p)`, and moreover `a ≡ 1 (mod 4)` when `p = 2`, then `p ^ 2` does not divide
`1 + a + ⋯ + a ^ (p - 1)`. The condition at `p = 2` is needed: `1 + 3 = 4`. -/
theorem not_sq_dvd_geom_sum {a : ℕ} (ha : a ≡ 1 [MOD p]) (h2 : p = 2 → a ≡ 1 [MOD 4]) :
    ¬p ^ 2 ∣ ∑ i ∈ Finset.range p, a ^ i := fun h ↦
  Int.not_sq_dvd_geom_sum (Int.natCast_modEq_iff.2 ha) (fun hp2 ↦ Int.natCast_modEq_iff.2 (h2 hp2))
    (by exact_mod_cast h)

/-- If `1 < a`, `a ≡ 1 (mod p)`, and moreover `a ≡ 1 (mod 4)` when `p = 2`, then the geometric sum
`1 + a + ⋯ + a ^ (p - 1)` divides no prime power `l ^ k` (`l` prime). -/
theorem geom_sum_not_dvd_prime_pow {a l : ℕ} (k : ℕ) (ha1 : 1 < a) (ha : a ≡ 1 [MOD p])
    (h2 : p = 2 → a ≡ 1 [MOD 4]) (hl : l.Prime) :
    ¬ (∑ i ∈ Finset.range p, a ^ i) ∣ l ^ k := by
  have hp_lt : p < ∑ i ∈ Finset.range p, a ^ i := by
    calc p = ∑ _i ∈ Finset.range p, 1 := by simp
      _ < ∑ i ∈ Finset.range p, a ^ i :=
        Finset.sum_lt_sum (fun i _ ↦ Nat.one_le_pow i a (by omega))
          ⟨1, Finset.mem_range.mpr hp.out.one_lt, by simpa using ha1⟩
  have hp_dvd : p ∣ ∑ i ∈ Finset.range p, a ^ i := by
    have hZ : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (a : ℤ) ^ i * 1 ^ (p - 1 - i) :=
      dvd_geom_sum₂_self (by simpa using Nat.modEq_iff_dvd.mp ha.symm)
    simp only [one_pow, mul_one] at hZ
    exact_mod_cast hZ
  intro hdvd
  obtain rfl : p = l :=
    Nat.prime_eq_prime_of_dvd_pow hp.out hl (hp_dvd.trans hdvd)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  match i with
  | 0 => exact hp.out.ne_zero (by simpa [hi] using hp_lt)
  | 1 => rw [hi] at hp_lt; simp at hp_lt
  | i + 2 => exact not_sq_dvd_geom_sum ha h2 ⟨p ^ i, by rw [hi, ← pow_add, add_comm 2 i]⟩

/-- If `a ≡ 1 (mod p)`, and moreover `a ≡ 1 (mod 4)` when `p = 2`, then the geometric sum
`1 + a + ⋯ + a ^ (p ^ t - 1)` is `p ^ t` times a natural number prime to `p`. The condition at
`p = 2` is needed: `1 + 3 = 4`. -/
theorem exists_geom_sum_prime_pow_eq {a : ℕ} (ha : a ≡ 1 [MOD p]) (h2 : p = 2 → a ≡ 1 [MOD 4])
    (t : ℕ) : ∃ c, ¬ p ∣ c ∧ ∑ i ∈ Finset.range (p ^ t), a ^ i = p ^ t * c := by
  induction t with
  | zero => exact ⟨1, hp.out.not_dvd_one, by simp⟩
  | succ t ih =>
    obtain ⟨c, hc, hS⟩ := ih
    -- With `b = a ^ p ^ t`, the sum up to `p ^ (t + 1)` is the sum up to `p ^ t` times
    -- `1 + b + ⋯ + b ^ (p - 1)`, which `p` divides exactly once.
    have hb : a ^ p ^ t ≡ 1 [MOD p] := by simpa using ha.pow (p ^ t)
    have hmul (n : ℕ) : ∑ i ∈ Finset.range (p ^ t * n), a ^ i =
        (∑ i ∈ Finset.range (p ^ t), a ^ i) * ∑ j ∈ Finset.range n, (a ^ p ^ t) ^ j := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ _ n, mul_add]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, ← pow_mul, mul_comm]
    obtain ⟨d, hd⟩ : p ∣ ∑ j ∈ Finset.range p, (a ^ p ^ t) ^ j := by
      have hZ : (p : ℤ) ∣ ∑ i ∈ Finset.range p, ((a ^ p ^ t : ℕ) : ℤ) ^ i * 1 ^ (p - 1 - i) :=
        dvd_geom_sum₂_self (by simpa using Nat.modEq_iff_dvd.mp hb.symm)
      simp only [one_pow, mul_one] at hZ
      exact_mod_cast hZ
    have hpd : ¬ p ∣ d := fun ⟨e, he⟩ ↦ not_sq_dvd_geom_sum hb
      (fun h ↦ by simpa using (h2 h).pow (p ^ t)) ⟨e, by rw [hd, he, sq, mul_assoc]⟩
    refine ⟨c * d, fun h ↦ (hp.out.dvd_mul.1 h).elim hc hpd, ?_⟩
    rw [pow_succ, hmul, hS, hd]
    ring

end Nat

namespace Int

/-! ### Congruences with a geometric sum -/

/-- The case `p = 2` of the next theorem, where `k ≡ -1` modulo `4`. -/
private theorem two_pow_dvd_of_forall_not_dvd {n : ℕ} {k l : ℤ}
    (hlk : (2 : ℤ) ^ (n + 1) ∣ l * (k - 1))
    (hno : ∀ i : ℤ, ¬ (2 : ℤ) ^ (n + 1) ∣ i * (k + 1) + l) (h4 : (2 : ℤ) ^ 2 ∣ k + 1) :
    (2 : ℤ) ^ (n + 1) ∣ k + 1 ∧ (2 : ℤ) ^ (n + 1) ∣ l - 2 ^ n := by
  obtain ⟨c, hc⟩ := h4
  -- `k - 1` is twice an odd number.
  have key : ∀ x : ℤ, (2 : ℤ) ^ (n + 1) ∣ x * (k - 1) → (2 : ℤ) ^ n ∣ x := by
    rintro x ⟨d, hd⟩
    have hcop : IsCoprime ((2 : ℤ) ^ n) (2 * c - 1) := IsCoprime.pow_left ⟨c, -1, by ring⟩
    refine hcop.dvd_of_dvd_mul_right ⟨d, ?_⟩
    have hk1 : k - 1 = 2 * (2 * c - 1) := by linear_combination hc
    rw [hk1, pow_succ] at hd
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination hd
  have hl := key _ hlk
  have h1 : (2 : ℤ) ^ (n + 1) ∣ k + 1 := by
    by_contra h
    obtain ⟨i, hi⟩ := _root_.Prime.exists_pow_dvd_mul_add Int.prime_two h hl (n + 1)
    exact hno i hi
  refine ⟨h1, ?_⟩
  obtain ⟨f, hf⟩ := hl
  obtain ⟨u, hu | hu⟩ := Int.even_or_odd' f
  · exact (hno 0 ⟨u, by rw [hf, hu, pow_succ]; ring⟩).elim
  · exact ⟨u, by rw [hf, hu, pow_succ]; ring⟩

/-- Let `p` be prime, `k ≢ 1` and `l * k ≡ l` modulo `p ^ m`. If `i * (1 + k + ⋯ + k ^ (p - 1))`
is never `-l` modulo `p ^ m`, then `p = 2`, `k ≡ -1` and `l ≡ 2 ^ (m - 1)`. -/
theorem eq_two_and_dvd_of_forall_not_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} {k l : ℤ}
    (hlk : (p : ℤ) ^ m ∣ l * (k - 1)) (hk : ¬ (p : ℤ) ^ m ∣ k - 1)
    (hno : ∀ i : ℤ, ¬ (p : ℤ) ^ m ∣ i * ∑ j ∈ Finset.range p, k ^ j + l) :
    p = 2 ∧ (p : ℤ) ^ m ∣ k + 1 ∧ ∃ n, m = n + 1 ∧ (p : ℤ) ^ m ∣ l - 2 ^ n := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact hk (by rw [pow_zero]; exact one_dvd _))
  have hpl : (p : ℤ) ∣ l := by
    by_contra h
    exact hk (hp.pow_dvd_of_dvd_mul_left _ h hlk)
  have hpk : (p : ℤ) ∣ k - 1 := by
    by_contra h
    exact hno 0 (by simpa using hp.pow_dvd_of_dvd_mul_right _ h hlk)
  have hpS2 : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, k ^ j := by
    by_contra h
    obtain ⟨i, hi⟩ := _root_.Prime.exists_pow_dvd_mul_add hp h ((pow_one _).dvd.trans hpl) (n + 1)
    exact hno i hi
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · simp only [geom_sum_two, Nat.cast_ofNat] at hlk hno hpS2
    obtain ⟨h1, h2⟩ := two_pow_dvd_of_forall_not_dvd hlk hno hpS2
    exact ⟨rfl, by simpa only [Nat.cast_ofNat] using h1, n, rfl,
      by simpa only [Nat.cast_ofNat] using h2⟩
  · -- For odd `p` the sum `1 + k + ⋯ + k ^ (p - 1)` is divisible by `p` exactly once.
    exact absurd hpS2 (Int.not_sq_dvd_geom_sum (Int.modEq_iff_dvd.2 hpk).symm fun h ↦
      absurd (h ▸ hodd) (by decide))

end Int

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- A lift `b₀` of a unit of order dividing `n` modulo `p ^ k`, with `p ∤ n`, can be moved by a
multiple of `p ^ k` so that `b ^ n - 1` has `p`-adic valuation exactly `k`. -/
theorem exists_modEq_pow_sub_one_eq_mul {k n b₀ : ℕ} (hn : ¬ p ∣ n)
    (hb₀ : b₀ ^ n ≡ 1 [MOD p ^ k]) :
    ∃ b : ℕ, b ≡ b₀ [MOD p ^ k] ∧ ∃ c : ℤ, (b : ℤ) ^ n - 1 = (p : ℤ) ^ k * c ∧ ¬ (p : ℤ) ∣ c := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  rcases k with - | k
  · -- For `k = 0` the congruence is empty, and `b = 0` gives `b ^ n - 1 = -1`.
    exact ⟨0, Nat.modEq_one, -1, by simp [zero_pow hn0], fun h ↦ hpZ.not_dvd_one (dvd_neg.mp h)⟩
  obtain ⟨c₀, hc₀⟩ : (p : ℤ) ^ (k + 1) ∣ (b₀ : ℤ) ^ n - 1 := by
    simpa using Nat.modEq_iff_dvd.mp hb₀.symm
  rcases em' ((p : ℤ) ∣ c₀) with hc₀p | hc₀p
  · exact ⟨b₀, Nat.ModEq.refl _, c₀, hc₀, hc₀p⟩
  -- Replace `b₀` by `b₀ + p ^ (k + 1)`: the derivative term `n b₀ ^ (n - 1)` is prime to `p`.
  have hpk : (p : ℤ) ∣ (p : ℤ) ^ (k + 1) := dvd_pow_self _ k.succ_ne_zero
  have hb₀p : ¬ (p : ℤ) ∣ b₀ := fun h ↦ hpZ.not_dvd_one <|
    (dvd_sub_right (dvd_pow h hn0)).mp (hc₀ ▸ dvd_mul_of_dvd_left hpk _)
  obtain ⟨m, hm⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ (k + 1)) (b₀ : ℤ) n
  refine ⟨b₀ + p ^ (k + 1), Nat.add_modEq_right,
    (b₀ : ℤ) ^ (n - 1) * n + (c₀ + (p : ℤ) ^ (k + 1) * m), ?_, fun h ↦ ?_⟩
  · push_cast
    linear_combination hc₀ + hm
  rw [dvd_add_left (dvd_add hc₀p (dvd_mul_of_dvd_left hpk _))] at h
  exact (hpZ.dvd_or_dvd h).elim (fun h ↦ hb₀p (hpZ.dvd_of_dvd_pow h))
    fun h ↦ hn (Int.natCast_dvd_natCast.mp h)

end TauCeti
