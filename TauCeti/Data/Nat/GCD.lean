/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Coprimality, divisibility and nonzero least common multiples

Shifting an inner summand by `m` preserves coprimality with `m` (`Nat.coprime_add_self_add_right`).
For `q ≠ 0` and `N ≠ 0`, the natural numbers `q` and `q ^ N - 1` are coprime, because any common
divisor of `q` and `q ^ N - 1` also divides `q ^ N - (q ^ N - 1) = 1`. This is the coprimality
needed to view `q` as a unit of `ZMod (q ^ N - 1)`.

The least common multiple of two nonzero naturals is nonzero, also as a `NeZero` instance. So is the
quotient `n / gcd (m, n)` for a nonzero `n`.

For divisors `m` and `d` of `n`, `d / gcd (m, d) * (n / lcm (m, d)) = n / m` and
`gcd (n / m, n / d) = n / lcm (m, d)`. In particular the cofactors `n / m` and `n / d` are coprime
when `lcm (m, d) = n ≠ 0`.

The gcd of `m` with a square `a ^ 2` is `g * gcd (g, m / g)` for `g = gcd (a, m)`; this is the
denominator in the width `m / gcd (m, c ^ 2)` of the cusp `a / c` of `Γ₀(m)`.

Every nonzero `n` splits as `a * c` with `a ∣ p ^ n` and `c` prime to `p`, for an arbitrary `p`:
take `a = gcd n (p ^ n)`. For any base `p` coprime to both `m'` and `n'`, the gcd of `p ^ a * m'`
and `p ^ b * n'` splits as `gcd m' n' * p ^ min a b` (`Nat.gcd_pow_mul_pow_mul`).

Along a coprime factorization `m * n`, the gcd of a divisor `d * e` (with `d ∣ m`, `e ∣ n`) and its
complementary divisor splits as the product of the gcds computed in `m` and in `n`
(`Nat.Coprime.gcd_div_mul_div_mul`).

If a nonzero `m` does not divide some `b`, then `m ≠ 1`, so `2 ≤ m`. Conversely, if `b` is prime to
`m ≥ 2`, then `m ∤ b`, since a divisor of `b` prime to `b` is `1`.

For `c < m`, the quotient `m / gcd (m, c)`, the additive order of `c` modulo `m`, is two exactly
when `2 * c = m`.

A pair `p : Fin 2 → ℕ` of coprime naturals is not zero, since `0` and `0` are not coprime
(`Nat.Coprime.ne_zero`, the analogue of `IsCoprime.ne_zero`).

If the products of two finite families of naturals are coprime and one entry of the first family is
zero, the second family is constantly `1`: a zero entry makes the first product `0`, and `0` is
coprime only to `1`.

## Main results

* `Nat.coprime_add_self_add_right`: shifting an inner summand by `m` preserves coprimality with `m`.
* `Nat.coprime_pow_sub_one`: `q` is coprime to `q ^ N - 1`.
* `Nat.neZero_lcm`: `NeZero (lcm m n)` for nonzero `m` and `n`.
* `Nat.neZero_div_gcd`: `NeZero (n / m.gcd n)` for nonzero `n`.
* `Nat.div_gcd_mul_div_lcm`: `d / gcd (m, d) * (n / lcm (m, d)) = n / m` for divisors `m` and
  `d` of `n`.
* `Nat.gcd_div_gcd_mul_lcm_div_lcm`: `(gcd (d, k) / gcd (e, k)) * (lcm (d, k) / lcm (e, k)) = d / e`
  for `e ∣ d` and `k ≠ 0`.
* `Nat.gcd_div_div`: `gcd (n / m, n / d) = n / lcm (m, d)` for divisors `m` and `d` of `n`.
* `Nat.coprime_div_div_of_lcm_eq`: the cofactors `n / m` and `n / d` are coprime when
  `lcm (m, d) = n ≠ 0`.
* `Nat.Coprime.pos_right_of_ne_one`: the second of two coprime naturals is positive if the first
  differs from one.
* `Nat.Coprime.ne_zero`: a coprime pair `p : Fin 2 → ℕ` is not zero.
* `Nat.Coprime.eq_one_of_exists_eq_zero`: coprime products and a zero entry in one family force the
  other family to be `1`.
* `Nat.gcd_mul_right_div_gcd`: `m.gcd (n * k) = m.gcd n * (m / m.gcd n).gcd k`.
* `Nat.dvd_mul_left_iff_div_gcd_dvd`: for `m ≠ 0`, `m ∣ n * k ↔ m / m.gcd n ∣ k`.
* `Nat.mul_div_gcd_eq_lcm`: `m * (n / m.gcd n) = m.lcm n`.
* `Nat.mul_div_gcd_eq_div_gcd_mul`: `m * (n / m.gcd n) = m / m.gcd n * n`.
* `Nat.gcd_sq_eq_gcd_mul_gcd_div`: `m.gcd (a ^ 2) = g * g.gcd (m / g)` for `g = a.gcd m`.
* `Nat.exists_eq_mul_dvd_pow_coprime`: every nonzero `n` is `a * c` with `a ∣ p ^ n` and `c` prime
  to `p`.
* `Nat.gcd_pow_mul_pow_mul`: the gcd splits at a base `p` coprime to the complementary factors.
* `Nat.Coprime.gcd_div_mul_div_mul`: for coprime `m` and `n` with `d ∣ m` and `e ∣ n`,
  `gcd (m / d * (n / e)) (d * e) = gcd (m / d) d * gcd (n / e) e`.
* `Nat.two_le_of_not_dvd`: if a nonzero `m` does not divide `b`, then `2 ≤ m`.
* `Nat.Coprime.not_dvd_of_two_le`: if `b` is prime to `m ≥ 2`, then `m ∤ b`.
* `Nat.div_gcd_eq_two_iff`: for `c < m`, `m / gcd (m, c) = 2` exactly when `2 * c = m`.

## Provenance

`Nat.Coprime.gcd_div_mul_div_mul` is extracted from the multiplicativity proof of the gcd–totient
divisor sum in `TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi`, which adapts the arithmetic
identity in Xiangmiao Yin’s
[count of Cox representatives](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean#L1-L257).
-/

public section

namespace Nat

/-- The only natural number coprime to zero is one. Thus if the first of a coprime pair
differs from one, the second is positive. -/
theorem Coprime.pos_right_of_ne_one {m n : ℕ} (h : m.Coprime n) (hm : m ≠ 1) : 0 < n :=
  Nat.pos_of_ne_zero fun hn ↦ hm ((Nat.coprime_zero_right m).mp (hn ▸ h))

/-- The least common multiple of two nonzero natural numbers is nonzero. -/
instance neZero_lcm (m n : ℕ) [NeZero m] [NeZero n] : NeZero (lcm m n) :=
  ⟨lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

/-- The quotient of a nonzero natural number by its gcd with another one is nonzero. -/
instance neZero_div_gcd (m n : ℕ) [NeZero n] : NeZero (n / m.gcd n) :=
  ⟨(Nat.div_gcd_pos_of_pos_right m (Nat.pos_of_ne_zero (NeZero.ne n))).ne'⟩

/-- For divisors `m` and `d` of `n`, `d / gcd (m, d) * (n / lcm (m, d)) = n / m`. For the
cyclic group of order `n`, an orbit of size `n / m` splits into `n / lcm (m, d)` orbits of the
subgroup of order `d`, each of size `d / gcd (m, d)`. -/
theorem div_gcd_mul_div_lcm {n m d : ℕ} (hm : m ∣ n) (hd : d ∣ n) :
    d / m.gcd d * (n / m.lcm d) = n / m := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Nat.eq_zero_of_zero_dvd hd]
  rw [Nat.div_mul_div_comm (Nat.gcd_dvd_right m d) (Nat.lcm_dvd hm hd), Nat.gcd_mul_lcm,
    mul_comm m d, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hd0)]

/-- For `e ∣ d` and `k ≠ 0`, `(gcd (d, k) / gcd (e, k)) * (lcm (d, k) / lcm (e, k)) = d / e`. -/
theorem gcd_div_gcd_mul_lcm_div_lcm {d e k : ℕ} (he : e ∣ d) (hk : 0 < k) :
    d.gcd k / e.gcd k * (d.lcm k / e.lcm k) = d / e := by
  rw [Nat.div_mul_div_comm (Nat.gcd_dvd_gcd_of_dvd_left k he) (Nat.lcm_dvd_lcm_of_dvd_left k he),
    Nat.gcd_mul_lcm, Nat.gcd_mul_lcm, Nat.mul_div_mul_right _ _ hk]

/-- For divisors `m` and `d` of `n`, `gcd (n / m, n / d) = n / lcm (m, d)`. -/
theorem gcd_div_div {n m d : ℕ} (hm : m ∣ n) (hd : d ∣ n) :
    (n / m).gcd (n / d) = n / m.lcm d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp_all
  rw [← div_gcd_mul_div_lcm hm hd, ← div_gcd_mul_div_lcm hd hm, Nat.lcm_comm d m,
    Nat.gcd_mul_right, Nat.gcd_comm d m, Nat.gcd_comm (d / _),
    (coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d hm0)).gcd_eq_one, one_mul]

/-- If `lcm (m, d) = n ≠ 0`, the cofactors `n / m` and `n / d` are coprime. -/
theorem coprime_div_div_of_lcm_eq {n m d : ℕ} (h : m.lcm d = n) (hn : n ≠ 0) :
    (n / m).Coprime (n / d) := by
  subst h
  rw [Nat.Coprime, gcd_div_div (Nat.dvd_lcm_left m d) (Nat.dvd_lcm_right m d),
    Nat.div_self (Nat.pos_of_ne_zero hn)]

/-- Shifting an inner summand by `m` preserves coprimality with `m`. -/
@[simp]
theorem coprime_add_self_add_right {m n k : ℕ} : Coprime m (n + m + k) ↔ Coprime m (n + k) := by
  rw [Nat.add_right_comm n m k, coprime_add_self_right]

/-- If `q ≠ 0` and `N ≠ 0`, then `q` is coprime to `q ^ N - 1`. -/
theorem coprime_pow_sub_one {q N : ℕ} (hq : q ≠ 0) (hN : N ≠ 0) : q.Coprime (q ^ N - 1) :=
  .of_dvd_left (dvd_pow_self q hN) <|
    (coprime_self_sub_right (one_le_pow N q (Nat.pos_of_ne_zero hq))).2 (coprime_one_right _)

/-- If `p : Fin 2 → ℕ` satisfies `(p 0).Coprime (p 1)`, then `p ≠ 0`; compare
`IsCoprime.ne_zero`. -/
theorem Coprime.ne_zero {p : Fin 2 → ℕ} (h : (p 0).Coprime (p 1)) : p ≠ 0 := by
  rintro rfl
  exact not_coprime_zero_zero h

/-- If the products of two finite families of naturals are coprime and some entry of the first
family is zero, then the second family is constantly `1`: a zero entry makes the first product
`0`, and `Nat.Coprime 0 m` holds only for `m = 1`. -/
theorem Coprime.eq_one_of_exists_eq_zero {ι : Type*} [Fintype ι] {x y : ι → ℕ}
    (hc : Nat.Coprime (∏ i, x i) (∏ i, y i)) (hx : ∃ i, x i = 0) : y = 1 := by
  obtain ⟨i, hi⟩ := hx
  have hx0 : (∏ i, x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hy1 : (∏ i, y i) = 1 := (Nat.coprime_zero_left _).mp (hx0 ▸ hc)
  exact funext fun j ↦ Nat.dvd_one.mp (hy1 ▸ Finset.dvd_prod_of_mem y (Finset.mem_univ j))

/-- `gcd d (m * k) * (m * k)` divides `k² * (gcd d m * m)`. -/
theorem gcd_mul_mul_dvd_sq_mul (d m k : ℕ) :
    gcd d (m * k) * (m * k) ∣ k ^ 2 * (gcd d m * m) := by
  have h : gcd d (m * k) ∣ gcd d m * k :=
    (gcd_mul_right_dvd_mul_gcd d m k).trans (Nat.mul_dvd_mul_left _ (gcd_dvd_right d k))
  exact (Nat.mul_dvd_mul_right h (m * k)).trans (dvd_of_eq (by simp only [pow_two]; ac_rfl))

/-- Factoring `m.gcd n` out of `m.gcd (n * k)`: the remaining common divisor with `k` is the gcd
with `m / m.gcd n`. -/
theorem gcd_mul_right_div_gcd (m n k : ℕ) :
    m.gcd (n * k) = m.gcd n * (m / m.gcd n).gcd k := by
  rcases Nat.eq_zero_or_pos (m.gcd n) with hg0 | hg
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg0
    simp
  have hm : m.gcd n * (m / m.gcd n) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn : m.gcd n * (n / m.gcd n) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hcop : Nat.Coprime (n / m.gcd n) (m / m.gcd n) := (Nat.coprime_div_gcd_div_gcd hg).symm
  calc m.gcd (n * k)
      = (m.gcd n * (m / m.gcd n)).gcd (m.gcd n * ((n / m.gcd n) * k)) := by
          rw [hm, ← mul_assoc, hn]
    _ = m.gcd n * (m / m.gcd n).gcd ((n / m.gcd n) * k) :=
          Nat.gcd_mul_left (m.gcd n) (m / m.gcd n) ((n / m.gcd n) * k)
    _ = m.gcd n * (m / m.gcd n).gcd k := by
          rw [hcop.gcd_mul_left_cancel_right k]

/-- For nonzero `m`, `m ∣ n * k` if and only if `m / m.gcd n ∣ k`. -/
theorem dvd_mul_left_iff_div_gcd_dvd {m n k : ℕ} (hm : m ≠ 0) :
    m ∣ n * k ↔ m / m.gcd n ∣ k := by
  have hg : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)
  rw [← Nat.gcd_eq_left_iff_dvd, Nat.gcd_mul_right_div_gcd, ← Nat.gcd_eq_left_iff_dvd]
  conv_lhs => rhs; rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
  exact mul_right_inj' hg.ne'

/-- Moving a positive `m` up to `Nat.lcm m n` multiplies it by a positive factor. -/
theorem lcm_div_left_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 0 < Nat.lcm m n / m :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hn.ne'))
    (Nat.dvd_lcm_left m n)) hm

/-- Moving a positive `n` up to `Nat.lcm m n` multiplies it by a positive factor. -/
theorem lcm_div_right_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 0 < Nat.lcm m n / n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hn.ne'))
    (Nat.dvd_lcm_right m n)) hn

/-- `m * (n / gcd m n) = lcm m n`. -/
theorem mul_div_gcd_eq_lcm (m n : ℕ) : m * (n / m.gcd n) = m.lcm n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hg : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm0)
  rw [← Nat.mul_div_assoc m (Nat.gcd_dvd_right m n), ← Nat.gcd_mul_lcm m n,
    Nat.mul_div_cancel_left _ hg]

/-- `m * (n / gcd m n) = m / gcd m n * n`: both sides are `m * n / gcd m n`. In particular `n`
divides `m * (n / gcd m n)`. -/
theorem mul_div_gcd_eq_div_gcd_mul (m n : ℕ) : m * (n / m.gcd n) = m / m.gcd n * n := by
  rw [← Nat.mul_div_assoc m (Nat.gcd_dvd_right m n), Nat.div_mul_right_comm (Nat.gcd_dvd_left m n)]

/-- The gcd of `m` with a square: `m.gcd (a ^ 2) = g * g.gcd (m / g)` for `g = a.gcd m`. Writing
`a = a' g` and `m = m' g` with `a'` prime to `m'`, both sides are `g * g.gcd m'`. -/
theorem gcd_sq_eq_gcd_mul_gcd_div (m a : ℕ) :
    m.gcd (a ^ 2) = a.gcd m * (a.gcd m).gcd (m / a.gcd m) := by
  rcases Nat.eq_zero_or_pos (a.gcd m) with hg | hg
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg
    simp
  obtain ⟨g, a', m', hg0, hco, rfl, rfl⟩ := Nat.exists_coprime' hg
  -- the right side: `a' * g` and `m' * g` have gcd `g`, and `(m' * g) / g = m'`
  have hrhs : (a' * g).gcd (m' * g) = g := by rw [Nat.gcd_mul_right, hco, one_mul]
  -- the left side: `(a' * g) ^ 2 = g * (g * a' ^ 2)`, and `a' ^ 2` is prime to `m'`
  have hlhs : (m' * g).gcd ((a' * g) ^ 2) = g * g.gcd m' := by
    have hsq : (a' * g) ^ 2 = g * (g * a' ^ 2) := by
      rw [mul_pow, sq g, Nat.mul_comm (a' ^ 2) (g * g), Nat.mul_assoc]
    rw [hsq, Nat.mul_comm m' g, Nat.gcd_mul_left,
      Nat.Coprime.gcd_mul_right_cancel_right _ (hco.pow_left 2), Nat.gcd_comm]
  rw [hlhs, hrhs, Nat.mul_div_cancel _ hg0]

/-- **Splitting off the part of `n` that divides a power of `p`.** Every nonzero `n` is `a * c`
with `a ∣ p ^ n` and `c` prime to `p`, for every `p`, prime or not. Take `a = gcd n (p ^ n)`: a
common divisor `d` of `c = n / a` and `p` satisfies `d ^ n ∣ a ∣ n`, which forces `d = 1`, since
`n < d ^ n` when `d ≥ 2`. -/
theorem exists_eq_mul_dvd_pow_coprime {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    ∃ a c, n = a * c ∧ a ∣ p ^ n ∧ c.Coprime p := by
  have hg : 0 < n.gcd (p ^ n) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  have hnc : n = n.gcd (p ^ n) * (n / n.gcd (p ^ n)) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  refine ⟨_, _, hnc, Nat.gcd_dvd_right _ _, ?_⟩
  have hpn : p ^ n = n.gcd (p ^ n) * (p ^ n / n.gcd (p ^ n)) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  -- `d = gcd (n / gcd n (p ^ n)) p` is prime to `p ^ n / gcd n (p ^ n)`, so `d ^ n` divides
  -- `gcd n (p ^ n)`.
  have hdn : (n / n.gcd (p ^ n)).gcd p ^ n ∣ n :=
    ((((Nat.coprime_div_gcd_div_gcd hg).coprime_dvd_left (Nat.gcd_dvd_left _ p)).pow_left n
      ).dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ p) n).trans
        (dvd_of_eq hpn))).trans (Nat.gcd_dvd_left _ _)
  have hd0 : (n / n.gcd (p ^ n)).gcd p ≠ 0 :=
    Nat.gcd_ne_zero_left (right_ne_zero_of_mul (hnc ▸ hn))
  by_contra hd
  exact (Nat.lt_pow_self (by unfold Coprime at hd; lia)).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)

/-- **The gcd splits at a coprime base.** If `p` is coprime to both `m'` and `n'`, then
`gcd (p^a·m') (p^b·n') = gcd m' n' · p ^ min a b`.

No primality or positivity is assumed: for `p = 0`, coprimality forces `m' = n' = 1`, and for
`m' = 0` or `n' = 0`, it forces `p = 1`. -/
theorem gcd_pow_mul_pow_mul {p a b m' n' : ℕ} (hm' : p.Coprime m') (hn' : p.Coprime n') :
    Nat.gcd (p ^ a * m') (p ^ b * n') = Nat.gcd m' n' * p ^ min a b := by
  have hgcd_pp : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rcases le_total a b with h | h
    · rw [Nat.gcd_eq_left (pow_dvd_pow p h), min_eq_left h]
    · rw [Nat.gcd_eq_right (pow_dvd_pow p h), min_eq_right h]
  rw [(hm'.pow_left a).mul_gcd, (hn'.pow_left a).symm.gcd_mul_right_cancel_right,
    (hm'.pow_left b).gcd_mul_left_cancel_right, hgcd_pp, mul_comm]

/-- **The gcd of complementary divisors splits along a coprime factorization.** For coprime `m`
and `n` with `d ∣ m` and `e ∣ n`, the gcd of the divisor `d * e` of `m * n` and its complementary
divisor `m / d * (n / e)` is `gcd (m / d) d * gcd (n / e) e`. -/
theorem Coprime.gcd_div_mul_div_mul {m n d e : ℕ} (hmn : m.Coprime n) (hd : d ∣ m) (he : e ∣ n) :
    Nat.gcd (m / d * (n / e)) (d * e) = Nat.gcd (m / d) d * Nat.gcd (n / e) e := by
  have hde : d.Coprime e := (hmn.coprime_dvd_left hd).coprime_dvd_right he
  have hNd : (n / e).Coprime d :=
    ((hmn.coprime_dvd_left hd).coprime_dvd_right (Nat.div_dvd_of_dvd he)).symm
  have hMe : (m / d).Coprime e :=
    (hmn.coprime_dvd_left (Nat.div_dvd_of_dvd hd)).coprime_dvd_right he
  rw [hde.gcd_mul, hNd.gcd_mul_right_cancel, hMe.gcd_mul_left_cancel]

/-- If a nonzero `m` does not divide `b`, then `2 ≤ m`. -/
theorem two_le_of_not_dvd {m b : ℕ} [NeZero m] (hb : ¬m ∣ b) : 2 ≤ m :=
  (Nat.two_le_iff m).2 ⟨NeZero.ne m, by rintro rfl; exact hb (one_dvd b)⟩

/-- If `b` is prime to `m ≥ 2`, then `m ∤ b`. -/
theorem Coprime.not_dvd_of_two_le {m b : ℕ} (hb : b.Coprime m) (hm : 2 ≤ m) : ¬m ∣ b :=
  fun h ↦ by have := (Nat.coprime_comm.mp hb).eq_one_of_dvd h; lia

/-- For `c < m`, the quotient `m / gcd (m, c)` is two exactly when `2 * c = m`: in the cyclic
group of order `m`, the element `c` has order two exactly when it is `m / 2`. -/
theorem div_gcd_eq_two_iff {m c : ℕ} (hc : c < m) : m / m.gcd c = 2 ↔ 2 * c = m := by
  constructor
  · intro h
    have hm : m = 2 * m.gcd c := by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_left m c)
      rw [h] at this
      omega
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right m c
    rcases k with _ | _ | k
    · simp only [mul_zero] at hk
      subst hk
      rw [Nat.gcd_zero_right] at hm
      omega
    · rw [zero_add, mul_one] at hk
      rw [← hk] at hm
      omega
    · have : m.gcd c * 2 ≤ m.gcd c * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  · rintro rfl
    rw [Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (by omega)]

end Nat
