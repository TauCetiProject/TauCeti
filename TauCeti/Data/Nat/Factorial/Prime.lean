/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Data.Nat.Digits

/-!
# Prime divisibility and multiplicities of factorials

## Main results

* `Nat.Prime.sq_dvd_factorial_iff`: the square of a prime `p` divides `n!` if and only if
  `2 * p ≤ n`.
* `Nat.Prime.factorial_mul_eq_pow_of_ordCompl_mul_eq_pow`: for `p` prime, in a semiring,
  `n! * y = p ^ n` as soon as `ordCompl[p] n! * y = p ^ (n - (n!).factorization p)`. So any solution
  `y` of the second equation, whose coefficient of `y` is the prime-to-`p` part of `n!`, can
  serve as `pⁿ / n!`. The second equation has exactly one solution when that part is invertible
  in the semiring; in general it can have several.

The first result is the square analogue of Mathlib's `Nat.Prime.dvd_factorial`. In particular
`p ^ 2` does not divide `p!`, the order of the permutation group on `p` points, so it does not
divide the order of any of its subgroups.

## Factorial multiplicity bounds

* `TauCeti.div_le_multiplicity_factorial`: `n / p ≤ multiplicity p n!` for `p ≠ 1`.
* `Nat.multiplicity_factorial_le_ascFactorial`: the multiplicity in a positive rising factorial
  is at least that in the factorial of its length.
* `Nat.multiplicity_factorial_le_add_ascFactorial`: the bound for the multiplicity of a prime lost
  when truncating a factorial by a fixed length.
* `Nat.multiplicity_factorial_add_le` and `Nat.multiplicity_factorial_add_add_le`: the prime
  multiplicity lost when splitting a factorial into two or three factorials is bounded by
  one or two copies, respectively, of the base-prime logarithm of the total.
* `Nat.Prime.sub_one_mul_multiplicity_factorial_natCast`: Legendre's formula
  `(p - 1) v_p(n!) = n - s_p(n)` in `ℤ`, with `s_p` the base-`p` digit sum.
* `Nat.Prime.sub_one_mul_pow_mul_multiplicity_factorial_sub_le` and
  `Nat.Prime.sub_one_mul_pow_mul_multiplicity_factorial_sub_eq`: the points `(j, -v_p(j!))` with
  `⌊j / pᵗ⌋ ≤ Q` lie on or above the line of slope `-(pᵗ - 1) / ((p - 1) pᵗ)` through
  `(pᵗ Q, -v_p((pᵗ Q)!))`, and the point `(p^(t+1) ⌊Q / p⌋, -v_p((p^(t+1) ⌊Q / p⌋)!))` lies on it.
  These give the `p`-adic Newton polygon of the truncated exponential series.

The three-summand bound follows `New.Data.padicValNat_factorial_add_add_le` in
`grh/src/New/Derivatives/Sharpness/NearPairs.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
The two line lemmas are adapted from `POLY/Irreducibility/Coleman.lean` of B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>).
-/

public section

namespace Nat.Prime

/-- The square of a prime `p` divides `n!` if and only if `2 * p ≤ n`. -/
theorem sq_dvd_factorial_iff {p n : ℕ} (hp : p.Prime) : p ^ 2 ∣ n ! ↔ 2 * p ≤ n := by
  have h2p : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp.two_le
  rcases lt_or_ge n (p ^ 2) with hn | hn
  · rw [hp.pow_dvd_factorial_iff (Nat.log_lt_of_lt_pow' two_ne_zero hn)]
    simp [Nat.le_div_iff_mul_le hp.pos]
  · exact iff_of_true (Nat.dvd_factorial (pow_pos hp.pos 2) hn) (h2p.trans hn)

/-- For `p` prime, in a semiring, `n ! * y = p ^ n` as soon as `ordCompl[p] n ! * y` is
`p ^ (n - (n !).factorization p)`, since `n ! = p ^ (n !).factorization p * ordCompl[p] n !` and
`(n !).factorization p ≤ n`. -/
theorem factorial_mul_eq_pow_of_ordCompl_mul_eq_pow {R : Type*} [Semiring R] {p n : ℕ}
    (hp : p.Prime) {y : R} (hy : (ordCompl[p] n ! : R) * y = p ^ (n - (n !).factorization p)) :
    (n ! : R) * y = p ^ n := by
  have hle : (n !).factorization p ≤ n :=
    (factorization_factorial_le_div_pred hp n).trans (div_le_self _ _)
  have hfac : (p : R) ^ (n !).factorization p * (ordCompl[p] n ! : R) = n ! := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → R) (ordProj_mul_ordCompl_eq_self (n !) p)
  rw [← hfac, mul_assoc, hy, ← pow_add, Nat.add_sub_cancel' hle]

end Nat.Prime

namespace TauCeti

/-- The factorial of `n` contains at least `n / p` factors of every natural base `p ≠ 1`,
including composite bases and the zero base. -/
theorem div_le_multiplicity_factorial {p n : ℕ} (hp : p ≠ 1) :
    n / p ≤ multiplicity p n.factorial := by
  rcases p.eq_zero_or_pos with rfl | hp0
  · simp
  have hpow (k : ℕ) : p ^ k ∣ (p * k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp0 le_rfl)).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  apply (Nat.pow_dvd_iff_le_multiplicity hp (Nat.factorial_ne_zero n)).mp
  exact (hpow (n / p)).trans (Nat.factorial_dvd_factorial (by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self n p))

end TauCeti

namespace Nat

/-- A rising factorial starting at `m + 1` has at least the multiplicity of the factorial of
its length, at any natural base `p`. -/
theorem multiplicity_factorial_le_ascFactorial {p : ℕ} (m n : ℕ) :
    multiplicity p n.factorial ≤ multiplicity p ((m + 1).ascFactorial n) := by
  by_cases hp : p = 1
  · simp [hp]
  exact (Nat.pow_dvd_iff_le_multiplicity hp (Nat.ascFactorial_pos m n).ne').mp
    ((pow_multiplicity_dvd ..).trans (Nat.factorial_dvd_ascFactorial _ _))

/-- The prime multiplicity lost by truncating `l` by `n` is at most that of the rising factorial
of length `n` starting at `l - n + 1`, including when `l < n`. -/
theorem multiplicity_factorial_le_add_ascFactorial {p : ℕ} [hp : Fact p.Prime] (l n : ℕ) :
    multiplicity p l.factorial ≤ multiplicity p (l - n).factorial +
      multiplicity p ((l - n + 1).ascFactorial n) := by
  have hfin : FiniteMultiplicity p ((l - n).factorial * (l - n + 1).ascFactorial n) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,
      Nat.mul_pos (Nat.factorial_pos _) (Nat.ascFactorial_pos (l - n) n)⟩
  rw [← _root_.multiplicity_mul hp.out.prime hfin, Nat.factorial_mul_ascFactorial,
    Nat.sub_add_eq_max]
  exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Nat.factorial_ne_zero _)).mp
    ((pow_multiplicity_dvd ..).trans (Nat.factorial_dvd_factorial (le_max_left _ _)))

/-- The multiplicity of a prime in the factorial of a sum is bounded by the two factorial
multiplicities plus the logarithm of the sum. -/
theorem multiplicity_factorial_add_le {p : ℕ} [hp : Fact p.Prime] (i j : ℕ) :
    multiplicity p (i + j).factorial ≤
    multiplicity p i.factorial + multiplicity p j.factorial + Nat.log p (i + j) := by
  have hchoose := Nat.factorization_choose_le_log (p := p) (n := i + j) (k := j)
  have hc := (Nat.choose_pos (Nat.le_add_left j i)).ne'
  simp only [Nat.multiplicity_eq_factorization hp.out]
  rw [← Nat.add_choose_mul_factorial_mul_factorial i j,
    Nat.factorization_mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul hc (Nat.factorial_ne_zero _), add_apply, add_apply]
  omega

/-- Splitting a factorial into three summands loses at most twice the base-prime logarithm
of their total from its prime multiplicity. -/
theorem multiplicity_factorial_add_add_le {p : ℕ} [Fact p.Prime] (u v w : ℕ) :
    multiplicity p (u + v + w)! ≤
      multiplicity p u.factorial + multiplicity p v.factorial + multiplicity p w.factorial +
        2 * Nat.log p (u + v + w) := by
  have hlog := Nat.log_mono_right (b := p) (Nat.le_add_right (u + v) w)
  have huv := multiplicity_factorial_add_le (p := p) u v
  have huvw := multiplicity_factorial_add_le (p := p) (u + v) w
  omega

/-- **Legendre's formula in `ℤ`**: `(p - 1) v_p(n!) = n - s_p(n)`, where `s_p(n)` is the
base-`p` digit sum of `n`. -/
theorem Prime.sub_one_mul_multiplicity_factorial_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℤ) - 1) * multiplicity p n ! = n - (p.digits n).sum := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (hp.sub_one_mul_multiplicity_factorial (n := n))
  rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub (digit_sum_le p n), Nat.cast_one] at h

/-- **The line through `(pᵗ Q, -v_p((pᵗ Q)!))` of slope `-(pᵗ - 1) / ((p - 1) pᵗ)`.** If
`⌊j / pᵗ⌋ ≤ Q`, then `(p - 1) pᵗ (v_p(j!) - v_p((pᵗ Q)!)) ≤ (pᵗ - 1) (j - pᵗ Q)`: the point
`(j, -v_p(j!))` lies on or above that line. -/
theorem Prime.sub_one_mul_pow_mul_multiplicity_factorial_sub_le {p t j Q : ℕ} (hp : p.Prime)
    (hj : j / p ^ t ≤ Q) :
    ((p : ℤ) - 1) * p ^ t * ((multiplicity p j ! : ℤ) - multiplicity p (p ^ t * Q)!) ≤
      ((p : ℤ) ^ t - 1) * ((j : ℤ) - p ^ t * Q) := by
  have hpt : 0 < p ^ t := pow_pos hp.pos t
  have hr : j % p ^ t < p ^ t := mod_lt j hpt
  have hsj := sum_digits_add_pow_mul hr (j / p ^ t)
  rw [mod_add_div] at hsj
  have hsN : (p.digits (p ^ t * Q)).sum = (p.digits Q).sum := by
    simpa using sum_digits_add_pow_mul hpt Q
  -- The last `t` digits `r = j % pᵗ` of `j` satisfy `r ≤ pᵗ s_p(r)`, as `s_p(r) ≥ 1` for `r ≠ 0`.
  have hsr : j % p ^ t ≤ p ^ t * (p.digits (j % p ^ t)).sum := by
    rcases eq_or_ne (j % p ^ t) 0 with h0 | h0
    · rw [h0]; exact zero_le _
    · have := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (hp := ⟨hp⟩) h0
      rw [hp.sub_one_mul_multiplicity_factorial] at this
      exact hr.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmono := monotone_sub_sum_digits p hj
  have hq := digit_sum_le p (j / p ^ t)
  have hQ := digit_sum_le p Q
  have h1 := hp.sub_one_mul_multiplicity_factorial_natCast j
  have h2 := hp.sub_one_mul_multiplicity_factorial_natCast (p ^ t * Q)
  rw [hsj, Nat.cast_add] at h1
  rw [hsN, Nat.cast_mul, Nat.cast_pow] at h2
  have hj' : (j : ℤ) = (j % p ^ t : ℕ) + (p : ℤ) ^ t * (j / p ^ t : ℕ) := by
    exact_mod_cast (mod_add_div j (p ^ t)).symm
  have hsr' : ((j % p ^ t : ℕ) : ℤ) ≤ (p : ℤ) ^ t * (p.digits (j % p ^ t)).sum := by
    exact_mod_cast hsr
  have hmono' : ((j / p ^ t : ℕ) : ℤ) - (p.digits (j / p ^ t)).sum ≤ Q - (p.digits Q).sum := by
    simp only at hmono
    omega
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ t := by positivity
  rw [show ((p : ℤ) - 1) * p ^ t * ((multiplicity p j ! : ℤ) - multiplicity p (p ^ t * Q)!) =
    (p : ℤ) ^ t * (((p : ℤ) - 1) * multiplicity p j !) -
      (p : ℤ) ^ t * (((p : ℤ) - 1) * multiplicity p (p ^ t * Q)!) by ring, h1, h2, hj']
  nlinarith [mul_le_mul_of_nonneg_left hmono' hP]

/-- For `N_t = pᵗ Q` and `N_{t+1} = p^(t+1) ⌊Q / p⌋`, the two possibly coincident points
`(N, -v_p(N!))` at these indices lie on the same line of slope `-(pᵗ - 1) / ((p - 1) pᵗ)`.
Equivalently,
`(p - 1) pᵗ (v_p(N_t!) - v_p(N_{t+1}!)) = (pᵗ - 1) (N_t - N_{t+1})`. -/
theorem Prime.sub_one_mul_pow_mul_multiplicity_factorial_sub_eq {p : ℕ} (hp : p.Prime)
    (t Q : ℕ) :
    ((p : ℤ) - 1) * p ^ t *
        ((multiplicity p (p ^ t * Q)! : ℤ) - multiplicity p (p ^ (t + 1) * (Q / p))!) =
      ((p : ℤ) ^ t - 1) * ((p : ℤ) ^ t * Q - p ^ (t + 1) * (Q / p : ℕ)) := by
  have hpt (k q : ℕ) : (p.digits (p ^ k * q)).sum = (p.digits q).sum := by
    simpa using sum_digits_add_pow_mul (pow_pos hp.pos k) q
  have hQ := sum_digits_add_mul (mod_lt Q hp.pos) (Q / p)
  rw [mod_add_div] at hQ
  have h1 := hp.sub_one_mul_multiplicity_factorial_natCast (p ^ t * Q)
  have h2 := hp.sub_one_mul_multiplicity_factorial_natCast (p ^ (t + 1) * (Q / p))
  rw [hpt, hQ] at h1
  rw [hpt] at h2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h1 h2
  have hQ' : (Q : ℤ) = (Q % p : ℕ) + p * (Q / p : ℕ) := by exact_mod_cast (mod_add_div Q p).symm
  rw [show ((p : ℤ) - 1) * p ^ t *
      ((multiplicity p (p ^ t * Q)! : ℤ) - multiplicity p (p ^ (t + 1) * (Q / p))!) =
    (p : ℤ) ^ t * (((p : ℤ) - 1) * multiplicity p (p ^ t * Q)!) -
      (p : ℤ) ^ t * (((p : ℤ) - 1) * multiplicity p (p ^ (t + 1) * (Q / p))!) by ring, h1, h2, hQ']
  ring

end Nat
