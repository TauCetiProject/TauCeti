/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.UnitTrinomial
import TauCeti.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Ljunggren's criterion for signed trinomials

A common complex root of a signed trinomial and its mirror has order dividing six times the
gcd of the exponents. Comparing its powers forces the exceptional congruence and sign
conditions. Thus Mathlib's `Polynomial.IsUnitTrinomial.irreducible_of_coprime'` gives
irreducibility outside those families, even when the middle exponent exceeds half the degree.

See Prasolov, *Polynomials*, Lemma 2.3.2 and Theorem 2.3.5, pp. 62–64.
For an earlier formalization of the classification see bjbraams/lean-POLY at
`ee86ee8`, `POLY/Irreducibility/Trinomial.lean` (statement reference only).
-/

public section

open Polynomial

namespace TauCeti

/-- Ljunggren's exceptional sign and exponent patterns for `Xⁿ + ε Xᵐ + ε'`.
At `n = 2m` exceptionality need not imply reducibility. -/
def IsLjunggrenExceptional (n m : ℕ) (ε ε' : ℤˣ) : Prop :=
  3 ∣ n / n.gcd m + m / n.gcd m ∧
    ((Odd (n / n.gcd m) ∧ Odd (m / n.gcd m) ∧ ε = 1) ∨
      (Even (n / n.gcd m) ∧ ε' = 1) ∨ (Even (m / n.gcd m) ∧ ε = ε'))

variable {n m : ℕ} {ε ε' : ℤˣ}

/-- The three parity cases defining the exceptional families. -/
theorem isLjunggrenExceptional_iff :
    IsLjunggrenExceptional n m ε ε' ↔
      3 ∣ n / n.gcd m + m / n.gcd m ∧
        ((Odd (n / n.gcd m) ∧ Odd (m / n.gcd m) ∧ ε = 1) ∨
          (Even (n / n.gcd m) ∧ ε' = 1) ∨ (Even (m / n.gcd m) ∧ ε = ε')) := (Iff.rfl)

private theorem signed_trinomial_eq (n m : ℕ) (ε ε' : ℤˣ) :
    (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = trinomial 0 m n (ε' : ℤ) ε 1 := by
  simp [trinomial_def, add_comm, add_left_comm]

variable {R : Type*} [CommRing R] {z : R}

private theorem common_root_equations (hm : 0 < m) (hmn : m < n)
    (hz : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0)
    (hz' : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0) :
    z ^ n * z ^ m = (ε : ℤ) ∧ (z ^ n) ^ 2 + (ε' : ℤ) * z ^ n + 1 = 0 := by
  rw [signed_trinomial_eq, trinomial_mirror hm hmn ε'.ne_zero one_ne_zero] at hz'
  simp only [eq_intCast, map_add, map_pow, aeval_X, map_mul, map_intCast, add_zero,
    trinomial_def, pow_zero, mul_one, map_one] at hz hz'
  have he := Int.cast_units_sq (R := R) ε
  have he' := Int.cast_units_sq (R := R) ε'
  have hpow : z ^ (n - m) * z ^ m = z ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn.le]
  -- Subtract ε times the original equation from zᵐ times the mirror equation.
  have hprod : z ^ n * z ^ m = (ε : ℤ) := by
    linear_combination
      (ε' : ℤ) * z ^ m * hz' - (ε' : ℤ) * (ε : ℤ) * hz -
        (ε' : ℤ) * (ε : ℤ) * hpow + (ε' : ℤ) * z ^ m * he -
        (z ^ n * z ^ m - (ε : ℤ)) * he'
  refine ⟨hprod, ?_⟩
  linear_combination z ^ n * hz - (ε : ℤ) * hprod - he

private theorem common_root_cubes (hprod : z ^ n * z ^ m = (ε : ℤ))
    (hquad : (z ^ n) ^ 2 + (ε' : ℤ) * z ^ n + 1 = 0) :
    (z ^ n) ^ 3 = (ε' : ℤ) ∧ (z ^ m) ^ 3 = ((ε * ε' : ℤˣ) : ℤ) := by
  have he' := Int.cast_units_sq (R := R) ε'
  have hn : (z ^ n) ^ 3 = (ε' : ℤ) := by
    linear_combination (z ^ n - (ε' : ℤ)) * hquad + z ^ n * he'
  refine ⟨hn, ?_⟩
  have hp := congrArg (fun x : R => x ^ 3) hprod
  simp only [mul_pow, hn] at hp
  have he := Int.cast_units_sq (R := R) ε
  rw [Units.val_mul, Int.cast_mul]
  linear_combination (ε' : ℤ) * hp - (z ^ m) ^ 3 * he' + (ε : ℤ) * (ε' : ℤ) * he

/-- A common root of a signed trinomial and its mirror satisfies `z^(6 gcd(n,m)) = 1`
over any commutative ring. -/
theorem pow_eq_one_of_aeval_eq_zero_of_aeval_mirror_eq_zero (hm : 0 < m) (hmn : m < n)
    (hz : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0)
    (hz' : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0) :
    z ^ (6 * n.gcd m) = 1 := by
  obtain ⟨hp, hq⟩ := common_root_equations hm hmn hz hz'
  obtain ⟨hn, hm'⟩ := common_root_cubes hp hq
  rw [pow_mul, pow_gcd_eq_one, pow_right_comm, pow_right_comm z 6, show 6 = 3 * 2 by decide]
  rw [pow_mul, pow_mul, hn, hm']
  exact ⟨Int.cast_units_sq _, Int.cast_units_sq _⟩

/-- For positive gcd, the exceptional sign condition is exactly compatibility
of the two prescribed cubes after dividing the exponents by their gcd. -/
theorem isLjunggrenExceptional_iff_pow_eq (hd : 0 < n.gcd m) :
    IsLjunggrenExceptional n m ε ε' ↔
      3 ∣ n / n.gcd m + m / n.gcd m ∧ ε' ^ (m / n.gcd m) = (ε * ε') ^ (n / n.gcd m) := by
  rw [isLjunggrenExceptional_iff]
  apply and_congr_right'
  have hc := Nat.coprime_div_gcd_div_gcd hd
  generalize n / n.gcd m = a, m / n.gcd m = b at hc ⊢
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (ε * ε')]
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · have hd := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
    simp [hc.gcd_eq_one] at hd
  · simp [Nat.even_iff, Nat.odd_iff, Nat.even_iff.mp ha, Nat.odd_iff.mp hb]
  · simp [Nat.even_iff, Nat.odd_iff, Nat.odd_iff.mp ha, Nat.even_iff.mp hb,
      eq_comm (a := (1 : ℤˣ)), mul_eq_one_iff_eq_inv]
  · simp [Nat.even_iff, Nat.odd_iff, Nat.odd_iff.mp ha, Nat.odd_iff.mp hb]

/-- A common root forces Ljunggren's exceptional pattern if both 2 and 3 are nonzero. -/
theorem isLjunggrenExceptional_of_aeval_eq_zero_of_aeval_mirror_eq_zero
    [NeZero (2 : R)] [NeZero (3 : R)]
    (hm : 0 < m) (hmn : m < n)
    (hz : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0)
    (hz' : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0) :
    IsLjunggrenExceptional n m ε ε' := by
  obtain ⟨hp, hq⟩ := common_root_equations hm hmn hz hz'
  obtain ⟨hn, hm'⟩ := common_root_cubes hp hq
  have hcross : (z ^ n) ^ (m / n.gcd m) = (z ^ m) ^ (n / n.gcd m) := by
    rw [← pow_mul, ← pow_mul, ← Nat.mul_div_assoc n (Nat.gcd_dvd_right n m),
      ← Nat.mul_div_assoc m (Nat.gcd_dvd_left n m), mul_comm n m]
  rw [isLjunggrenExceptional_iff_pow_eq (Nat.gcd_pos_of_pos_right n hm)]
  constructor
  · -- The square of the leading power has order exactly three.
    have horder : orderOf ((z ^ n) ^ 2) = 3 := by
      apply orderOf_eq_prime
      · rw [pow_right_comm, hn, Int.cast_units_sq]
      · intro h
        apply NeZero.ne (3 : R)
        linear_combination hq - h + z ^ n * hn - ((z ^ n) ^ 2 + 1) * h
    rw [← horder, orderOf_dvd_iff_pow_eq_one, pow_right_comm, pow_add, hcross]
    rw [← mul_pow, hp, pow_right_comm, Int.cast_units_sq, one_pow]
  · have hcast : (((ε' ^ (m / n.gcd m) : ℤˣ) : ℤ) : R) =
        ((((ε * ε') ^ (n / n.gcd m) : ℤˣ) : ℤ) : R) := by
      simp only [Units.val_pow_eq_pow_val, Int.cast_pow, ← hn, ← hm']
      rw [pow_right_comm, hcross, pow_right_comm]
    by_contra hne
    apply NeZero.ne (2 : R)
    rcases Int.units_eq_one_neg_or_neg_one hne with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simpa [ha, hb, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
        using hcast

/-- **Ljunggren's theorem** (Prasolov, Theorem 2.3.5, p. 63). A non-exceptional signed
trinomial is irreducible in `ℤ[X]`, without a restriction on the ratio of its exponents. -/
theorem irreducible_X_pow_add_C_mul_X_pow_add_C (hm : 0 < m) (hmn : m < n)
    (h : ¬ IsLjunggrenExceptional n m ε ε') :
    Irreducible (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) := by
  refine IsUnitTrinomial.irreducible_of_coprime'
    ⟨0, m, n, hm, hmn, ε', ε, 1, signed_trinomial_eq n m ε ε'⟩ ?_
  exact fun _ ⟨hz, hz'⟩ =>
    h (isLjunggrenExceptional_of_aeval_eq_zero_of_aeval_mirror_eq_zero hm hmn hz hz')

end TauCeti
