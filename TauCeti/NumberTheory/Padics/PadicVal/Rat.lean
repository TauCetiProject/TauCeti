/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# Vanishing and denominators of the `p`-adic valuation of a rational number

This file characterises when the `p`-adic valuation of a nonzero rational number vanishes,
compares the valuations of two rational numbers with sum `1`, and reads the multiplicity of `p` in
the denominator of a rational number off its valuation.

## Main results

* `TauCeti.prime_of_forall_addValuation_eq_padicValRat`: a real additive valuation on `ℚ`
  agreeing with `padicValRat p` on the nonzero rationals, `p ≥ 2`, exists only for prime `p`.
* `padicValRat.eq_zero_iff`: a nonzero rational number has `p`-adic valuation zero
  exactly when `p` divides neither its numerator nor its denominator.
* `padicValRat.finite_setOf_ne_zero`: a rational number has nonzero `p`-adic valuation at only
  finitely many primes `p`.
* `TauCeti.odd_padicValRat_mul_sq_iff`: multiplying by the square of a nonzero rational number
  does not change the parity of the `p`-adic valuation.
* `padicValRat.not_isSquare_of_odd`: a rational number of odd `p`-adic valuation is not a square.
* `padicValRat.natCast_eq_zero_of_lt`: a natural number less than `p` has valuation zero.
* `padicValRat.prime_pow_eq_zero`: a power of a prime `q` has valuation zero at every prime
  `p ≠ q`.
* `padicValRat.eq_of_natCast_ne_zero`: a prime `q` of nonzero `p`-adic valuation is `p`.
* `padicValRat.eq_zero_of_add_eq_one_of_pos` and `padicValRat.eq_of_add_eq_one_of_neg`: if
  `x + y = 1`, then `v_p(x) > 0` forces `v_p(y) = 0`, and `v_p(x) < 0` forces `v_p(y) = v_p(x)`.
* `padicValRat.max_natAbs_eq_of_add_eq_one`: if `x + y = 1`, then `x` and `y` have the common
  denominator `w = x.den`, and `max(|v_p(x)|, |v_p(y)|)` is the largest of the valuations of the
  three terms of `x.num + y.num = w`.
* `padicValRat.toNat_neg`: the multiplicity of `p` in the denominator of `q` is the negative part
  of `v_p(q)`.
* `padicValRat.prod_zpow_of_prime`: the `p`-adic valuation of a monomial `∏ q ∈ T, q ^ e q` in
  distinct primes is the exponent of `p`.
* `Rat.dvd_of_pow_eq_prod_zpow`: if such a monomial is an `n`-th power, `n` divides each exponent.
* `Rat.multiplicity_den_add_of_lt`: if `p` divides the denominator of `r` to a higher power than
  that of `q`, then it divides the denominator of `q + r` to the same power as that of `r`.
-/

public section

namespace Nat.Primes

/-- The valuation at `q` as an integer-valued additive homomorphism on rational units. -/
noncomputable def padicValRatHom (q : Nat.Primes) : Additive ℚˣ →+ ℤ :=
  AddMonoidHom.mk' (fun u ↦ padicValRat q u.toMul) fun u w ↦ by
    have : Fact (q : ℕ).Prime := ⟨q.prop⟩
    simp [padicValRat.mul u.toMul.ne_zero w.toMul.ne_zero]

/-- The homomorphism evaluates to the valuation of the underlying rational number. -/
@[simp]
theorem padicValRatHom_apply (q : Nat.Primes) (u : Additive ℚˣ) :
    q.padicValRatHom u = padicValRat q u.toMul :=
  (rfl)

end Nat.Primes

namespace padicValRat

/-- A nonzero rational number has `p`-adic valuation zero exactly when the prime `p` divides
neither its numerator nor its denominator. -/
theorem eq_zero_iff {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicValRat p q = 0 ↔ ¬ p ∣ q.num.natAbs ∧ ¬ p ∣ q.den := by
  have hnum : padicValInt p q.num = 0 ↔ ¬ p ∣ q.num.natAbs := by
    simp [padicValInt, Nat.multiplicity_eq_zero_iff, hp.out.ne_one, hq]
  have hden : padicValNat p q.den = 0 ↔ ¬ p ∣ q.den := by
    simp [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff, hp.out.ne_one]
  simp only [Nat.padicValNat_def] at hden ⊢
  rw [padicValRat_def, ← hnum, ← hden]
  rcases Rat.num_or_den_zero_padicVal q hp.out with h | h <;> simp [h, hp.out.ne_one, hq]

/-- A rational number has nonzero `p`-adic valuation at only finitely many primes `p`: such a
prime divides its numerator or its denominator. -/
theorem finite_setOf_ne_zero (q : ℚ) : {p : Nat.Primes | padicValRat p q ≠ 0}.Finite := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine (((q.num.natAbs * q.den).primeFactors.finite_toSet).preimage
    Subtype.val_injective.injOn).subset fun p hv ↦ ?_
  have hn : q.num.natAbs * q.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)) q.den_ne_zero
  refine Nat.mem_primeFactors.mpr ⟨p.prop, ?_, hn⟩
  by_contra hdvd
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  exact hv ((eq_zero_iff hq).mpr ⟨fun h ↦ hdvd (dvd_mul_of_dvd_left h _),
    fun h ↦ hdvd (dvd_mul_of_dvd_right h _)⟩)

/-- A rational number whose `p`-adic valuation at a prime `p` is odd is not a square. -/
theorem not_isSquare_of_odd {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (h : Odd (padicValRat p q)) :
    ¬IsSquare q := fun hq ↦
  Int.not_even_iff_odd.mpr h ((Rat.isSquare_iff_even_factorization.mp hq).2 p hp.out)

/-- A natural number less than `p` (possibly `0`) has `p`-adic valuation zero. -/
theorem natCast_eq_zero_of_lt {p m : ℕ} (h : m < p) :
    padicValRat p (m : ℚ) = 0 := by
  rw [← Int.cast_natCast, padicValRat.of_int,
    TauCeti.padicValInt_eq_zero_of_natAbs_lt (by rwa [Int.natAbs_natCast]), Nat.cast_zero]

/-- A power of a prime `q` has `p`-adic valuation zero at every prime `p ≠ q`. -/
theorem prime_pow_eq_zero {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) (m : ℕ) :
    padicValRat p (q ^ m) = 0 := by
  have := Fact.mk hq
  rw [← Nat.cast_pow, padicValRat.of_nat, multiplicity_prime_prime_pow m hpq, Nat.cast_zero]

/-- A prime `q` of nonzero `p`-adic valuation is `p` itself. -/
theorem eq_of_natCast_ne_zero {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (h : padicValRat p q ≠ 0) : p = q := by
  by_contra hpq
  exact h (by simpa using prime_pow_eq_zero hq hpq 1)

/-- If `x + y = 1` and `x` has positive `p`-adic valuation, then `y` has `p`-adic valuation
zero. -/
theorem eq_zero_of_add_eq_one_of_pos {p : ℕ} [Fact p.Prime] {x y : ℚ} (hxy : x + y = 1)
    (hx : 0 < padicValRat p x) : padicValRat p y = 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy' : 1 + -x = y := by linarith
  have h := add_eq_of_lt (p := p) (q := 1) (r := -x) (hy'.symm ▸ hy) one_ne_zero
    (neg_ne_zero.2 hx0) (by rwa [padicValRat.one, padicValRat.neg])
  rwa [padicValRat.one, hy'] at h

/-- If `x + y = 1` and `x` has negative `p`-adic valuation, then `y` has the same `p`-adic
valuation as `x`. -/
theorem eq_of_add_eq_one_of_neg {p : ℕ} [Fact p.Prime] {x y : ℚ} (hxy : x + y = 1)
    (hx : padicValRat p x < 0) : padicValRat p y = padicValRat p x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy' : -x + 1 = y := by linarith
  have hy : y ≠ 0 := by rintro rfl; rw [add_zero] at hxy; simp [hxy] at hx
  have h := add_eq_of_lt (p := p) (q := -x) (r := 1) (hy'.symm ▸ hy) (neg_ne_zero.2 hx0)
    one_ne_zero (by rwa [padicValRat.one, padicValRat.neg])
  rwa [padicValRat.neg, hy'] at h

/-- If `x + y = 1`, write `x = u / w` and `y = v / w` in lowest terms, with `u = x.num`,
`v = y.num` and the common denominator `w = x.den`, so that `u + v = w`. Then at every prime `p`
the larger of `|v_p(x)|` and `|v_p(y)|` is the largest of `v_p(u)`, `v_p(v)` and `v_p(w)`. -/
theorem max_natAbs_eq_of_add_eq_one {p : ℕ} [hp : Fact p.Prime] {x y : ℚ} (hxy : x + y = 1) :
    max (padicValRat p x).natAbs (padicValRat p y).natAbs =
      max (padicValInt p x.num) (max (padicValInt p y.num) (padicValNat p x.den)) := by
  have hden : y.den = x.den := by rw [eq_sub_of_add_eq' hxy]; simp
  have h₁ := eq_zero_of_add_eq_one_of_pos (p := p) hxy
  have h₂ := eq_zero_of_add_eq_one_of_pos (p := p) ((add_comm y x).trans hxy)
  -- a prime cannot divide both the numerator and the denominator of `x`, or of `y`
  have hx := Rat.num_or_den_zero_padicVal x hp.out
  have hy := Rat.num_or_den_zero_padicVal y hp.out
  simp only [padicValRat_def, hden, Nat.padicValNat_def] at h₁ h₂ hx hy ⊢
  omega

/-- The `p`-adic valuation of a rational number is at least minus the multiplicity of `p` in its
denominator. -/
theorem neg_multiplicity_den_le (p : ℕ) (q : ℚ) :
    -(multiplicity p q.den : ℤ) ≤ padicValRat p q := by
  rw [padicValRat_def]
  omega

/-- At a prime `p`, the multiplicity of `p` in the denominator of a rational number is the
negative part of its `p`-adic valuation. -/
theorem toNat_neg {p : ℕ} [hp : Fact p.Prime] (q : ℚ) :
    (-padicValRat p q).toNat = multiplicity p q.den := by
  rw [padicValRat_def]
  rcases Rat.num_or_den_zero_padicVal q hp.out with h | h <;> omega

/-- The `p`-adic valuation of a monomial `∏ q ∈ T, q ^ e q` in distinct primes is `e p` if `p`
occurs among them, and zero otherwise. -/
theorem prod_zpow_of_prime {p : ℕ} [hp : Fact p.Prime] {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime)
    (e : ℕ → ℤ) :
    padicValRat p (∏ q ∈ T, (q : ℚ) ^ e q) = if p ∈ T then e p else 0 := by
  have hne (q : ℕ) (hq : q.Prime) : (q : ℚ) ^ e q ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)
  induction T using Finset.induction with
  | empty => simp
  | insert q T hq ih =>
    have hqp : q.Prime := hT q (Finset.mem_insert_self q T)
    have hT' : ∀ x ∈ T, x.Prime := fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)
    have hqv : padicValRat p (q : ℚ) = if p = q then 1 else 0 := by
      split_ifs with hpq
      · rw [← hpq, padicValRat.self hp.out.one_lt]
      · have := Fact.mk hqp
        rw [padicValRat.of_nat, multiplicity_primes hpq, Nat.cast_zero]
    rw [Finset.prod_insert hq, padicValRat.mul (hne q hqp)
      (Finset.prod_ne_zero_iff.mpr fun x hx ↦ hne x (hT' x hx)), ih hT', padicValRat.zpow, hqv]
    rcases eq_or_ne p q with rfl | hpq
    · simp [hq]
    · simp [hpq]

end padicValRat

namespace Rat

/-- If a monomial `∏ q ∈ S, q ^ e q` in distinct primes is the `n`-th power of a rational number,
then `n` divides every exponent. -/
theorem dvd_of_pow_eq_prod_zpow {n : ℕ} {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℤ)
    {b : ℚ} (h : b ^ n = ∏ q ∈ S, (q : ℚ) ^ e q) {p : ℕ} (hp : p ∈ S) : (n : ℤ) ∣ e p := by
  have : Fact p.Prime := ⟨hS p hp⟩
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.pow, padicValRat.prod_zpow_of_prime hS, ite_eq_left hp] at hv
  exact ⟨padicValRat p b, hv.symm⟩

/-- **Ultrametric property of the denominator.** If `p` divides the denominator of `r` to a higher
power than that of `q`, then it divides the denominator of `q + r` to exactly the same power as
that of `r`. -/
theorem multiplicity_den_add_of_lt {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (h : multiplicity p q.den < multiplicity p r.den) :
    multiplicity p (q + r).den = multiplicity p r.den := by
  have hr := padicValRat.toNat_neg (p := p) r
  have hq := padicValRat.neg_multiplicity_den_le p q
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at h
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hlt : padicValRat p r < padicValRat p q := by omega
  have hrq : r + q ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, padicValRat.neg] at hlt
    exact hlt.false
  rw [← padicValRat.toNat_neg, add_comm, padicValRat.add_eq_of_lt hrq hr0 hq0 hlt, hr]

end Rat

namespace TauCeti

/-- Multiplying a rational number by the square of a nonzero rational number does not change the
parity of its `p`-adic valuation at a prime `p`. -/
@[simp]
theorem odd_padicValRat_mul_sq_iff {p : ℕ} [Fact p.Prime] {q w : ℚ} (hw : w ≠ 0) :
    Odd (padicValRat p (q * w ^ 2)) ↔ Odd (padicValRat p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [padicValRat.mul hq (pow_ne_zero 2 hw), padicValRat.pow]
    simp [Int.odd_add]

/-- An additive valuation on `ℚ` with real values that agrees with `padicValRat p` on the nonzero
rationals, for some `p ≥ 2`, forces `p` to be prime. -/
theorem prime_of_forall_addValuation_eq_padicValRat {p : ℕ} {v : AddValuation ℚ (WithTop ℝ)}
    (hv : ∀ x : ℚ, x ≠ 0 → v x = (((padicValRat p x : ℤ) : ℝ) : WithTop ℝ)) (hp2 : 2 ≤ p) :
    p.Prime := by
  by_contra hp
  obtain ⟨a, ⟨b, rfl⟩, h2a, hab⟩ := Nat.exists_dvd_of_not_prime2 hp2 hp
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hval (c : ℕ) (hc0 : 0 < c) (hc : c < a * b) : v c = 0 := by
    rw [hv _ (by exact_mod_cast hc0.ne'), padicValRat.natCast_eq_zero_of_lt hc]
    simp
  have h := v.map_mul (a : ℚ) b
  rw [← Nat.cast_mul, hv _ (by exact_mod_cast (by omega : a * b ≠ 0)), padicValRat.self hp2,
    hval a (by omega) (by nlinarith),
    hval b hb (by nlinarith)] at h
  norm_num at h

end TauCeti
