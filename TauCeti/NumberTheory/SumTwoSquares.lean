/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Sums of two squares

A prime `p` has at most one representation `p = a² + b²` up to the order and signs of `a` and `b`
(`Nat.Prime.sq_add_sq_unique`), and it has one exactly when `p ≢ 3 (mod 4)`
(`Nat.Prime.eq_sq_add_sq_iff`); the existence is Mathlib's `Nat.Prime.sq_add_sq`.
The argument for uniqueness goes back to Euler: two representations satisfy
`(a d - b c) (a d + b c) = p (a² - c²)` and `(a c + b d)² + (a d - b c)² = p²`, so `p` divides one
of `a d ∓ b c`, which is then `0` or `±p`. Normalising the odd member of an odd prime's
representation to be `1` modulo `4` fixes it (`Nat.Prime.eq_of_sq_add_sq_of_emod_four_eq_one`).

An integer, or a rational number, is a sum of two squares exactly when it is nonnegative and its
valuation at every prime congruent to `3` modulo `4` is even. These are the integer and rational
forms of Fermat's two-square criterion; the rational form describes the norms from the Gaussian
rational field.

Both proofs reduce to Mathlib's `Nat.eq_sq_add_sq_iff`: the integer form through the absolute
value, the rational form after clearing denominators and, in the converse direction, through
`Rat.num_den_even_padicVal_of_even_padicVal`.

In particular a natural number is a sum of two natural squares exactly when it is a sum of two
rational squares (`Nat.eq_sq_add_sq_iff_rat`).

The criterion also shows that a product of two coprime natural numbers is a sum of two squares
exactly when both factors are (`Nat.Coprime.mul_eq_sq_add_sq_iff`): the indicator function of the
sums of two squares is multiplicative.

## References

* L. Euler, *De numeris, qui sunt aggregata duorum quadratorum*, Novi Commentarii academiae
  scientiarum Petropolitanae 4 (1758), 3–40 (E228).
-/

public section

namespace Nat.Prime

variable {p : ℕ} {a b c d : ℤ}

/-- The case of `Nat.Prime.sq_add_sq_unique` in which `p` divides `a d - b c`. -/
private lemma sq_add_sq_unique_of_dvd (hp : p.Prime) (hab : a ^ 2 + b ^ 2 = p)
    (hcd : c ^ 2 + d ^ 2 = p) (hdvd : (p : ℤ) ∣ a * d - b * c) :
    a ^ 2 = c ^ 2 ∧ b ^ 2 = d ^ 2 ∨ a ^ 2 = d ^ 2 ∧ b ^ 2 = c ^ 2 := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  obtain ⟨k, hk⟩ := hdvd
  have hsum : (a * c + b * d) ^ 2 + (p * k) ^ 2 = p ^ 2 := by
    rw [← hk]
    linear_combination (c ^ 2 + d ^ 2) * hab + p * hcd
  -- `|a d - b c| ≤ p` and `p ∣ a d - b c`, so `a d - b c` is `0` or `±p`.
  have hk1 : k ^ 2 ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos (Int.natCast_pos.mpr hp.pos) 2)
    nlinarith [sq_nonneg (a * c + b * d)]
  rcases eq_or_ne k 0 with rfl | hk0
  · -- `a d = b c`, so `p a² = p c²`.
    left
    have h : (p : ℤ) * (a ^ 2 - c ^ 2) = 0 := by
      linear_combination (a * d + b * c) * hk - a ^ 2 * hcd + c ^ 2 * hab
    have h' := sub_eq_zero.mp ((_root_.mul_eq_zero.mp h).resolve_left hp0)
    exact ⟨h', by linarith⟩
  · -- `a c + b d = 0`, so `p (p - a² - c²) = 0`.
    right
    have hk2 : k ^ 2 = 1 := by
      have := lt_of_le_of_ne (sq_nonneg k) (pow_ne_zero 2 hk0).symm
      omega
    have h0 : a * c + b * d = 0 := by
      have : (a * c + b * d) ^ 2 = 0 := by linear_combination hsum - p ^ 2 * hk2
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have h : (p : ℤ) * (p - a ^ 2 - c ^ 2) = 0 := by
      linear_combination (-(a * c - b * d)) * h0 - (p - a ^ 2) * hcd - d ^ 2 * hab
    have h' := sub_eq_zero.mp ((_root_.mul_eq_zero.mp h).resolve_left hp0)
    exact ⟨by linarith, by linarith⟩

/-- **Uniqueness of the representation of a prime as a sum of two squares.** If
`p = a² + b² = c² + d²` for a prime `p`, then `{a², b²} = {c², d²}`. -/
theorem sq_add_sq_unique (hp : p.Prime) (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = p) :
    a ^ 2 = c ^ 2 ∧ b ^ 2 = d ^ 2 ∨ a ^ 2 = d ^ 2 ∧ b ^ 2 = c ^ 2 := by
  have key : (a * d - b * c) * (a * d + b * c) = p * (a ^ 2 - c ^ 2) := by
    linear_combination a ^ 2 * hcd - c ^ 2 * hab
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (Dvd.intro _ key.symm) with h | h
  · exact sq_add_sq_unique_of_dvd hp hab hcd h
  · -- Replace `d` by `-d`.
    have h' : (p : ℤ) ∣ a * -d - b * c := by
      rw [show a * -d - b * c = -(a * d + b * c) by ring]
      exact h.neg_right
    simpa only [neg_sq] using sq_add_sq_unique_of_dvd hp hab (by rwa [neg_sq]) h'

/-- If `p = a² + b² = c² + d²` for a prime `p`, with `a ≡ c ≡ 1 (mod 4)`, then `a = c`. -/
theorem eq_of_sq_add_sq_of_emod_four_eq_one (hp : p.Prime) (hab : a ^ 2 + b ^ 2 = p)
    (hcd : c ^ 2 + d ^ 2 = p) (ha : a % 4 = 1) (hc : c % 4 = 1) : a = c := by
  have h4a := Int.sq_emod_four a
  have h4c := Int.sq_emod_four c
  have hac : a ^ 2 = c ^ 2 := by
    rcases hp.sq_add_sq_unique hab hcd with h | ⟨-, h⟩
    · exact h.1
    · -- Otherwise `b² = c²` is odd too, so `p = a² + b² ≡ 2 (mod 4)` is `2` and `a² = c² = 1`.
      have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right fun h2 ↦ by
        have := sq_nonneg a
        omega
      subst hp2
      have := sq_nonneg a
      have := sq_nonneg c
      omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hac with h | h
  · exact h
  · omega

/-- **Fermat's theorem on sums of two squares.** A prime is a sum of two squares if and only if it
is not congruent to `3` modulo `4`. -/
theorem eq_sq_add_sq_iff (hp : p.Prime) : (∃ x y : ℕ, p = x ^ 2 + y ^ 2) ↔ p % 4 ≠ 3 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, y, rfl⟩
    have hx := Int.sq_emod_four x
    have hy := Int.sq_emod_four y
    norm_cast at hx hy
    lia
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq h
    exact ⟨x, y, hxy.symm⟩

end Nat.Prime

namespace Int

/-- **Fermat's two-square criterion over the integers.** An integer is a sum of two integer squares
if and only if it is nonnegative and has even valuation at every prime congruent to `3` modulo
`4`. -/
theorem eq_sq_add_sq_iff {n : ℤ} :
    (∃ x y : ℤ, n = x ^ 2 + y ^ 2) ↔
      0 ≤ n ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (padicValInt p n) := by
  -- Mathlib's criterion for the absolute value, with the quantifier over all primes.
  have hnat : (∃ x y : ℕ, n.natAbs = x ^ 2 + y ^ 2) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (padicValInt p n) := by
    simp only [Nat.eq_sq_add_sq_iff, padicValInt, Nat.padicValNat_def, Nat.mem_primeFactors]
    refine ⟨fun h p hp hp4 => ?_, fun h p hp hp4 => h p hp.1 hp4⟩
    by_cases hpn : p ∣ n.natAbs ∧ n.natAbs ≠ 0
    · exact h p ⟨hp, hpn⟩ hp4
    · rw [not_and_or, not_not] at hpn
      rcases hpn with hpn | hpn
      · rw [multiplicity_eq_zero_of_not_dvd hpn]
        exact Even.zero
      · rw [hpn, multiplicity_zero_right]
        exact Even.zero
  rw [← hnat]
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨by positivity, x.natAbs, y.natAbs, ?_⟩
    zify
    rw [abs_of_nonneg (by positivity), sq_abs, sq_abs]
  · rintro ⟨hn, x, y, hxy⟩
    exact ⟨x, y, by rw [← Int.natAbs_of_nonneg hn, hxy]; push_cast; ring⟩

end Int

namespace Rat

/-- The sum of two rational squares has even valuation at every prime congruent to `3` modulo
`4`. -/
theorem even_padicValRat_sq_add_sq (x y : ℚ) {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    Even (padicValRat p (x ^ 2 + y ^ 2)) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hzero : x ^ 2 + y ^ 2 = 0
  · simp [hzero]
  -- Clear a common denominator, then use the integral two-square criterion.
  let d : ℕ := x.den * y.den
  let m : ℕ := x.num.natAbs * y.den
  let n : ℕ := y.num.natAbs * x.den
  have hd : (d : ℚ) ≠ 0 := by simp [d, x.den_ne_zero, y.den_ne_zero]
  have hxd : x * (d : ℚ) = x.num * y.den := by
    dsimp [d]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hyd : y * (d : ℚ) = y.num * x.den := by
    dsimp [d]
    push_cast
    rw [mul_comm (x.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have hm : (m : ℚ) ^ 2 = (x.num : ℚ) ^ 2 * (y.den : ℚ) ^ 2 := by
    simp [m, mul_pow, sq_abs]
  have hn : (n : ℚ) ^ 2 = (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 2 := by
    simp [n, mul_pow, sq_abs]
  have hclear : (x ^ 2 + y ^ 2) * (d : ℚ) ^ 2 = (m ^ 2 + n ^ 2 : ℕ) := by
    push_cast
    rw [add_mul, ← mul_pow, ← mul_pow, hxd, hyd, hm, hn]
    ring
  have hN : m ^ 2 + n ^ 2 ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hclear
    exact (mul_ne_zero hzero (pow_ne_zero 2 hd)) hclear
  have heven : Even (multiplicity p (m ^ 2 + n ^ 2)) := by
    by_cases hdiv : p ∣ m ^ 2 + n ^ 2
    · simpa only [Nat.padicValNat_def] using Nat.eq_sq_add_sq_iff.1 ⟨m, n, rfl⟩ p
        (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hN⟩) hp4
    · simp [multiplicity_eq_zero_of_not_dvd hdiv]
  -- The square of the common denominator contributes an even valuation.
  have hv := congrArg (padicValRat p) hclear
  rw [padicValRat.mul hzero (pow_ne_zero 2 hd), padicValRat.pow] at hv
  simp only [padicValRat.of_nat] at hv
  have hevenZ : Even (multiplicity p (m ^ 2 + n ^ 2) : ℤ) := by exact_mod_cast heven
  obtain ⟨t, ht⟩ := hevenZ
  exact ⟨t - multiplicity p d, by omega⟩

/-- A nonnegative rational number with even valuation at every prime congruent to `3` modulo `4`
is a sum of two rational squares. -/
theorem exists_sq_add_sq_of_even_padicValRat {a : ℚ} (ha : 0 ≤ a)
    (h : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (padicValRat p a)) :
    ∃ x y : ℚ, a = x ^ 2 + y ^ 2 := by
  -- Coprimality of numerator and denominator makes both sets of valuations even.
  have hnum : ∃ x y : ℕ, a.num.natAbs = x ^ 2 + y ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.2
    intro p hp hp4
    simpa only [Nat.padicValNat_def, padicValInt] using
      (Rat.num_den_even_padicVal_of_even_padicVal
        (Nat.prime_of_mem_primeFactors hp) (h p (Nat.prime_of_mem_primeFactors hp) hp4)).1
  have hden : ∃ x y : ℕ, a.den = x ^ 2 + y ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.2
    intro p hp hp4
    simpa only [Nat.padicValNat_def] using
      (Rat.num_den_even_padicVal_of_even_padicVal
        (Nat.prime_of_mem_primeFactors hp) (h p (Nat.prime_of_mem_primeFactors hp) hp4)).2
  obtain ⟨x, y, hxy⟩ := hnum
  obtain ⟨u, v, huv⟩ := hden
  -- Represent numerator times denominator, and divide the two coordinates by the denominator.
  obtain ⟨r, s, hrs⟩ := Nat.sq_add_sq_mul hxy huv
  refine ⟨(r : ℚ) / a.den, (s : ℚ) / a.den, ?_⟩
  have hnumcast : (a.num.natAbs : ℚ) = a.num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 ha)]
  have hprod : a * (a.den : ℚ) ^ 2 = (r : ℚ) ^ 2 + (s : ℚ) ^ 2 := by
    have hh := congrArg (fun t : ℕ ↦ (t : ℚ)) hrs
    push_cast at hh
    rw [hnumcast, ← Rat.mul_den_eq_num] at hh
    nlinarith [hh]
  field_simp
  exact hprod

/-- A rational number is a sum of two squares if and only if it is nonnegative and has even
valuation at every prime congruent to `3` modulo `4`. -/
theorem eq_sq_add_sq_iff {a : ℚ} :
    (∃ x y : ℚ, a = x ^ 2 + y ^ 2) ↔
      0 ≤ a ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (padicValRat p a) :=
  ⟨fun ⟨x, y, hxy⟩ ↦ hxy ▸ ⟨add_nonneg (sq_nonneg x) (sq_nonneg y),
      fun _ hp hp4 ↦ even_padicValRat_sq_add_sq x y hp hp4⟩,
    fun ⟨ha, h⟩ ↦ exists_sq_add_sq_of_even_padicValRat ha h⟩

end Rat

namespace Nat

/-- A product of two coprime natural numbers is a sum of two squares if and only if both factors
are. -/
theorem Coprime.mul_eq_sq_add_sq_iff {m n : ℕ} (h : m.Coprime n) :
    (∃ x y : ℕ, m * n = x ^ 2 + y ^ 2) ↔
      (∃ x y : ℕ, m = x ^ 2 + y ^ 2) ∧ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  -- A prime dividing `a` does not divide `b`, so it has the same valuation at `a` and at `a * b`.
  have key {a b : ℕ} (hab : a.Coprime b) (H : ∃ x y : ℕ, a * b = x ^ 2 + y ^ 2) :
      ∃ x y : ℕ, a = x ^ 2 + y ^ 2 := by
    simp only [Nat.eq_sq_add_sq_iff, Nat.padicValNat_def] at H ⊢
    intro q hq hq4
    have hqp := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    have hqb : ¬q ∣ b := fun hdvd ↦
      hqp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab (Nat.dvd_of_mem_primeFactors hq) hdvd)
    have hb : b ≠ 0 := fun h0 ↦ hqb (h0 ▸ dvd_zero q)
    have ha : a ≠ 0 := (Nat.mem_primeFactors.1 hq).2.2
    have := H q (Nat.primeFactors_mono (_root_.dvd_mul_right a b) (mul_ne_zero ha hb) hq) hq4
    rwa [Nat.multiplicity_mul ha hb, multiplicity_eq_zero_of_not_dvd hqb, add_zero] at this
  refine ⟨fun H ↦ ⟨key h H, key h.symm (by rwa [mul_comm])⟩, ?_⟩
  rintro ⟨⟨a, b, rfl⟩, c, d, rfl⟩
  exact Nat.sq_add_sq_mul rfl rfl

/-- A natural number is a sum of two squares of natural numbers if and only if it is a sum of two
squares of rational numbers. -/
theorem eq_sq_add_sq_iff_rat {n : ℕ} :
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ↔ ∃ x y : ℚ, (n : ℚ) = x ^ 2 + y ^ 2 := by
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, by exact_mod_cast h⟩, fun ⟨x, y, h⟩ ↦ ?_⟩
  refine Nat.eq_sq_add_sq_iff.2 fun p hp hp4 ↦ ?_
  have := Rat.even_padicValRat_sq_add_sq x y (Nat.prime_of_mem_primeFactors hp) hp4
  rw [← h, padicValRat.of_nat] at this
  simpa only [Nat.padicValNat_def] using (Int.even_natCast _).1 this

end Nat
