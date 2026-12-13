/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# The Jacobi symbol under reflection of the denominator

Mathlib's `jacobiSym.mod_right` says that for odd `b` the Jacobi symbol `J(a | b)` depends only on
`b` modulo `4 |a|`. This file adds the companion statement for the reflected class `-b`: if `b` and
`b'` are odd and `4 |a|` divides `b + b'`, then `J(a | b') = sign a * J(a | b)`. Together the two
say that `b ↦ J(a | b)`, extended to negative odd `b` by `J(a | -b) = sign a * J(a | b)`, is
periodic modulo `4 |a|` on all odd integers; this is the input that makes the Kronecker symbol
`(D / ·)` of a discriminant a Dirichlet character whose value at `-1` is the sign of `D`.

It also records the form of quadratic reciprocity for an integer numerator `a ≡ 1 (mod 4)`, of
either sign: `J(a | b) = J(b | |a|)` for odd `b`, and that a square factor prime to `b` can be
dropped from the numerator.

Finally, a nonsquare integer `a` is a quadratic nonresidue modulo some odd prime `p`, that is
`J(a | p) = -1`. This is what makes the Kronecker character `(D / ·)` of a nonsquare discriminant
`D` nontrivial.

At the even denominator `2`, Mathlib's Jacobi symbol is the Legendre symbol modulo `2`, so
`J(a | 2)` is `0` for even `a` and `1` for odd `a`. This is the convention of Skorobogatov and
Sofos (§6.1) for quadratic symbols with a prime denominator, and it is not the Kronecker symbol at
`2`.

The proof of the reflection law for a natural numerator is adapted from the proof of Mathlib's
`jacobiSym.mod_right'`: both split off the power of `2` and apply quadratic reciprocity to the odd
part.

## Main statements

* `TauCeti.jacobiSym_eq_sign_mul_of_dvd_add`: `J(a | b') = sign a * J(a | b)` when `b` is odd and
  `4 |a| ∣ b + b'`.
* `TauCeti.jacobiSym_eq_sign_mul_of_emod_four_eq_zero`,
  `TauCeti.jacobiSym_mod_natAbs_of_emod_four_eq_zero`: for `a ≡ 0 (mod 4)` the modulus `4 |a|` in
  both statements can be lowered to `|a|`.
* `TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one`: `J(a | b) = J(b | |a|)` for
  `a ≡ 1 (mod 4)` and odd `b`.
* `TauCeti.jacobiSym_sq_mul_of_isCoprime`: `J(x² y | b) = J(y | b)` for `x` prime to `b`, and
  `TauCeti.jacobiSym_mul_pow_two_mul_mul_of_isCoprime`, its form `J(s x^(2k) y | b) = J(s y | b)`.
* `TauCeti.jacobiSym_prod_left`: the Jacobi symbol of a `Finset` product of numerators is the
  product of the symbols.
* `TauCeti.jacobiSym_eq_one_of_isSquare`: a nonzero Jacobi symbol of a square numerator is `1`.
* `TauCeti.exists_prime_jacobiSym_eq_neg_one`: a nonsquare integer is a quadratic nonresidue
  modulo some odd prime.
* `TauCeti.jacobiSym_val_eq_of_intCast_eq`: `J(x.val | b) = J(a | b)` for an integer `a`
  representing `x : ZMod b`.
* `TauCeti.exists_modEq_one_jacobiSym_eq_neg_one_of_prime`: for an odd prime `p` coprime to `n`,
  some `u ≡ 1 (mod n)` has `J(u | p) = -1` (the Chinese remainder step of
  `TauCeti.exists_prime_jacobiSym_eq_neg_one`).
* `TauCeti.jacobiSym_two_right`: `J(a | 2)` is `0` for even `a` and `1` for odd `a`. So at a prime
  denominator `p`, including `p = 2`, the Jacobi symbol vanishes exactly at the multiples of `p`
  and is the principal character at `p = 2`; this is the convention of Skorobogatov and Sofos,
  §6.1, for quadratic symbols with prime denominator in sieve arguments for conics, and it differs
  from the Kronecker symbol at `2`.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, §1.4.
* A. N. Skorobogatov and E. Sofos, *Schinzel Hypothesis on average and rational points*,
  Invent. Math. 231 (2023), §6.1.
-/

public section

open ZMod

namespace TauCeti

/-- The reflection law for a natural numerator: the sign `sign a` is `1` here. The proof is
adapted from the proof of Mathlib's `jacobiSym.mod_right'`. -/
private theorem jacobiSym_natCast_eq_of_dvd_add (a : ℕ) {b b' : ℕ} (hb : Odd b)
    (h : 4 * a ∣ b + b') : jacobiSym a b' = jacobiSym a b := by
  have h4 : 4 ∣ b + b' := (dvd_mul_right 4 _).trans h
  have hb' : Odd b' := Nat.odd_iff.2 (by have := Nat.odd_iff.1 hb; omega)
  rcases eq_or_ne a 0 with rfl | ha₀
  · rw [mul_zero, zero_dvd_iff] at h
    exact absurd (Nat.eq_zero_of_add_eq_zero_right h) hb.pos.ne'
  obtain ⟨e, a', ha₁', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha₀ 2 (by decide)
  have ha₁ : Odd a' := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ha₁')
  -- Split `J(2 ^ e * a' | ·)` into `χ₈ ^ e` times `J(a' | ·)`, and apply reciprocity to the latter.
  push_cast
  simp only [jacobiSym.mul_left, jacobiSym.pow_left]
  rw [jacobiSym.at_two hb, jacobiSym.at_two hb', jacobiSym.quadratic_reciprocity' ha₁ hb,
    jacobiSym.quadratic_reciprocity' ha₁ hb']
  -- The factor `χ₈ b ^ e` only matters for `e ≥ 1`, when `8 ∣ b + b'` and `χ₈` is even.
  have h₈ : χ₈ b' ^ e = χ₈ b ^ e := by
    rcases e with - | e
    · rw [pow_zero, pow_zero]
    · refine congrArg (· ^ (e + 1)) (χ₈_natCast_eq_of_dvd_add (dvd_trans ?_ h))
      exact ⟨2 ^ e * a', by rw [pow_succ]; ring⟩
  -- The sign of reciprocity flips with `χ₄ b`, and so does `J(b | a')`; the flips cancel.
  have hqr : qrSign b' a' = χ₄ a' * qrSign b a' := by
    rw [qrSign, qrSign, χ₄_natCast_eq_neg_of_dvd_add (dvd_trans (dvd_mul_right 4 _) h),
      jacobiSym.neg _ ha₁]
  have hJ : jacobiSym b' a' = χ₄ a' * jacobiSym b a' := by
    rw [← jacobiSym.neg _ ha₁]
    have hdvd : (a' : ℤ) ∣ b + b' := by
      exact_mod_cast dvd_trans ⟨4 * 2 ^ e, by ring⟩ h
    refine jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ?_).eq
    rw [← neg_add']
    exact hdvd.neg_right
  rw [h₈, hqr, hJ, mul_mul_mul_comm (χ₄ a' : ℤ), χ₄_natCast_mul_self ha₁, one_mul]

/-- **Reflection of the denominator of the Jacobi symbol.** If `b` is odd and `4 |a|`
divides `b + b'`, so that `b' ≡ -b (mod 4 |a|)`, then `J(a | b') = sign a * J(a | b)`. Together
with `jacobiSym.mod_right`, this says that `J(a | ·)` is an odd or even function on the odd
residues modulo `4 |a|` according to the sign of `a`. -/
theorem jacobiSym_eq_sign_mul_of_dvd_add (a : ℤ) {b b' : ℕ} (hb : Odd b)
    (h : 4 * a.natAbs ∣ b + b') : jacobiSym a b' = a.sign * jacobiSym a b := by
  have h4 : 4 ∣ b + b' := (dvd_mul_right 4 _).trans h
  have hb' : Odd b' := Nat.odd_iff.2 (by have := Nat.odd_iff.1 hb; omega)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = -n := ⟨a.natAbs, by omega⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast] at h
    rw [jacobiSym.neg _ hb, jacobiSym.neg _ hb', jacobiSym_natCast_eq_of_dvd_add n hb h,
      χ₄_natCast_eq_neg_of_dvd_add (dvd_trans (dvd_mul_right 4 _) h),
      Int.sign_eq_neg_one_of_neg ha]
    ring
  · rw [Int.natAbs_zero, mul_zero, zero_dvd_iff] at h
    exact absurd (Nat.eq_zero_of_add_eq_zero_right h) hb.pos.ne'
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.natAbs, by omega⟩
    rw [Int.natAbs_natCast] at h
    rw [jacobiSym_natCast_eq_of_dvd_add n hb h, Int.sign_eq_one_of_pos ha, one_mul]

/-- **Quadratic reciprocity for a numerator `a ≡ 1 (mod 4)`**, of either sign: for odd `b`,
`J(a | b) = J(b | |a|)`. For `a > 0` this is `jacobiSym.quadratic_reciprocity_one_mod_four`; for
`a < 0` the supplementary factor `J(-1 | b) = χ₄ b` cancels the sign of reciprocity, since then
`|a| ≡ 3 (mod 4)`. -/
theorem jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one {a : ℤ} (ha : a % 4 = 1) {b : ℕ}
    (hb : Odd b) : jacobiSym a b = jacobiSym b a.natAbs := by
  rcases Int.natAbs_eq a with h | h
  · rw [h, Int.natAbs_natCast]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hb
  · have h3 : a.natAbs % 4 = 3 := by omega
    have hodd : Odd a.natAbs := Nat.odd_iff.mpr (by omega)
    -- The sign of reciprocity is `(-1) ^ (b / 2) = χ₄ b`, as `a.natAbs / 2` is odd.
    rw [h, Int.natAbs_neg, Int.natAbs_natCast, jacobiSym.neg _ hb,
      jacobiSym.quadratic_reciprocity hodd hb, pow_mul,
      Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), χ₄_eq_neg_one_pow (Nat.odd_iff.mp hb)]
    simp [← mul_assoc, ← mul_pow]

/-- For `a ≡ 0 (mod 4)`, the Jacobi symbol `J(a | b)` at odd `b` depends only on `b` modulo `|a|`,
not merely modulo `4 |a|` as in `jacobiSym.mod_right`: the factor `J(4 | b) = 1` may be dropped. -/
theorem jacobiSym_mod_natAbs_of_emod_four_eq_zero {a : ℤ} (ha : a % 4 = 0) {b : ℕ}
    (hb : Odd b) : jacobiSym a b = jacobiSym a (b % a.natAbs) := by
  obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  have hb' : Odd (b % (4 * c).natAbs) :=
    hb.mod_even (by rw [Int.natAbs_mul]; exact (even_two_mul 2).mul_right _)
  rw [← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb),
    ← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb'), Int.mul_ediv_cancel_left _ four_ne_zero,
    jacobiSym.mod_right c hb, Int.natAbs_mul]
  simp only [Int.reduceAbs]

/-- The reflection law `jacobiSym_eq_sign_mul_of_dvd_add` for `a ≡ 0 (mod 4)`, where it needs only
`|a| ∣ b + b'`. -/
theorem jacobiSym_eq_sign_mul_of_emod_four_eq_zero {a : ℤ} (ha : a % 4 = 0) {b b' : ℕ}
    (hb : Odd b) (h : a.natAbs ∣ b + b') :
    jacobiSym a b' = a.sign * jacobiSym a b := by
  obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  have h4 : 4 ∣ b + b' := by
    refine dvd_trans ?_ h
    rw [Int.natAbs_mul]
    exact dvd_mul_right 4 _
  have hb' : Odd b' := Nat.odd_iff.2 (by have := Nat.odd_iff.1 hb; omega)
  rw [← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb),
    ← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb'), Int.mul_ediv_cancel_left _ four_ne_zero,
    Int.sign_mul, Int.sign_eq_one_of_pos four_pos, one_mul]
  exact jacobiSym_eq_sign_mul_of_dvd_add c hb (by rwa [Int.natAbs_mul] at h)

/-- A square factor prime to the denominator does not change the Jacobi symbol:
`J(x² y | b) = J(y | b)` when `x` is prime to `b`. -/
theorem jacobiSym_sq_mul_of_isCoprime {x : ℤ} {b : ℕ} (hx : IsCoprime x b) (y : ℤ) :
    jacobiSym (x ^ 2 * y) b = jacobiSym y b := by
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hx), one_mul]

/-- An even power of a factor prime to the denominator does not change the Jacobi symbol:
`J(s x^(2k) y | b) = J(s y | b)` when `x` is prime to `b`. -/
theorem jacobiSym_mul_pow_two_mul_mul_of_isCoprime {x : ℤ} {b : ℕ} (hx : IsCoprime x b)
    (s y : ℤ) (k : ℕ) : jacobiSym (s * (x ^ (2 * k) * y)) b = jacobiSym (s * y) b := by
  rw [show s * (x ^ (2 * k) * y) = (x ^ k) ^ 2 * (s * y) by ring,
    jacobiSym_sq_mul_of_isCoprime hx.pow_left]

/-- The Jacobi symbol `(∏ i ∈ S, d i / n)` is the product of the symbols `(d i / n)`: the `Finset`
form of Mathlib's `jacobiSym.list_prod_left`. -/
theorem jacobiSym_prod_left {ι : Type*} (S : Finset ι) (d : ι → ℤ) (n : ℕ) :
    jacobiSym (∏ i ∈ S, d i) n = ∏ i ∈ S, jacobiSym (d i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, jacobiSym.mul_left, ih]

/-- A nonzero Jacobi symbol `J(a | b)` of a square numerator `a` is `1`. -/
theorem jacobiSym_eq_one_of_isSquare {a : ℤ} {b : ℕ} (ha : IsSquare a) (h : jacobiSym a b ≠ 0) :
    jacobiSym a b = 1 := by
  obtain ⟨x, rfl⟩ := ha
  rw [jacobiSym.mul_left] at h ⊢
  rcases jacobiSym.trichotomy x b with hx | hx | hx <;> simp_all

/-- For `x : ZMod b` and any integer `a` with `(a : ZMod b) = x`, `J(x.val | b) = J(a | b)`. For
`b ≠ 0`, `x.val` is the canonical representative of `x` in `[0, b)`; for `b = 0` the equality
holds because both symbols are `J(· | 0) = 1`. -/
theorem jacobiSym_val_eq_of_intCast_eq {b : ℕ} {x : ZMod b} {a : ℤ} (hx : (a : ZMod b) = x) :
    jacobiSym x.val b = jacobiSym a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [jacobiSym.zero_right, jacobiSym.zero_right]
  have : NeZero b := ⟨hb⟩
  exact jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).1
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, hx]))

/-- For an odd prime `p` coprime to `n`, some natural number `u ≡ 1 (mod n)` is a quadratic
nonresidue modulo `p`, that is `J(u | p) = -1`. -/
theorem exists_modEq_one_jacobiSym_eq_neg_one_of_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p.Coprime n) : ∃ u : ℕ, u ≡ 1 [MOD n] ∧ jacobiSym u p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨u, hu1, hua⟩ := Nat.chineseRemainder hpn.symm 1 a.val
  refine ⟨u, hu1, ?_⟩
  -- `(u : ZMod p) = a`, since `u ≡ a.val (mod p)`
  have hu : ((u : ℤ) : ZMod p) = a := by
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 hua, ZMod.natCast_zmod_val]
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, hu, ha]

/-- For a nonsquare integer `a` some odd natural number `n` has `J(a | n) = -1`. -/
private theorem exists_odd_jacobiSym_eq_neg_one {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ n : ℕ, Odd n ∧ jacobiSym a n = -1 := by
  rw [Int.isSquare_iff_nonneg_even_factorization] at ha
  push Not at ha
  by_cases hneg : a < 0
  · -- reflecting `1` to `4 |a| - 1` multiplies the symbol by `sign a = -1`
    have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr hneg.ne
    refine ⟨4 * a.natAbs - 1, Nat.odd_iff.mpr (by omega), ?_⟩
    rw [jacobiSym_eq_sign_mul_of_dvd_add a odd_one (by rw [Nat.add_sub_cancel' (by omega)]),
      jacobiSym.one_right, mul_one, Int.sign_eq_neg_one_of_neg hneg]
  obtain ⟨q, hq, hv⟩ := ha (not_lt.mp hneg)
  have ha₀ : a ≠ 0 := by rintro rfl; simp at hv
  -- write `a = q ^ v * b` with `v` odd and `q ∤ b`
  set v := a.natAbs.factorization q
  set b := ordCompl[q] a.natAbs
  have hb : ¬ q ∣ b := Nat.not_dvd_ordCompl hq (Int.natAbs_ne_zero.mpr ha₀)
  have hab : a = (q : ℤ) ^ v * b := by
    rw [← Int.natAbs_of_nonneg (not_lt.mp hneg)]
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self a.natAbs q).symm
  clear_value v b
  have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h ↦ hb (h ▸ dvd_zero q)
  -- for `n ≡ 1 (mod 4 b)` the factor `b` contributes `J(b | n) = J(b | 1) = 1`
  have hbn {n : ℕ} (hn : n % (4 * b) = 1) : Odd n ∧ jacobiSym b n = 1 := by
    have hodd : Odd n := Nat.odd_iff.mpr (by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) b), hn])
    exact ⟨hodd, by rw [jacobiSym.mod_right _ hodd, Int.natAbs_natCast, hn, jacobiSym.one_right]⟩
  rcases hq.eq_two_or_odd' with rfl | hq₂
  · -- `q = 2`: then `b` is odd, and `n = 4 b + 1 ≡ 5 (mod 8)` has `J(2 | n) = χ₈ n = -1`
    have hn : (4 * b + 1) % (4 * b) = 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨4 * b + 1, (hbn hn).1, ?_⟩
    rw [hab, jacobiSym.mul_left, jacobiSym.pow_left, Nat.cast_ofNat, jacobiSym.at_two (hbn hn).1,
      χ₈_nat_mod_eight, show (4 * b + 1) % 8 = 5 by grind, (hbn hn).2]
    simp [hv.neg_one_pow]
  · -- `q` odd: choose `n ≡ 1 (mod 4 b)` that is a nonresidue modulo `q`
    have hq2 : q ≠ 2 := by rintro rfl; exact absurd hq₂ (by decide)
    have hcop : q.Coprime (4 * b) := (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h ↦ by
      rcases (Nat.Prime.dvd_mul hq).mp h with h4 | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow (n := 2) h4))
      · exact hb h
    obtain ⟨n, hnb, hnq⟩ := exists_modEq_one_jacobiSym_eq_neg_one_of_prime hq hq2 hcop
    have hn : n % (4 * b) = 1 := by rw [hnb, Nat.mod_eq_of_lt (by omega)]
    refine ⟨n, (hbn hn).1, ?_⟩
    have hn4 : n % 4 = 1 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_right 4 b), hn]
    rw [hab, jacobiSym.mul_left, jacobiSym.pow_left, (hbn hn).2, mul_one,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hn4 hq₂, hnq, hv.neg_one_pow]

/-- **A nonsquare integer is a quadratic nonresidue modulo some odd prime**: if `a` is not a
square, there is an odd prime `p` with `J(a | p) = -1`. In particular `p ∤ a`. -/
theorem exists_prime_jacobiSym_eq_neg_one {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ jacobiSym a p = -1 := by
  obtain ⟨n, hn, h⟩ := exists_odd_jacobiSym_eq_neg_one ha
  obtain ⟨p, hp, hpn, hp'⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
  exact ⟨p, hp, fun h2 ↦ (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (h2 ▸ hpn)), hp'⟩

/-- **The Jacobi symbol at the denominator `2`** is `0` for even numerators and `1` for odd ones:
it is the Legendre symbol modulo `2`, and every nonzero class modulo `2` is a square. This is the
convention of Skorobogatov and Sofos, *Schinzel Hypothesis on average and rational points*, §6.1,
and not the Kronecker symbol at `2`, which is `χ₈`. -/
@[simp]
theorem jacobiSym_two_right (a : ℤ) : jacobiSym a 2 = if Even a then 0 else 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  split_ifs with h
  · rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast even_iff_two_dvd.1 h
  · rw [legendreSym, quadraticChar_eq_one_of_char_two (ZMod.ringChar_zmod_n 2)]
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdvd ↦ h (even_iff_two_dvd.2 (by exact_mod_cast hdvd))

/-- `3` is odd, so `J(3 | 2) = 1`; the Kronecker symbol of `3` at `2` is `-1`. -/
example : jacobiSym 3 2 = 1 := by
  rw [jacobiSym_two_right, ite_eq_right (by decide)]

/-- `6` is even, so `J(6 | 2) = 0`. -/
example : jacobiSym 6 2 = 0 := by
  rw [jacobiSym_two_right, ite_eq_left (by decide)]

end TauCeti
