/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
public import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Even
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# The character attached to a prime discriminant

Genus theory attaches to a prime discriminant `P` the primitive real character modulo `|P|`
cutting out the quadratic field `ℚ(√P)`. This file writes that character out case by case: it is
`ZMod.χ₄`, `ZMod.χ₈` and `ZMod.χ₈'` at the three even prime discriminants `-4`, `8` and `-8`, and
the Legendre symbol `(· / p)`, written as a Jacobi symbol, at an odd prime discriminant `p* = ±p`.
At a prime discriminant it is the Kronecker symbol `TauCeti.kroneckerSym P`
(`primeDiscriminantCharFun_eq_kroneckerSym`), and the bundled Dirichlet character is the Kronecker
character `TauCeti.kroneckerChar`; the function here is total, and differs from the Kronecker
symbol away from the prime discriminants.

`primeDiscriminantCharFun_mul_right` and `primeDiscriminantCharFun_eq_one_or_eq_neg_one` record
that it is a `±1`-valued completely multiplicative function on the integers coprime to `P`, and
`primeDiscriminantCharFun_mod_right'` that its value depends only on the residue class modulo
`|P|`. The rest of this directory studies the Legendre symbols `legendreSym q P` of prime
discriminants at an odd prime `q`; `primeDiscriminantCharFun_eq_legendreSym` identifies the
character with them, so the splitting laws proved there are statements about the character.

The genus characters of a fundamental discriminant — the products of these characters over the
prime discriminants of a factorization `D = P₁ ⋯ P_t` — are built on this in
`TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.Basic`. The material is classical;
see
D. A. Cox, *Primes of the Form x² + ny²*, §3.B, and F. Lemmermeyer, *Reciprocity Laws: From Euler
to Eisenstein*, §2.2.

## Main definitions

* `TauCeti.Multiquadratic.primeDiscriminantCharFun`: the real quadratic character modulo `|P|`
  attached to a prime discriminant `P`, as an unbundled function `ℤ → ℤ`.

## Main results

* `TauCeti.Multiquadratic.primeDiscriminantCharFun_mul_right` and
  `TauCeti.Multiquadratic.primeDiscriminantCharFun_eq_one_or_eq_neg_one`: the character is
  completely multiplicative, and takes the values `±1` on the integers coprime to `P`.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_eq_zero_iff`: it vanishes exactly off those
  integers.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_mod_right'`: it is a character modulo `|P|`.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_eq_legendreSym`: at an odd prime `q` its value
  is the Legendre symbol `legendreSym q P`.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_two`: its value at `2` is `χ₈ P`.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_eq_one_of_four_mul_eq_sq_sub_mul_sq`:
  the character is trivial on coprime integers satisfying the principal-form norm equation, with
  a separate specialization for even prime discriminants.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_neg_one`: its value at `-1` is the sign of `P`.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_eq_kroneckerSym`: at a prime discriminant it is
  the Kronecker symbol `(P / ·)`.
* `TauCeti.Multiquadratic.exists_primeDiscriminantCharFun_eq_neg_one` and
  `TauCeti.Multiquadratic.exists_primeDiscriminantCharFun_eq`: the character is nontrivial, so it
  takes each of the values `±1` at some natural number.
-/

public section

namespace TauCeti.Multiquadratic

/-! ### The character attached to a prime discriminant -/

/-- The real quadratic character attached to a prime discriminant `P`: the primitive character
modulo `|P|` cutting out the quadratic field `ℚ(√P)`. At the even prime discriminants `-4`, `8`
and `-8` it is `ZMod.χ₄`, `ZMod.χ₈` and `ZMod.χ₈'`; at an odd prime discriminant `p*` it is the
Legendre symbol `(· / p)`, written as a Jacobi symbol. The value at an integer sharing a factor
with `P` is `0`.

The function is total: the prime-discriminant hypothesis is not bundled into it, but is carried by
the API below, which supplies the facts specific to prime discriminants. -/
def primeDiscriminantCharFun (P n : ℤ) : ℤ :=
  if P = -4 then ZMod.χ₄ (n : ZMod 4)
  else if P = 8 then ZMod.χ₈ (n : ZMod 8)
  else if P = -8 then ZMod.χ₈' (n : ZMod 8)
  else jacobiSym n P.natAbs

/-- The defining four-case description of the character attached to a prime discriminant. -/
theorem primeDiscriminantCharFun_def (P n : ℤ) :
    primeDiscriminantCharFun P n =
      if P = -4 then ZMod.χ₄ (n : ZMod 4)
      else if P = 8 then ZMod.χ₈ (n : ZMod 8)
      else if P = -8 then ZMod.χ₈' (n : ZMod 8)
      else jacobiSym n P.natAbs := by
  rw [primeDiscriminantCharFun]

/-- The character of the prime discriminant `-4` is `ZMod.χ₄`. -/
@[simp] theorem primeDiscriminantCharFun_neg_four (n : ℤ) :
    primeDiscriminantCharFun (-4) n = ZMod.χ₄ (n : ZMod 4) := by
  simp [primeDiscriminantCharFun_def]

/-- The character of the prime discriminant `8` is `ZMod.χ₈`. -/
@[simp] theorem primeDiscriminantCharFun_eight (n : ℤ) :
    primeDiscriminantCharFun 8 n = ZMod.χ₈ (n : ZMod 8) := by
  norm_num [primeDiscriminantCharFun_def]

/-- The character of the prime discriminant `-8` is `ZMod.χ₈'`. -/
@[simp] theorem primeDiscriminantCharFun_neg_eight (n : ℤ) :
    primeDiscriminantCharFun (-8) n = ZMod.χ₈' (n : ZMod 8) := by
  norm_num [primeDiscriminantCharFun_def]

/-- Away from the three even prime discriminants the character is a Jacobi symbol. -/
theorem primeDiscriminantCharFun_eq_jacobiSym_of_not_isEvenPrimeDiscriminant {P : ℤ}
    (hP : ¬ IsEvenPrimeDiscriminant P) (n : ℤ) :
    primeDiscriminantCharFun P n = jacobiSym n P.natAbs := by
  simp only [IsEvenPrimeDiscriminant, not_or] at hP
  simp [primeDiscriminantCharFun_def, hP.1, hP.2.1, hP.2.2]

/-- The character of the odd prime discriminant `p*` is the Legendre symbol `(· / p)`. In
particular it depends only on `p`, not on the sign normalization `p* = (-1) ^ ((p - 1) / 2) * p`. -/
@[simp] theorem primeDiscriminantCharFun_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) (n : ℤ) :
    primeDiscriminantCharFun (oddPrimeDiscriminant p) n = jacobiSym n p := by
  rw [primeDiscriminantCharFun_eq_jacobiSym_of_not_isEvenPrimeDiscriminant
    (not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd), oddPrimeDiscriminant_natAbs]

/-- The character attached to a prime discriminant is completely multiplicative. -/
@[simp] theorem primeDiscriminantCharFun_mul_right (P m n : ℤ) :
    primeDiscriminantCharFun P (m * n) =
      primeDiscriminantCharFun P m * primeDiscriminantCharFun P n := by
  unfold primeDiscriminantCharFun
  split_ifs <;> push_cast <;> simp [map_mul, jacobiSym.mul_left]

/-- The character attached to a prime discriminant takes the value `1` at `1`. -/
@[simp] theorem primeDiscriminantCharFun_one (P : ℤ) : primeDiscriminantCharFun P 1 = 1 := by
  unfold primeDiscriminantCharFun
  split_ifs <;> simp

/-- The character attached to `P` depends only on the residue class modulo `|P|`. -/
theorem primeDiscriminantCharFun_mod_right' {P m n : ℤ}
    (h : m % P.natAbs = n % P.natAbs) :
    primeDiscriminantCharFun P m = primeDiscriminantCharFun P n := by
  unfold primeDiscriminantCharFun
  split_ifs with hP4 hP8 hPneg8
  · subst P
    norm_num at h
    rw [ZMod.χ₄_int_mod_four m, ZMod.χ₄_int_mod_four n, h]
  · subst P
    norm_num at h
    rw [ZMod.χ₈_int_mod_eight m, ZMod.χ₈_int_mod_eight n, h]
  · subst P
    norm_num at h
    have h4 : m % 4 = n % 4 := by omega
    rw [ZMod.χ₈'_int_eq_χ₄_mul_χ₈, ZMod.χ₈'_int_eq_χ₄_mul_χ₈, ZMod.χ₄_int_mod_four m,
      ZMod.χ₄_int_mod_four n, ZMod.χ₈_int_mod_eight m, ZMod.χ₈_int_mod_eight n, h, h4]
  · exact jacobiSym.mod_left' h

/-- An integer is coprime to an even prime discriminant exactly when it is odd: the only prime
dividing `-4`, `8` or `-8` is `2`. -/
theorem isCoprime_evenPrimeDiscriminant_iff_not_two_dvd {P n : ℤ}
    (hP : IsEvenPrimeDiscriminant P) : IsCoprime n P ↔ ¬ (2 ∣ n) := by
  constructor
  · intro hcop hdvd
    have h2 : (2 : ℤ) ∣ P := by rcases hP with rfl | rfl | rfl <;> norm_num
    have hu := hcop.isUnit_of_dvd' hdvd h2
    rw [Int.isUnit_iff] at hu
    omega
  · intro hn
    have hcop : IsCoprime n (2 : ℤ) := (Int.prime_two.coprime_iff_not_dvd.mpr hn).symm
    rcases hP with rfl | rfl | rfl
    · simpa using (hcop.pow_right (n := 2)).neg_right
    · simpa using hcop.pow_right (n := 3)
    · simpa using (hcop.pow_right (n := 3)).neg_right

/-- The character attached to a prime discriminant takes the values `±1` on the integers
coprime to it. -/
theorem primeDiscriminantCharFun_eq_one_or_eq_neg_one {P n : ℤ} (hP : IsPrimeDiscriminant P)
    (hcop : IsCoprime n P) :
    primeDiscriminantCharFun P n = 1 ∨ primeDiscriminantCharFun P n = -1 := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · have h2 := (isCoprime_evenPrimeDiscriminant_iff_not_two_dvd hev).mp hcop
    rcases hev with rfl | rfl | rfl
    · rw [primeDiscriminantCharFun_neg_four, ZMod.χ₄_int_eq_if_mod_four, ite_eq_right (by omega)]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [primeDiscriminantCharFun_eight, ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right (by omega)]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [primeDiscriminantCharFun_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight,
        ite_eq_right (by omega)]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  · have : Fact p.Prime := ⟨hp⟩
    rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd, ← jacobiSym.legendreSym.to_jacobiSym]
    refine legendreSym.eq_one_or_neg_one p ?_
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact oddPrimeDiscriminant_dvd_iff.mpr.mt
      ((prime_oddPrimeDiscriminant_iff.mpr hp).coprime_iff_not_dvd.mp hcop.symm)

/-- The character attached to a prime discriminant vanishes exactly on the integers that are not
coprime to it. -/
@[simp] theorem primeDiscriminantCharFun_eq_zero_iff {P n : ℤ} (hP : IsPrimeDiscriminant P) :
    primeDiscriminantCharFun P n = 0 ↔ ¬ IsCoprime n P := by
  constructor
  · intro hz hcop
    rcases primeDiscriminantCharFun_eq_one_or_eq_neg_one hP hcop with h | h <;> omega
  · intro hcop
    rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
    · have hdvd : (2 : ℤ) ∣ n := by
        by_contra hn
        exact hcop ((isCoprime_evenPrimeDiscriminant_iff_not_two_dvd hev).mpr hn)
      rcases hev with rfl | rfl | rfl
      · rw [primeDiscriminantCharFun_neg_four, ZMod.χ₄_int_eq_if_mod_four]
        simp only [Int.dvd_iff_emod_eq_zero.mp hdvd, ↓reduceIte]
      · rw [primeDiscriminantCharFun_eight, ZMod.χ₈_int_eq_if_mod_eight]
        simp only [Int.dvd_iff_emod_eq_zero.mp hdvd, ↓reduceIte]
      · rw [primeDiscriminantCharFun_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight]
        simp only [Int.dvd_iff_emod_eq_zero.mp hdvd, ↓reduceIte]
    · have : Fact p.Prime := ⟨hp⟩
      rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs] at hcop
      rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd,
        jacobiSym.eq_zero_iff_not_coprime]
      simpa [Int.gcd_eq_natAbs, Nat.coprime_iff_gcd_eq_one] using hcop

/-- The character attached to a prime discriminant `P` agrees at an odd prime `q` with the
Legendre symbol `legendreSym q P`, the splitting symbol of `P` at `q` studied in
`TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic` and
`TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Even`. -/
theorem primeDiscriminantCharFun_eq_legendreSym {P : ℤ} (hP : IsPrimeDiscriminant P) {q : ℕ}
    [Fact q.Prime] (hq : q ≠ 2) : primeDiscriminantCharFun P q = legendreSym q P := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · rw [legendreSym_evenPrimeDiscriminant_eq_legendreSym_radicand hev hq,
      legendreSym_evenPrimeDiscriminantRadicand hev hq]
    rcases hev with rfl | rfl | rfl <;> push_cast <;> norm_num
  · have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp hodd; omega
    rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd,
      legendreSym_oddPrimeDiscriminant_eq_legendreSym hp2 hq,
      jacobiSym.legendreSym.to_jacobiSym]

/-- **The character of a prime discriminant at `2` is `χ₈` of the discriminant.** This is the
supplementary law `(2 / p) = χ₈ p` rewritten in terms of `p* = ±p`, using that `χ₈` is even; at
the even prime discriminants both sides vanish. For odd `P`, whose residue modulo `4` is `1`, it
says that the character is `1` at `2` exactly when `P ≡ 1 (mod 8)`. -/
theorem primeDiscriminantCharFun_two {P : ℤ} (hP : IsPrimeDiscriminant P) :
    primeDiscriminantCharFun P 2 = ZMod.χ₈ (P : ZMod 8) := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, _, hodd, rfl⟩
  · rcases hev with rfl | rfl | rfl <;> decide
  · rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd, jacobiSym.at_two hodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_int_eq_if_mod_eight, oddPrimeDiscriminant_def]
    split_ifs <;> omega

/-- **The character of a prime discriminant at `-1` is the sign of the discriminant.** In
particular, the character attached to `P` is odd exactly when `P` is negative. -/
theorem primeDiscriminantCharFun_neg_one {P : ℤ} (hP : IsPrimeDiscriminant P) :
    primeDiscriminantCharFun P (-1) = P.sign := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · rcases hev with rfl | rfl | rfl
    · rw [primeDiscriminantCharFun_neg_four, ZMod.χ₄_int_eq_if_mod_four]
      rfl
    · rw [primeDiscriminantCharFun_eight, ZMod.χ₈_int_eq_if_mod_eight]
      rfl
    · rw [primeDiscriminantCharFun_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight]
      rfl
  · rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd, jacobiSym.at_neg_one hodd,
      ZMod.χ₄_nat_eq_if_mod_four, oddPrimeDiscriminant_def]
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h2 : p % 2 ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
    simp only [h2, ↓reduceIte]
    split_ifs
    · rw [Int.sign_eq_one_of_pos hp0]
    · rw [Int.sign_neg, Int.sign_eq_one_of_pos hp0]

/-! ### The Kronecker symbol -/

/-- **At a prime discriminant `P`, the character is the Kronecker symbol `(P / ·)`.** For an odd
prime discriminant this is `(p* / n) = J(n | p)`, the reciprocity form of the Kronecker symbol of a
discriminant `≡ 1 (mod 4)`; at `-4`, `8` and `-8` both sides are periodic modulo `4` or `8` and
agree on the residues. The hypothesis is needed: `primeDiscriminantCharFun 3 (-1) = J(-1 | 3) = -1`,
but `kroneckerSym 3 (-1) = 1`. -/
theorem primeDiscriminantCharFun_eq_kroneckerSym {P : ℤ} (hP : IsPrimeDiscriminant P) (n : ℤ) :
    primeDiscriminantCharFun P n = kroneckerSym P n := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, -, hodd, rfl⟩
  · have hP₀ : (0 : ℤ) < P.natAbs := by rcases hev with rfl | rfl | rfl <;> decide
    rw [primeDiscriminantCharFun_mod_right' (Int.emod_emod n P.natAbs).symm,
      kroneckerSym_mod_right' (.inl (by rcases hev with rfl | rfl | rfl <;> decide))
        (n := n % P.natAbs) (by rw [Int.emod_emod_of_dvd _ (by simp)])]
    have h0 := Int.emod_nonneg n hP₀.ne'
    have h1 := Int.emod_lt_of_pos n hP₀
    generalize n % P.natAbs = r at h0 h1 ⊢
    rcases hev with rfl | rfl | rfl <;> norm_num at h1 <;> interval_cases r <;>
      first
      | (rw [kroneckerSym_eq_zero_iff.mpr (by decide)]; decide)
      | (rw [kroneckerSym_of_odd _ (by decide)]; norm_num)
  · rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd,
      kroneckerSym_eq_jacobiSym_natAbs (oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd),
      oddPrimeDiscriminant_natAbs]

/-! ### Nontriviality -/

/-- **The character of a prime discriminant is nontrivial.** For every prime discriminant `P`,
some natural number has character `-1` at `P`. -/
theorem exists_primeDiscriminantCharFun_eq_neg_one {P : ℤ} (hP : IsPrimeDiscriminant P) :
    ∃ a : ℕ, primeDiscriminantCharFun P a = -1 := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · rcases hev with rfl | rfl | rfl
    · exact ⟨3, by rw [primeDiscriminantCharFun_neg_four]; exact ZMod.χ₄_int_three_mod_four rfl⟩
    · exact ⟨3, by rw [primeDiscriminantCharFun_eight, ZMod.χ₈_int_eq_if_mod_eight]; norm_num⟩
    · exact ⟨5, by
        rw [primeDiscriminantCharFun_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight]; norm_num⟩
  · have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp hodd; omega
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one hchar
    refine ⟨x.val, ?_⟩
    rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd, ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx

/-- The character attached to a prime discriminant takes each of the values `±1` at some natural
number. -/
theorem exists_primeDiscriminantCharFun_eq {P : ℤ} (hP : IsPrimeDiscriminant P) (ε : ℤˣ) :
    ∃ a : ℕ, primeDiscriminantCharFun P a = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, by simp⟩
  · simpa using exists_primeDiscriminantCharFun_eq_neg_one hP

/-! ### Values of the character on the principal form -/

/-- The base may be reduced modulo `m` before squaring. -/
private theorem sq_emod (a m : ℤ) : a ^ 2 % m = (a % m) ^ 2 % m := by
  rw [pow_two, pow_two, Int.mul_emod]

/-- The squares modulo `8`. -/
private theorem sq_emod_eight (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [sq_emod a 8, h] <;> norm_num

/-- **The even half of the genus-character relation.** Let `P` be an even prime discriminant and
`Q ≡ 1 (mod 4)`. If an odd integer `n` satisfies `4n = x² - P * Q * y²`, then the character of `P`
is trivial at `n`.

Halving `x` — which is even, because `4 ∣ P` — rewrites the hypothesis as
`n = u² - (P / 4) * Q * y²`, and the value of `n` modulo `8` is then forced into the kernel of the
corresponding character. -/
theorem primeDiscriminantCharFun_eq_one_of_isEvenPrimeDiscriminant_of_four_mul_eq_sq_sub_mul_sq
    {P Q n x y : ℤ} (hP : IsEvenPrimeDiscriminant P) (hQ : Q % 4 = 1) (hn : ¬ (2 ∣ n))
    (h : 4 * n = x ^ 2 - P * Q * y ^ 2) : primeDiscriminantCharFun P n = 1 := by
  obtain ⟨R, hR⟩ : (4 : ℤ) ∣ P := by rcases hP with rfl | rfl | rfl <;> norm_num
  rw [hR] at h
  have hx4 : (4 : ℤ) ∣ x ^ 2 := ⟨n + R * (Q * y ^ 2), by linear_combination -h⟩
  have h24 : (2 : ℤ) ∣ 4 := by norm_num
  obtain ⟨u, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (h24.trans hx4)
  have hn' : n = u ^ 2 - R * (Q * y ^ 2) :=
    mul_left_cancel₀ (a := (4 : ℤ)) (by norm_num) (by linear_combination h)
  have hQ8 : Q % 8 = 1 ∨ Q % 8 = 5 := by omega
  have key : n % 8 = (u ^ 2 % 8 - R % 8 * ((Q % 8) * (y ^ 2 % 8) % 8) % 8) % 8 := by
    rw [hn', Int.sub_emod, Int.mul_emod R (Q * y ^ 2) 8, Int.mul_emod Q (y ^ 2) 8]
  rcases hP with rfl | rfl | rfl
  · have hR1 : R = -1 := by omega
    subst hR1
    rw [primeDiscriminantCharFun_neg_four]
    refine ZMod.χ₄_int_one_mod_four ?_
    rcases sq_emod_eight u with hu | hu | hu <;> rcases sq_emod_eight y with hy | hy | hy <;>
      rcases hQ8 with hq | hq <;> rw [hu, hy, hq] at key <;> omega
  · have hR1 : R = 2 := by omega
    subst hR1
    rw [primeDiscriminantCharFun_eight, ZMod.χ₈_int_eq_if_mod_eight]
    have hn8 : n % 8 = 1 ∨ n % 8 = 7 := by
      rcases sq_emod_eight u with hu | hu | hu <;> rcases sq_emod_eight y with hy | hy | hy <;>
        rcases hQ8 with hq | hq <;> rw [hu, hy, hq] at key <;> omega
    rw [ite_eq_right (by omega), ite_eq_left hn8]
  · have hR1 : R = -2 := by omega
    subst hR1
    rw [primeDiscriminantCharFun_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight]
    have hn8 : n % 8 = 1 ∨ n % 8 = 3 := by
      rcases sq_emod_eight u with hu | hu | hu <;> rcases sq_emod_eight y with hy | hy | hy <;>
        rcases hQ8 with hq | hq <;> rw [hu, hy, hq] at key <;> omega
    rw [ite_eq_right (by omega), ite_eq_left hn8]

/-- **The genus-character relation for a single prime discriminant.** Let `P` be a prime
discriminant and `Q` an integer, congruent to `1` modulo `4` when `P` is even. An integer `n`
coprime to `P` and satisfying `4n = x² - P * Q * y²` has trivial character at `P`. When `P * Q`
is supplied as an actual discriminant factorization, this equation says that `n` is represented by
the principal form of discriminant `P * Q`. -/
theorem primeDiscriminantCharFun_eq_one_of_four_mul_eq_sq_sub_mul_sq {P Q n x y : ℤ}
    (hP : IsPrimeDiscriminant P) (hQ : IsEvenPrimeDiscriminant P → Q % 4 = 1)
    (hcop : IsCoprime n P) (h : 4 * n = x ^ 2 - P * Q * y ^ 2) :
    primeDiscriminantCharFun P n = 1 := by
  rcases isPrimeDiscriminant_iff.mp hP with hP | ⟨p, -, hodd, rfl⟩
  · exact primeDiscriminantCharFun_eq_one_of_isEvenPrimeDiscriminant_of_four_mul_eq_sq_sub_mul_sq
      hP (hQ hP) ((isCoprime_evenPrimeDiscriminant_iff_not_two_dvd hP).mp hcop) h
  · have hpP : (p : ℤ) ∣ oddPrimeDiscriminant p := dvd_oddPrimeDiscriminant_iff.mpr dvd_rfl
    rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd]
    exact jacobiSym_eq_one_of_dvd_of_four_mul_eq_sq_sub_mul_sq (hpP.mul_right Q)
      (Int.isCoprime_iff_gcd_eq_one.mp (hcop.of_isCoprime_of_dvd_right hpP)) h

end TauCeti.Multiquadratic
