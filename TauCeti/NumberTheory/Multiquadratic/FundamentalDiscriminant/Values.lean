/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.LegendreSymbol.DiscriminantValue
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.Algebra.Group.Even
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Values of fundamental-discriminant characters

The primitive character `fundamentalDiscriminantChar D hD` is the Kronecker character
`TauCeti.kroneckerChar` of `D`. At an odd natural number `n` its value is `jacobiSym D n`, including
zero when `n` is not coprime to `D`. At even arguments the Jacobi symbol need not agree with the
character. Since `fundamentalDiscriminant d` differs from `d` by `1` or `4`, its Kronecker and
Jacobi symbols and quadratic-residue status modulo odd arguments, as well as its Legendre symbol at
odd primes, coincide with those of `d`; so for squarefree `d` the character of
`fundamentalDiscriminant d` takes the value `legendreSym p d` at every odd prime `p`.
At odd arguments `D` may likewise be replaced by its squarefree part `d`, since `D` is `d` or
`4 * d`; so the character is the Jacobi symbol `(d / n)` of the radicand of its quadratic field.

This file also identifies the characters of prime discriminants, including `-4`, `-3`, `8`,
and `-8`, and proves multiplicativity in coprime fundamental discriminants.

For the classical Kronecker convention, see K. Ireland and M. Rosen, *A Classical Introduction
to Modern Number Theory*, Chapter 6, and J. Voight, *Quaternion Algebras*, §24.3.3.
-/

public section

namespace TauCeti.Multiquadratic

/-- At an odd natural number, the fundamental-discriminant character is the Jacobi symbol.
No coprimality is required, so the formula includes vanishing at ramified primes. -/
theorem fundamentalDiscriminantChar_natCast_eq_jacobiSym {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) {n : ℕ} (hn : Odd n) :
    fundamentalDiscriminantChar D hD (n : ℤ) = jacobiSym D n := by
  rw [fundamentalDiscriminantChar_intCast, kroneckerSym_eq_jacobiSym D hn]

/-- At an odd natural number `n`, `fundamentalDiscriminant d` has the same Jacobi symbol as `d`,
since the two differ by `1` or `4`, both squares prime to `n`. -/
theorem jacobiSym_fundamentalDiscriminant (d : ℤ) {n : ℕ} (hn : Odd n) :
    jacobiSym (fundamentalDiscriminant d) n = jacobiSym d n := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hcop : IsCoprime c n := by
    rcases hc with rfl | rfl
    · exact isCoprime_one_left
    · exact Nat.isCoprime_iff_coprime.mpr hn.coprime_two_left
  rw [← hcd, jacobiSym_sq_mul_of_isCoprime hcop]

/-- At an odd integer `n`, `fundamentalDiscriminant d` has the same Kronecker symbol as `d`,
since the two differ by the square `1` or `4` of an integer prime to `n`. -/
theorem kroneckerSym_fundamentalDiscriminant (d : ℤ) {n : ℤ} (hn : Odd n) :
    kroneckerSym (fundamentalDiscriminant d) n = kroneckerSym d n := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hcn : c.gcd n = 1 := by
    rcases hc with rfl | rfl
    · exact Int.gcd_one_left n
    · obtain ⟨k, rfl⟩ := hn
      exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-k, 1, by ring⟩
  rw [← hcd, mul_comm, kroneckerSym_mul_sq hc0 hcn]

/-- At an odd prime `p`, `fundamentalDiscriminant d` has the same Legendre symbol as `d`,
including `0` at primes dividing `d`. -/
theorem legendreSym_fundamentalDiscriminant (d : ℤ) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (fundamentalDiscriminant d) = legendreSym p d := by
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym_fundamentalDiscriminant d ((Fact.out : p.Prime).odd_of_ne_two hp)]

/-- If the Kronecker symbol `(fundamentalDiscriminant d / 2)` is `1`, then `d ≡ 1 mod 8`. For
squarefree `d` the hypothesis says that `2` splits in `ℚ(√d)`. -/
theorem emod_eight_eq_one_of_kroneckerSym_fundamentalDiscriminant_two_eq_one {d : ℤ}
    (h : kroneckerSym (fundamentalDiscriminant d) 2 = 1) : d % 8 = 1 := by
  rw [kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight, fundamentalDiscriminant_def] at h
  split_ifs at h <;> omega

/-- If the Kronecker symbol `(fundamentalDiscriminant d / n)` is not zero at some `n ≠ 1`, then `n`
does not divide `d`. In particular `d` is not zero. -/
theorem not_dvd_of_kroneckerSym_fundamentalDiscriminant_ne_zero {d : ℤ} {n : ℕ} (hn : n ≠ 1)
    (h : kroneckerSym (fundamentalDiscriminant d) n ≠ 0) : ¬(n : ℤ) ∣ d := fun hd ↦
  h <| kroneckerSym_eq_zero_iff.mpr fun h1 ↦ hn <| Nat.dvd_one.mp <| h1 ▸
    Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (hd.trans (dvd_fundamentalDiscriminant d)) dvd_rfl)

/-- Modulo an odd natural number `n`, `fundamentalDiscriminant d` is a square if and only if `d`
is a square. -/
theorem isSquare_fundamentalDiscriminant_zmod_iff (d : ℤ) {n : ℕ} (hn : Odd n) :
    IsSquare ((fundamentalDiscriminant d : ℤ) : ZMod n) ↔ IsSquare (d : ZMod n) := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hu : IsUnit (c : ZMod n) := by
    rcases hc with rfl | rfl
    · rw [Int.cast_one]
      exact isUnit_one
    · rw [← Nat.cast_two, Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left
  rw [← hcd, Int.cast_mul, Int.cast_pow]
  exact hu.isSquare_sq_mul_iff

/-- At an odd prime `p`, the character of `fundamentalDiscriminant d` (for squarefree `d`) takes
the value `legendreSym p d`, including `0` when `p ∣ d`. -/
theorem fundamentalDiscriminantChar_fundamentalDiscriminant_natCast {d : ℤ} (hd : Squarefree d)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    fundamentalDiscriminantChar (fundamentalDiscriminant d)
      (isFundamentalDiscr_fundamentalDiscriminant hd) p = legendreSym p d := by
  simpa [legendreSym_fundamentalDiscriminant d hp] using
    fundamentalDiscriminantChar_natCast_eq_legendreSym
      (isFundamentalDiscr_fundamentalDiscriminant hd) hp

/-- At an odd natural number, the Jacobi symbol of a fundamental discriminant is that of its
squarefree part, the two differing by the square `1` or `4` of an integer prime to `n`. -/
theorem _root_.Int.IsFundamentalDiscr.jacobiSym_squarefreePart {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) {n : ℕ} (hn : Odd n) :
    jacobiSym (D : ℚ).squarefreePart n = jacobiSym D n := by
  rw [← jacobiSym_fundamentalDiscriminant _ hn, hD.fundamentalDiscriminant_squarefreePart]

-- Simplify these integer evaluations before reducing their casts.
/-- A prime discriminant gives its previously defined prime-discriminant character. -/
@[simp↓]
theorem fundamentalDiscriminantChar_apply_primeDiscriminant {P : ℤ}
    (hP : IsPrimeDiscriminant P) (n : ℤ) :
    fundamentalDiscriminantChar P hP.isFundamentalDiscr n = primeDiscriminantCharFun P n := by
  rw [fundamentalDiscriminantChar_apply_int hP.isFundamentalDiscr
    (s := {P}) (by simpa using hP) (by simp), genusCharFun_singleton]

/-- At an odd prime discriminant `p*`, the character is the Legendre symbol modulo `p`. -/
theorem fundamentalDiscriminantChar_oddPrimeDiscriminant {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (n : ℤ) :
    fundamentalDiscriminantChar (oddPrimeDiscriminant p)
      (isPrimeDiscriminant_oddPrimeDiscriminant Fact.out hp).isFundamentalDiscr n =
      legendreSym p n := by
  rw [fundamentalDiscriminantChar_apply_primeDiscriminant
    (isPrimeDiscriminant_oddPrimeDiscriminant Fact.out hp),
    primeDiscriminantCharFun_oddPrimeDiscriminant hp, jacobiSym.legendreSym.to_jacobiSym]

/-- Characters multiply with coprime fundamental discriminants, at every integer, including
arguments at which one of the characters vanishes. -/
theorem fundamentalDiscriminantChar_mul {D E : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hE : Int.IsFundamentalDiscr E) (hcop : IsCoprime D E) (n : ℤ) :
    fundamentalDiscriminantChar (D * E) (hD.mul hE hcop) n =
      fundamentalDiscriminantChar D hD n * fundamentalDiscriminantChar E hE n := by
  classical
  obtain ⟨s, hs, _, hsprod⟩ := hD.exists_finset_primeDiscriminant
  obtain ⟨t, ht, _, htprod⟩ := hE.exists_finset_primeDiscriminant
  have hdisj : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro P hPs hPt
    have hPD : P ∣ D := hsprod ▸ Finset.dvd_prod_of_mem id hPs
    have hPE : P ∣ E := htprod ▸ Finset.dvd_prod_of_mem id hPt
    have hu := Int.isUnit_iff_natAbs_eq.mp (hcop.isUnit_of_dvd' hPD hPE)
    exact (hs P hPs).one_lt_natAbs.ne' hu
  have hst : ∀ P ∈ s ∪ t, IsPrimeDiscriminant P := by
    simpa only [Finset.mem_union, or_imp, forall_and] using And.intro hs ht
  have hprod : ∏ P ∈ s ∪ t, P = D * E := by
    rw [Finset.prod_union hdisj, hsprod, htprod]
  rw [fundamentalDiscriminantChar_apply_int (hD.mul hE hcop) hst hprod,
    fundamentalDiscriminantChar_apply_int hD hs hsprod,
    fundamentalDiscriminantChar_apply_int hE ht htprod]
  simp only [genusCharFun_def, Finset.prod_union hdisj]

-- Prefer these explicit evaluations to the generic prime-discriminant rule.
/-- The character of `-4` is `χ₄` at every integer. -/
@[simp↓ high]
theorem fundamentalDiscriminantChar_neg_four (n : ℤ) :
    fundamentalDiscriminantChar (-4) isPrimeDiscriminant_neg_four.isFundamentalDiscr n =
      ZMod.χ₄ (n : ZMod 4) := by
  rw [fundamentalDiscriminantChar_apply_primeDiscriminant isPrimeDiscriminant_neg_four,
    primeDiscriminantCharFun_neg_four]

/-- The character of `-3` is the Legendre symbol modulo `3` at every integer. -/
@[simp↓ high]
theorem fundamentalDiscriminantChar_neg_three (hD : Int.IsFundamentalDiscr (-3)) (n : ℤ) :
    fundamentalDiscriminantChar (-3) hD n = legendreSym 3 n :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  fundamentalDiscriminantChar_oddPrimeDiscriminant (p := 3) (by decide) n

/-- The character of `-4` vanishes at `2`. -/
theorem fundamentalDiscriminantChar_neg_four_two (hD : Int.IsFundamentalDiscr (-4)) :
    fundamentalDiscriminantChar (-4) hD 2 = 0 := by
  rw [fundamentalDiscriminantChar_two]
  decide

/-- The character of `-4` takes the value `-1` at `3`. -/
theorem fundamentalDiscriminantChar_neg_four_three (hD : Int.IsFundamentalDiscr (-4)) :
    fundamentalDiscriminantChar (-4) hD 3 = -1 := by
  have h := fundamentalDiscriminantChar_neg_four 3
  rw [Int.cast_ofNat] at h
  exact h.trans (by decide)

/-- The character of `-3` takes the value `-1` at `2`. -/
theorem fundamentalDiscriminantChar_neg_three_two (hD : Int.IsFundamentalDiscr (-3)) :
    fundamentalDiscriminantChar (-3) hD 2 = -1 := by
  rw [fundamentalDiscriminantChar_two]
  decide

/-- The character of `-3` vanishes at `3`. -/
theorem fundamentalDiscriminantChar_neg_three_three (hD : Int.IsFundamentalDiscr (-3)) :
    fundamentalDiscriminantChar (-3) hD 3 = 0 := by
  have h := fundamentalDiscriminantChar_neg_three hD 3
  rw [Int.cast_ofNat] at h
  rw [h]
  norm_num

/-- The character of `8` is `χ₈` at every integer. -/
@[simp↓ high]
theorem fundamentalDiscriminantChar_eight (n : ℤ) :
    fundamentalDiscriminantChar 8 isPrimeDiscriminant_eight.isFundamentalDiscr n =
      ZMod.χ₈ (n : ZMod 8) := by
  rw [fundamentalDiscriminantChar_apply_primeDiscriminant isPrimeDiscriminant_eight,
    primeDiscriminantCharFun_eight]

/-- The character of `-8` is `χ₈'` at every integer. -/
@[simp↓ high]
theorem fundamentalDiscriminantChar_neg_eight (n : ℤ) :
    fundamentalDiscriminantChar (-8) isPrimeDiscriminant_neg_eight.isFundamentalDiscr n =
      ZMod.χ₈' (n : ZMod 8) := by
  rw [fundamentalDiscriminantChar_apply_primeDiscriminant isPrimeDiscriminant_neg_eight,
    primeDiscriminantCharFun_neg_eight]

/-! The Jacobi comparison includes ramified primes and odd composite arguments. -/

example (h12 : Int.IsFundamentalDiscr 12) :
    fundamentalDiscriminantChar 12 h12 (5 : ℤ) = -1 ∧
      fundamentalDiscriminantChar 12 h12 (7 : ℤ) = -1 ∧
      fundamentalDiscriminantChar 12 h12 (11 : ℤ) = 1 := by
  have h5 := fundamentalDiscriminantChar_natCast_eq_jacobiSym h12 (by decide : Odd 5)
  have h7 := fundamentalDiscriminantChar_natCast_eq_jacobiSym h12 (by decide : Odd 7)
  have h11 := fundamentalDiscriminantChar_natCast_eq_jacobiSym h12 (by decide : Odd 11)
  norm_num at h5 h7 h11
  exact ⟨h5, h7, h11⟩

example (h12 : Int.IsFundamentalDiscr 12) :
    fundamentalDiscriminantChar 12 h12 (9 : ℤ) = 0 := by
  have h := fundamentalDiscriminantChar_natCast_eq_jacobiSym h12 (by decide : Odd 9)
  norm_num at h ⊢
  exact h

/-- **The real discriminant character and the discriminant Dirichlet character.** For a
fundamental discriminant `D ≠ 1`, the zero-extended real character `discriminantValue D` on the
natural numbers is the discriminant character of modulus `|D|` at the class of `n`. For `D = 1`
the two differ at `n = 0`. -/
theorem discriminantValue_eq_fundamentalDiscriminantChar {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (h1 : D ≠ 1) (n : ℕ) :
    discriminantValue D n = (fundamentalDiscriminantChar D hD (n : ZMod D.natAbs) : ℤ) := by
  have habs : D.natAbs ≠ 1 := mt hD.natAbs_eq_one_iff.1 h1
  rw [discriminantValue_eq_kroneckerSym habs, ← fundamentalDiscriminantChar_intCast hD n,
    Int.cast_natCast]

/-- `χ_1(0) = 0`, whereas the character of modulus one is `1` at the class of `0`: fundamentality
alone does not give the comparison. -/
example : discriminantValue 1 0 = 0 ∧ (1 : DirichletCharacter ℤ 1) ((0 : ℕ) : ZMod 1) = 1 :=
  ⟨discriminantValue_zero 1, MulChar.one_apply (isUnit_of_subsingleton _)⟩

end TauCeti.Multiquadratic
