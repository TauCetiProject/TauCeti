/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.StrongDivisibility
public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.SplittingSymbol
import Mathlib.Data.Nat.Prime.Int
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.IntegralDiscriminant
import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.RepeatedFactor
import TauCeti.Algebra.Polynomial.Cubic.ZMod

/-!
# Strong and weak square divisibility of binary cubic discriminants

For an odd prime `p`, the discriminant is divisible by `p²` throughout a residue class
modulo `p` exactly for the zero class and the classes with a triple projective root.
Weak divisibility occurs precisely for nonmaximal forms with splitting symbol `(1²1)`.
At two every square divisibility is strong.

This separates the part of the cubic discriminant sieve controlled by the geometric
sieve from the part controlled by counting nonmaximal cubic rings. We use the
determinant-twisted action throughout, including at the prime three.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, §3.3, equations (23)–(24).
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and
  second order terms*, §§3 and 8.2.
-/

public section

open MvPolynomial

namespace TauCeti.Cubic

variable {P : Cubic ℤ} {p : ℕ} [Fact p.Prime]

/-- **Strong divisibility for binary cubics.** For an odd prime the strong classes
are the zero class and the forms with a triple projective root. At two every
singular reduction gives strong divisibility. -/
theorem stronglyDvdAt_discrPoly_sq_iff :
    (discrPoly ℤ).StronglyDvdAt p ((p : ℤ) ^ 2) ![P.a, P.b, P.c, P.d] ↔
      P.map (Int.castRingHom (ZMod p)) = 0 ∨ P ∈ splittingSymbolSet p {(1, 3)} ∨
        p = 2 ∧ (p : ℤ) ∣ P.discr := by
  by_cases hd : (p : ℤ) ∣ P.discr
  · obtain ⟨g, ha, hb⟩ := Cubic.dvd_discr_iff_exists_smul.mp hd
    have hmap : (g • P).map (Int.castRingHom (ZMod p)) = 0 ↔
        P.map (Int.castRingHom (ZMod p)) = 0 := by
      rw [← Cubic.smul_map, Cubic.smul_eq_zero_iff]
    have htwo : (p : ℤ) ∣ 2 ↔ p = 2 := by
      exact_mod_cast (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two)
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have hreg := (IsRegular.of_ne_zero hp.ne_zero).left
    rw [← stronglyDvdAt_discrPoly_smul_iff g,
      stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b hp hreg ha hb,
      htwo, ← smul_mem_splittingSymbolSet_iff g, ← hmap, and_iff_left hd]
    generalize g • P = Q at ha hb ⊢
    by_cases hQ : Q.map (Int.castRingHom (ZMod p)) = 0
    · have hc' := ((Cubic.map_intCast_zmod_eq_zero_iff Q p).mp hQ).2.2.1
      simp [hc', hQ]
    have hsym := Cubic.splittingSymbol_eq_one_cube_iff_of_a_eq_zero_of_b_eq_zero hQ
      (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using ha)
      (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hb)
    simp [mem_splittingSymbolSet_iff, hQ, hsym, ZMod.intCast_zmod_eq_zero_iff_dvd, or_comm]
  · have h := mt dvd_discr_iff_map_eq_zero_or_mem_splittingSymbolSet.mpr hd
    refine iff_of_false ?_ (by tauto)
    intro hs
    apply hd
    exact (dvd_pow_self _ two_ne_zero).trans (by simpa using hs.dvd_eval)

/-- A weakly divisible discriminant forces failure of the Davenport–Heilbronn
test. After moving the double zero to infinity, the leading coefficient must
be divisible by the square of the prime. -/
theorem notMem_davenportHeilbronnSet_of_weaklyDvdAt_discrPoly
    (hw : (discrPoly ℤ).WeaklyDvdAt p ((p : ℤ) ^ 2) ![P.a, P.b, P.c, P.d]) :
    P ∉ davenportHeilbronnSet p := by
  have hd : (p : ℤ) ∣ P.discr :=
    (dvd_pow_self _ two_ne_zero).trans (by simpa using hw.dvd_eval)
  obtain ⟨g, ha, hb⟩ := Cubic.dvd_discr_iff_exists_smul.mp hd
  rw [← weaklyDvdAt_discrPoly_smul_iff g] at hw
  rw [← smul_mem_davenportHeilbronnSet_iff g]
  generalize g • P = Q at ha hb hw ⊢
  have hQ : (p : ℤ) ^ 2 ∣ Q.discr := by simpa using hw.dvd_eval
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hreg := (IsRegular.of_ne_zero hp.ne_zero).left
  have hc := mt (stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b hp hreg ha hb).mpr
    hw.not_stronglyDvdAt
  have ha' := (Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b hp hreg ha hb).mp hQ
  exact notMem_davenportHeilbronnSet_of_sq_dvd_a_of_dvd_b (by tauto) hb

/-- **Weak divisibility for binary cubics.** These are exactly the forms of type
`(1²1)` outside the Davenport–Heilbronn set at odd primes. In particular the weak
part of the sieve is contained in the nonmaximal locus. -/
theorem weaklyDvdAt_discrPoly_sq_iff :
    (discrPoly ℤ).WeaklyDvdAt p ((p : ℤ) ^ 2) ![P.a, P.b, P.c, P.d] ↔
      p ≠ 2 ∧ P ∈ splittingSymbolSet p {(1, 2), (1, 1)} ∧ P ∉ davenportHeilbronnSet p := by
  constructor
  · intro hw
    have hd : (p : ℤ) ∣ P.discr :=
      (dvd_pow_self _ two_ne_zero).trans (by simpa using hw.dvd_eval)
    have hs := dvd_discr_iff_map_eq_zero_or_mem_splittingSymbolSet.mp hd
    have hn := mt stronglyDvdAt_discrPoly_sq_iff.mpr hw.not_stronglyDvdAt
    exact ⟨by tauto, by tauto, notMem_davenportHeilbronnSet_of_weaklyDvdAt_discrPoly hw⟩
  · rintro ⟨hp, hs, hn⟩
    rw [mem_splittingSymbolSet_iff] at hs
    have hd : (p : ℤ) ^ 2 ∣ P.discr := by
      by_contra h
      exact hn (mem_davenportHeilbronnSet_of_not_sq_dvd_discr h)
    rw [weaklyDvdAt_iff, stronglyDvdAt_discrPoly_sq_iff]
    refine ⟨by simpa using hd, ?_⟩
    rintro (h | h | h)
    · exact hs.1 h
    · exact (by decide : ({(1, 2), (1, 1)} : Multiset (ℕ × ℕ)) ≠ {(1, 3)})
        (hs.2.symm.trans (mem_splittingSymbolSet_iff.mp h).2)
    · exact hp h.1

end TauCeti.Cubic
