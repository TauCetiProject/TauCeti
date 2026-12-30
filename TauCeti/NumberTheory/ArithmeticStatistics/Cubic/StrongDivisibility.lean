/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.DiscriminantLocus
public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.SplittingSymbol
public import TauCeti.RingTheory.MvPolynomial.StronglyDvd
import Mathlib.RingTheory.Ideal.Quotient.Defs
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

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.Cubic

section Substitution

variable {R : Type*} [CommRing R] {P : Cubic R} {p q : R}

/-- Strong divisibility tests all cubics with the same reduction under a map
that identifies exactly the elements congruent modulo `p`. -/
theorem stronglyDvdAt_discrPoly_iff_forall_map_eq {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : ∀ x y : R, φ x = φ y ↔ p ∣ y - x) :
    (discrPoly R).StronglyDvdAt p q ![P.a, P.b, P.c, P.d] ↔
      ∀ Q : Cubic R, P.map φ = Q.map φ → q ∣ Q.discr := by
  rw [stronglyDvdAt_iff]
  constructor
  · intro h Q hQ
    have hsub : ∀ i, p ∣ ![Q.a, Q.b, Q.c, Q.d] i - ![P.a, P.b, P.c, P.d] i := by
      simp only [Cubic.ext_iff, Cubic.map_a, Cubic.map_b, Cubic.map_c, Cubic.map_d, hφ] at hQ
      intro i
      fin_cases i <;> simp_all
    simpa using h _ hsub
  · intro h v hv
    rw [eval_discrPoly]
    apply h
    ext
    · simpa [hφ] using hv 0
    · simpa [hφ] using hv 1
    · simpa [hφ] using hv 2
    · simpa [hφ] using hv 3

/-- Strong divisibility of the cubic discriminant is invariant under invertible substitutions. -/
@[simp↓]
theorem stronglyDvdAt_discrPoly_smul_iff (g : GL (Fin 2) R) :
    (discrPoly R).StronglyDvdAt p q ![(g • P).a, (g • P).b, (g • P).c, (g • P).d] ↔
      (discrPoly R).StronglyDvdAt p q ![P.a, P.b, P.c, P.d] := by
  let φ := Ideal.Quotient.mk (Ideal.span {p})
  have hφ (x y : R) : φ x = φ y ↔ p ∣ y - x := by
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  simp only [stronglyDvdAt_discrPoly_iff_forall_map_eq hφ]
  constructor
  · intro h Q hQ
    apply (Cubic.dvd_discr_smul_iff g Q).mp
    apply h
    rw [← Cubic.smul_map, ← Cubic.smul_map, hQ]
  · intro h Q hQ
    apply (Cubic.dvd_discr_smul_iff g⁻¹ Q).mp
    apply h
    rw [← Cubic.smul_map, ← hQ, ← Cubic.smul_map, map_inv, inv_smul_smul]

/-- Weak divisibility of the cubic discriminant is invariant under invertible substitutions. -/
@[simp↓]
theorem weaklyDvdAt_discrPoly_smul_iff (g : GL (Fin 2) R) :
    (discrPoly R).WeaklyDvdAt p q ![(g • P).a, (g • P).b, (g • P).c, (g • P).d] ↔
      (discrPoly R).WeaklyDvdAt p q ![P.a, P.b, P.c, P.d] := by
  rw [weaklyDvdAt_iff, weaklyDvdAt_iff, stronglyDvdAt_discrPoly_smul_iff]
  have he (Q : Cubic R) : eval ![Q.a, Q.b, Q.c, Q.d] (discrPoly R) = Q.discr := by simp
  rw [he, he, Cubic.dvd_discr_smul_iff]

end Substitution

variable {P : Cubic ℤ} {p : ℕ} [Fact p.Prime]

/-- In coordinates with a multiple zero at infinity, strong divisibility by `p²`
requires a triple zero or the zero form modulo `p`, except at two. -/
theorem stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b
    (ha : (p : ℤ) ∣ P.a) (hb : (p : ℤ) ∣ P.b) :
    (discrPoly ℤ).StronglyDvdAt p ((p : ℤ) ^ 2) ![P.a, P.b, P.c, P.d] ↔
      p = 2 ∨ (p : ℤ) ∣ P.c := by
  rw [stronglyDvdAt_discrPoly_iff_forall_map_eq (φ := Int.castRingHom (ZMod p))
    (fun x y ↦ ZMod.intCast_eq_intCast_iff_dvd_sub x y p)]
  constructor
  · -- Test the lift whose leading coefficient is exactly p.
    intro h
    let Q : Cubic ℤ := ⟨p, P.b, P.c, P.d⟩
    have hQ : (p : ℤ) ^ 2 ∣ Q.discr := h Q (by
      ext <;> simp [Q, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha])
    have hp := (Fact.out : p.Prime)
    have hn : ¬ (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      exact_mod_cast Nat.not_pos_pow_dvd hp.one_lt (by decide : 1 < 2)
    simpa only [Q, hn, or_false] using
      (Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b (P := Q) dvd_rfl hb).mp hQ
  · intro h Q hQ
    have hcast (x : ℤ) : (p : ℤ) ∣ x ↔ (x : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
    rw [Cubic.ext_iff] at hQ
    simp only [Cubic.map_a, Cubic.map_b, Cubic.map_c, Cubic.map_d, Int.coe_castRingHom] at hQ
    apply (Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b (p := p) _ _).mpr
    · exact h.imp_right fun hc ↦ Or.inl ((hcast _).mpr (hQ.2.2.1 ▸ (hcast _).mp hc))
    · rwa [hcast, ← hQ.1, ← hcast]
    · rwa [hcast, ← hQ.2.1, ← hcast]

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
    rw [← stronglyDvdAt_discrPoly_smul_iff g,
      stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b ha hb,
      ← smul_mem_splittingSymbolSet_iff g, ← hmap, and_iff_left hd]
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
  have hc := mt (stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b ha hb).mpr
    hw.not_stronglyDvdAt
  have ha' := (Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b ha hb).mp hQ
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
