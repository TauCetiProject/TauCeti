/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.DiscriminantLocus
public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.SplittingSymbol
public import TauCeti.RingTheory.MvPolynomial.StronglyDvd
import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Discriminant
import TauCeti.Algebra.Polynomial.Cubic.Basic
import Mathlib.Data.Nat.Prime.Int
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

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

variable {P : Cubic ℤ} {p : ℕ} {q : ℤ}

/-- Strong divisibility of the cubic discriminant tested on all integral lifts of
the reduced binary cubic. -/
theorem stronglyDvdAt_discrPoly_iff_forall_map_eq :
    (discrPoly ℤ).StronglyDvdAt p q ![P.a, P.b, P.c, P.d] ↔
      ∀ Q : Cubic ℤ, P.map (Int.castRingHom (ZMod p)) = Q.map (Int.castRingHom (ZMod p)) →
        q ∣ Q.discr := by
  rw [stronglyDvdAt_iff]
  constructor
  · intro h Q hQ
    have hsub : ∀ i, (p : ℤ) ∣ ![Q.a, Q.b, Q.c, Q.d] i - ![P.a, P.b, P.c, P.d] i := by
      rw [Cubic.ext_iff] at hQ
      simp only [Cubic.map_a, Cubic.map_b, Cubic.map_c, Cubic.map_d, Int.coe_castRingHom,
        ZMod.intCast_eq_intCast_iff_dvd_sub] at hQ
      intro i
      fin_cases i <;> simp_all
    simpa using h _ hsub
  · intro h v hv
    rw [eval_discrPoly]
    apply h
    ext
    · simpa [ZMod.intCast_eq_intCast_iff_dvd_sub] using hv 0
    · simpa [ZMod.intCast_eq_intCast_iff_dvd_sub] using hv 1
    · simpa [ZMod.intCast_eq_intCast_iff_dvd_sub] using hv 2
    · simpa [ZMod.intCast_eq_intCast_iff_dvd_sub] using hv 3

/-- Strong divisibility of the cubic discriminant is invariant under integral substitutions. -/
@[simp↓]
theorem stronglyDvdAt_discrPoly_smul_iff (g : GL (Fin 2) ℤ) :
    (discrPoly ℤ).StronglyDvdAt p q ![(g • P).a, (g • P).b, (g • P).c, (g • P).d] ↔
      (discrPoly ℤ).StronglyDvdAt p q ![P.a, P.b, P.c, P.d] := by
  rw [stronglyDvdAt_discrPoly_iff_forall_map_eq, stronglyDvdAt_discrPoly_iff_forall_map_eq]
  have transport (s : GL (Fin 2) ℤ) (Q : Cubic ℤ) :
      q ∣ (s • Q).discr ↔ q ∣ Q.discr := by
    rw [Cubic.discr_smul, Int.isUnit_sq (GeneralLinearGroup.det s).isUnit, one_mul]
  constructor
  · intro h Q hQ
    apply (transport g Q).mp
    apply h
    rw [← Cubic.smul_map, ← Cubic.smul_map, hQ]
  · intro h Q hQ
    apply (transport g⁻¹ Q).mp
    apply h
    rw [← Cubic.smul_map, ← hQ, ← Cubic.smul_map, map_inv, inv_smul_smul]

/-- Weak divisibility of the cubic discriminant is invariant under integral substitutions. -/
@[simp↓]
theorem weaklyDvdAt_discrPoly_smul_iff (g : GL (Fin 2) ℤ) :
    (discrPoly ℤ).WeaklyDvdAt p q ![(g • P).a, (g • P).b, (g • P).c, (g • P).d] ↔
      (discrPoly ℤ).WeaklyDvdAt p q ![P.a, P.b, P.c, P.d] := by
  rw [weaklyDvdAt_iff, weaklyDvdAt_iff, stronglyDvdAt_discrPoly_smul_iff]
  have he (Q : Cubic ℤ) : eval ![Q.a, Q.b, Q.c, Q.d] (discrPoly ℤ) = Q.discr := by simp
  rw [he, he, Cubic.discr_smul, Int.isUnit_sq (GeneralLinearGroup.det g).isUnit, one_mul]

variable [Fact p.Prime]

/-- A prime divides the discriminant exactly when an integral substitution makes
the first two coefficients vanish modulo that prime. -/
theorem dvd_discr_iff_exists_smul :
    (p : ℤ) ∣ P.discr ↔ ∃ g : GL (Fin 2) ℤ, (p : ℤ) ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b := by
  let φ := Int.castRingHom (ZMod p)
  have hD : (p : ℤ) ∣ P.discr ↔ (P.map φ).discr = 0 := by
    rw [Cubic.discr_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hD]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Cubic.discr_eq_zero_iff_exists_specialLinearGroup_smul.mp h
    obtain ⟨g, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective s
    have he : SpecialLinearGroup.toGL (SpecialLinearGroup.map φ g) =
        GeneralLinearGroup.map φ (SpecialLinearGroup.toGL g) := by
      ext; rfl
    rw [he, Cubic.smul_map] at hs
    exact ⟨_, by simpa only [Cubic.map_a, Cubic.map_b, φ, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd] using hs⟩
  · rintro ⟨g, ha, hb⟩
    rw [← Cubic.discr_smul_eq_zero_iff (GeneralLinearGroup.map φ g), Cubic.smul_map]
    rw [Cubic.discr, Cubic.map_a, Cubic.map_b, Int.coe_castRingHom,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb]
    ring

/-- With a multiple zero at infinity modulo `p`, the discriminant is congruent to
`-4 a c³` modulo `p²`. Thus the double-root case tests the leading coefficient,
except at two. -/
theorem sq_dvd_discr_iff_of_dvd_a_of_dvd_b (ha : (p : ℤ) ∣ P.a) (hb : (p : ℤ) ∣ P.b) :
    (p : ℤ) ^ 2 ∣ P.discr ↔ p = 2 ∨ (p : ℤ) ∣ P.c ∨ (p : ℤ) ^ 2 ∣ P.a := by
  have hp := (Fact.out : p.Prime)
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hmod : (p : ℤ) ^ 2 ∣ P.discr - p * (-(2 ^ 2) * P.c ^ 3 * x) := by
    refine ⟨y ^ 2 * P.c ^ 2 - 4 * p * y ^ 3 * P.d - 27 * x ^ 2 * P.d ^ 2 +
      18 * x * y * P.c * P.d, ?_⟩
    rw [Cubic.discr, hx, hy]
    ring
  have htwo : (p : ℤ) ∣ 2 ↔ p = 2 := by
    exact_mod_cast (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two)
  rw [dvd_iff_dvd_of_dvd_sub hmod, hx, sq (p : ℤ)]
  simp only [mul_dvd_mul_iff_left hp'.ne_zero, hp'.dvd_mul, dvd_neg,
    hp'.dvd_pow_iff_dvd two_ne_zero, hp'.dvd_pow_iff_dvd three_ne_zero, htwo, or_assoc]

/-- In coordinates with a multiple zero at infinity, strong divisibility by `p²`
requires a triple zero or the zero form modulo `p`, except at two. -/
theorem stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b
    (ha : (p : ℤ) ∣ P.a) (hb : (p : ℤ) ∣ P.b) :
    (discrPoly ℤ).StronglyDvdAt p ((p : ℤ) ^ 2) ![P.a, P.b, P.c, P.d] ↔
      p = 2 ∨ (p : ℤ) ∣ P.c := by
  rw [stronglyDvdAt_discrPoly_iff_forall_map_eq]
  constructor
  · -- Test the lift whose leading coefficient is exactly p.
    intro h
    let Q : Cubic ℤ := ⟨p, P.b, P.c, P.d⟩
    have hQ : (p : ℤ) ^ 2 ∣ Q.discr := h Q (by
      ext <;> simp [Q, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha])
    have hp := (Fact.out : p.Prime)
    have hn : ¬ (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.one_lt] : p < p ^ 2)
    simpa only [Q, hn, or_false] using
      (sq_dvd_discr_iff_of_dvd_a_of_dvd_b (P := Q) dvd_rfl hb).mp hQ
  · intro h Q hQ
    have hcast (x : ℤ) : (p : ℤ) ∣ x ↔ (x : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
    rw [Cubic.ext_iff] at hQ
    simp only [Cubic.map_a, Cubic.map_b, Cubic.map_c, Cubic.map_d, Int.coe_castRingHom] at hQ
    apply (sq_dvd_discr_iff_of_dvd_a_of_dvd_b (p := p) _ _).mpr
    · exact h.imp_right fun hc ↦ Or.inl ((hcast _).mpr (hQ.2.2.1 ▸ (hcast _).mp hc))
    · rwa [hcast, ← hQ.1, ← hcast]
    · rwa [hcast, ← hQ.2.1, ← hcast]

/-- The singular residue classes of binary cubics are the zero form and the two
splitting symbols with a repeated linear factor. -/
theorem dvd_discr_iff_map_eq_zero_or_mem_splittingSymbolSet :
    (p : ℤ) ∣ P.discr ↔ P.map (Int.castRingHom (ZMod p)) = 0 ∨
      P ∈ splittingSymbolSet p {(1, 2), (1, 1)} ∨ P ∈ splittingSymbolSet p {(1, 3)} := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.coe_castRingHom, ← Cubic.discr_map]
  by_cases h : P.map (Int.castRingHom (ZMod p)) = 0
  · rw [h]
    have hz : (0 : Cubic (ZMod p)) = ⟨0, 0, 0, 0⟩ := rfl
    simp [hz, Cubic.discr]
  simp only [Cubic.discr_eq_zero_iff_splittingSymbol h, mem_splittingSymbolSet_iff, h,
    ne_eq, not_false_eq_true, true_and, false_or]

/-- **Strong divisibility for binary cubics.** For an odd prime the strong classes
are the zero class and the forms with a triple projective root. At two every
singular reduction gives strong divisibility. -/
theorem stronglyDvdAt_discrPoly_sq_iff :
    (discrPoly ℤ).StronglyDvdAt p ((p : ℤ) ^ 2) ![P.a, P.b, P.c, P.d] ↔
      P.map (Int.castRingHom (ZMod p)) = 0 ∨ P ∈ splittingSymbolSet p {(1, 3)} ∨
        p = 2 ∧ (p : ℤ) ∣ P.discr := by
  by_cases hd : (p : ℤ) ∣ P.discr
  · obtain ⟨g, ha, hb⟩ := dvd_discr_iff_exists_smul.mp hd
    have hmap : (g • P).map (Int.castRingHom (ZMod p)) = 0 ↔
        P.map (Int.castRingHom (ZMod p)) = 0 := by
      rw [← Cubic.smul_map, Cubic.smul_eq_zero_iff]
    rw [← stronglyDvdAt_discrPoly_smul_iff g,
      stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b ha hb,
      ← smul_mem_splittingSymbolSet_iff g, ← hmap, and_iff_left hd]
    generalize g • P = Q at ha hb ⊢
    by_cases hQ : Q.map (Int.castRingHom (ZMod p)) = 0
    · have hc := congrArg Cubic.c hQ
      have hc' : (p : ℤ) ∣ Q.c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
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
  obtain ⟨g, ha, hb⟩ := dvd_discr_iff_exists_smul.mp hd
  rw [← weaklyDvdAt_discrPoly_smul_iff g] at hw
  rw [← smul_mem_davenportHeilbronnSet_iff g]
  generalize g • P = Q at ha hb hw ⊢
  have hQ : (p : ℤ) ^ 2 ∣ Q.discr := by simpa using hw.dvd_eval
  have hc := mt (stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b ha hb).mpr
    hw.not_stronglyDvdAt
  have ha' := (sq_dvd_discr_iff_of_dvd_a_of_dvd_b ha hb).mp hQ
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
