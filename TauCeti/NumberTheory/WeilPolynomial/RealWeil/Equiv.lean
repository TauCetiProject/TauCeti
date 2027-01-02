/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.RealWeil.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.WeilPolynomial.RealWeil.Roots
import TauCeti.NumberTheory.WeilPolynomial.Reciprocal

/-!
# The real Weil polynomial correspondence

The Weil lift takes a degree-`g` integer polynomial to a `q`-symmetric polynomial of degree
`2 * g`. Taking its real Weil polynomial recovers the input. Consequently the real Weil
polynomial gives a bijection between symmetric Weil `q`-polynomials of degree `2 * g` and
monic integer polynomials of degree `g` with all complex roots real in `[-2 √q, 2 √q]`.
This includes `q = 0` and `g = 0`.

The inverse is the integral polynomial `weilLift (q : ℤ) g h`, so the correspondence uses
neither an ordering of the roots nor evaluation of a reciprocal at zero.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

open Polynomial

namespace TauCeti

variable {q g : ℕ} {h : ℤ[X]}

/-- The Weil lift of a degree-`g` integer polynomial is `q`-symmetric of genus `g`.
Monicity and bounds on the roots are not required. -/
theorem isWeilSymmetric_weilLift (hg : h.natDegree = g) :
    IsWeilSymmetric q g (weilLift (q : ℤ) g h) := by
  rcases eq_or_ne h 0 with rfl | h0
  · have : g = 0 := by simpa using hg.symm
    subst g
    simp [isWeilSymmetric_iff]
  have hd : (weilLift (q : ℤ) g h).natDegree = 2 * g := by
    rw [natDegree_weilLift _ hg.le h0, hg, two_mul]
  rcases q.eq_zero_or_pos with rfl | hq
  · refine isWeilSymmetric_iff.2 ⟨hd, fun j hj ↦ ?_⟩
    rcases g.eq_zero_or_pos with rfl | hg0
    · obtain rfl : j = 0 := by omega
      simp
    rcases j.eq_zero_or_pos with rfl | hj0
    · simp [zero_pow hg0.ne']
    · simp [zero_pow hg0.ne', zero_pow hj0.ne']
  refine (isWeilSymmetric_iff_aroots_map_div (K := ℂ) hq hd).2 ⟨?_, ?_⟩
  · rw [coeff_zero_weilLift, leadingCoeff, hd, coeff_two_mul_weilLift]
  have hgC : (h.map (algebraMap ℤ ℂ)).natDegree = g := by
    rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)]
  obtain ⟨S, hS, -⟩ := exists_roots_weilLift_eq_add_map_div (q := (q : ℂ)) hgC
    (IsAlgClosed.splits _)
  have hroots : (weilLift (q : ℤ) g h).aroots ℂ = S + S.map ((q : ℂ) / ·) := by
    simpa only [aroots_def, map_weilLift, map_natCast] using hS
  rw [hroots, Multiset.map_add, Multiset.map_map]
  simpa only [Function.comp_def, div_div_cancel₀ (show (q : ℂ) ≠ 0 from Nat.cast_ne_zero.2 hq.ne'),
    Multiset.map_id'] using add_comm (S.map ((q : ℂ) / ·)) S

/-- Taking the real Weil polynomial of a degree-`g` Weil lift recovers the input. -/
@[simp]
theorem realWeilPolynomial_weilLift (hg : h.natDegree = g) :
    realWeilPolynomial q g (weilLift (q : ℤ) g h) = h := by
  rcases q.eq_zero_or_pos with rfl | hq
  · rw [Nat.cast_zero, weilLift_zero_left hg.le, realWeilPolynomial_def]
    have hc (i : ℕ) : (X ^ g * h).coeff (g + i) = h.coeff i := by
      rw [add_comm, coeff_X_pow_mul]
    have hc0 : (X ^ g * h).coeff g = h.coeff 0 := by simpa using hc 0
    rw [hc0]
    simp_rw [hc]
    simp only [Nat.cast_zero]
    conv_rhs =>
      rw [h.as_sum_range_C_mul_X_pow' (n := g + 1) (by omega),
        Finset.sum_range_eq_add_Ico (fun i ↦ C (h.coeff i) * X ^ i) (by omega),
        Finset.Ico_add_one_right_eq_Icc]
    simp only [pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [dickson_param_zero 1 (by have := (Finset.mem_Icc.1 hi).1; omega)]
  apply (weilLift_inj (q : ℤ) (natDegree_realWeilPolynomial_le q g _) hg.le).mp
  exact (realWeilPolynomial_spec hq (isWeilSymmetric_weilLift hg)).symm

/-- A monic integer polynomial lifts to a Weil `q`-polynomial exactly when all its complex
roots are real and lie in `[-2 √q, 2 √q]`. -/
theorem isWeilPolynomial_weilLift_iff (hh : h.Monic) :
    IsWeilPolynomial q (weilLift (q : ℤ) h.natDegree h) ↔
      ∀ z ∈ h.aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 * √q := by
  refine ⟨fun hW z hz ↦ ?_, isWeilPolynomial_weilLift hh⟩
  have hroot : z ∈ (realWeilPolynomial q h.natDegree
      (weilLift (q : ℤ) h.natDegree h)).aroots ℂ := by
    rwa [realWeilPolynomial_weilLift rfl]
  exact hW.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial
    (isWeilSymmetric_weilLift rfl) hroot

/-- The real Weil polynomial correspondence: symmetric Weil `q`-polynomials of genus `g`
are in bijection with monic degree-`g` integer polynomials with all complex roots real in
`[-2 √q, 2 √q]`. The inverse is the Weil lift. -/
noncomputable def realWeilPolynomialEquiv (q g : ℕ) :
    {P : ℤ[X] // IsWeilPolynomial q P ∧ IsWeilSymmetric q g P} ≃
      {h : ℤ[X] // h.Monic ∧ h.natDegree = g ∧
        ∀ z ∈ h.aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 * √q} where
  toFun P := ⟨realWeilPolynomial q g P, P.property.2.monic_realWeilPolynomial P.property.1.monic,
    P.property.2.natDegree_realWeilPolynomial,
    fun _ hz ↦ P.property.1.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial
      P.property.2 hz⟩
  invFun h := ⟨weilLift (q : ℤ) g h, by
    obtain ⟨h, hm, hd, hr⟩ := h
    dsimp only
    exact ⟨hd ▸ isWeilPolynomial_weilLift hm hr, isWeilSymmetric_weilLift hd⟩⟩
  left_inv P := Subtype.ext (P.property.1.eq_weilLift_realWeilPolynomial P.property.2).symm
  right_inv h := Subtype.ext (realWeilPolynomial_weilLift h.property.2.1)

/-- The forward map of the real Weil polynomial correspondence. -/
@[simp]
theorem realWeilPolynomialEquiv_apply (q g : ℕ)
    (P : {P : ℤ[X] // IsWeilPolynomial q P ∧ IsWeilSymmetric q g P}) :
    (realWeilPolynomialEquiv q g P : ℤ[X]) = realWeilPolynomial q g P := (rfl)

/-- The inverse map of the real Weil polynomial correspondence. -/
@[simp]
theorem realWeilPolynomialEquiv_symm_apply (q g : ℕ)
    (h : {h : ℤ[X] // h.Monic ∧ h.natDegree = g ∧
      ∀ z ∈ h.aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 * √q}) :
    ((realWeilPolynomialEquiv q g).symm h : ℤ[X]) = weilLift (q : ℤ) g h := (rfl)

end TauCeti
