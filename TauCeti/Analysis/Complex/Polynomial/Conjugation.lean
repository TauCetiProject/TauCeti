/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Real coefficient descent for complex polynomials

A complex polynomial fixed by conjugation of its coefficients comes from a real polynomial.
In particular, a conjugation-invariant multiset of complex numbers gives the complex roots of
a real monic polynomial. Conversely, complex conjugation permutes the complex roots of a real
polynomial (`Polynomial.map_conj_aroots`), so its roots in the open lower half-plane are the
conjugates of those in the open upper half-plane (`Polynomial.filter_im_neg_aroots`).
-/

public section

namespace Polynomial

open scoped ComplexConjugate

/-- A complex polynomial whose coefficients are fixed by conjugation lifts to a real polynomial. -/
theorem exists_map_of_map_conj_eq {p : ℂ[X]}
    (hp : p.map (starRingEnd ℂ) = p) : ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) = p := by
  apply (mem_lifts p).1
  apply (lifts_iff_coeff_lifts p).2
  intro n
  have h := congrArg (fun r : ℂ[X] ↦ r.coeff n) hp
  rw [coeff_map] at h
  exact ⟨(p.coeff n).re, Complex.conj_eq_iff_re.1 h⟩

/-- A conjugation-invariant multiset of complex numbers is the complex root multiset of a real
monic polynomial. Its complexification is the product of the corresponding monic linear factors. -/
theorem exists_monic_map_roots_of_map_conj_eq (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) :
    ∃ q : ℝ[X], q.Monic ∧
      q.map (algebraMap ℝ ℂ) = (s.map fun z ↦ X - C z).prod := by
  let p := (s.map fun z ↦ X - C z).prod
  have hmap : p.map (starRingEnd ℂ) = p := by
    calc
      p.map (starRingEnd ℂ) = ((s.map (starRingEnd ℂ)).map fun z ↦ X - C z).prod := by
        simp only [p, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.map_sub, map_X, map_C]
      _ = p := by rw [hs]
  obtain ⟨q, hq⟩ := exists_map_of_map_conj_eq hmap
  refine ⟨q, ?_, hq⟩
  apply ((algebraMap ℝ ℂ).injective.monic_map_iff).2
  rw [hq]
  exact monic_multisetProd_X_sub_C s

/-- Complex conjugation permutes the complex roots of a real polynomial, preserving
multiplicities. -/
theorem map_conj_aroots (P : ℝ[X]) : (P.aroots ℂ).map (starRingEnd ℂ) = P.aroots ℂ := by
  have hmap : (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
    rw [map_map]
    congr 1
    exact RingHom.ext Complex.conj_ofReal
  rw [aroots_def, roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    IsAlgClosed.card_roots_eq_natDegree, hmap]

/-- The complex roots of a real polynomial in the open lower half-plane are the complex
conjugates of those in the open upper half-plane, with multiplicity. -/
theorem filter_im_neg_aroots (P : ℝ[X]) :
    (P.aroots ℂ).filter (fun z ↦ z.im < 0) =
      ((P.aroots ℂ).filter (fun z ↦ 0 < z.im)).map (starRingEnd ℂ) := by
  conv_lhs => rw [← map_conj_aroots P]
  rw [Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun z _ ↦ by simp

end Polynomial
