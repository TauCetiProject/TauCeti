/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Real coefficient descent for complex polynomials

A complex polynomial fixed by conjugation of its coefficients comes from a real polynomial.
In particular, a conjugation-invariant multiset of complex numbers gives the complex roots of
a real monic polynomial. Conversely, complex conjugation permutes the complex roots of a real
polynomial (`Polynomial.map_conj_aroots`), so its roots in the open lower half-plane are the
conjugates of those in the open upper half-plane (`Polynomial.filter_im_neg_aroots`). Hence the
complex roots split into the roots in the open upper half-plane, the real roots and the conjugates
of the former (`Polynomial.aroots_eq_filter_add`), the degree is twice the number of roots in
the open upper half-plane plus the number of real roots
(`Polynomial.natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero`), and the complex
roots partition with multiplicity into real singletons and pairs of nonreal complex conjugates
(`Polynomial.exists_sum_eq_roots_map_ofReal`).

If a ring homomorphism `φ` into `ℂ` sends the coefficients of a polynomial `P` to real numbers,
then the roots of `P` that `φ` sends to the unit circle are closed under inversion
(`Polynomial.IsRoot.inv_of_norm_eq_one`), since `φ` sends the inverse to the complex conjugate.
-/

public section

/-- The part of a multiset of complex numbers in the closed upper half-plane is its part in the
open upper half-plane together with its real part. -/
theorem Multiset.filter_im_pos_add_filter_im_eq_zero (s : Multiset ℂ) :
    s.filter (fun z ↦ 0 < z.im) + s.filter (fun z ↦ z.im = 0) = s.filter (fun z ↦ 0 ≤ z.im) := by
  ext z
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [h.not_ge, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.le, h.ne']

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

/-- **Inverse roots on the unit circle.** If a ring homomorphism `φ` into `ℂ` sends the
coefficients of `P` to real numbers, then the inverse of a root `z` of `P` with `‖φ z‖ = 1` is
again a root of `P`. -/
theorem IsRoot.inv_of_norm_eq_one {K : Type*} [Field K] {P : K[X]} {z : K} (h : P.IsRoot z)
    (φ : K →+* ℂ) (hP : ∀ i, star (φ (P.coeff i)) = φ (P.coeff i)) (hz : ‖φ z‖ = 1) :
    P.IsRoot z⁻¹ := by
  -- `φ` sends `z⁻¹` to the complex conjugate of `φ z`, and conjugation fixes the coefficients.
  have h' := congrArg (fun w ↦ star (φ w)) h.eq_zero
  simp only [← eval₂_at_apply, eval₂_eq_sum_range, star_sum, star_mul', star_pow, hP, map_zero,
    star_zero] at h'
  refine IsRoot.def.2 (φ.injective ?_)
  rw [← eval₂_at_apply, eval₂_eq_sum_range, map_inv₀, Complex.inv_eq_conj hz, map_zero]
  exact h'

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

/-- The complex roots of a real polynomial are those in the open upper half-plane, the real ones,
and the complex conjugates of the first, with multiplicity. -/
theorem aroots_eq_filter_add (P : ℝ[X]) :
    P.aroots ℂ = (P.aroots ℂ).filter (fun z ↦ 0 < z.im) + (P.aroots ℂ).filter (fun z ↦ z.im = 0)
      + ((P.aroots ℂ).filter (fun z ↦ 0 < z.im)).map (starRingEnd ℂ) := by
  rw [← filter_im_neg_aroots]
  ext z
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- The degree of a real polynomial is twice the number of its complex roots in the open upper
half-plane plus the number of its real roots, counted with multiplicity. -/
theorem natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero (P : ℝ[X]) :
    P.natDegree = 2 * Multiset.card ((P.aroots ℂ).filter fun z ↦ 0 < z.im) +
      Multiset.card ((P.aroots ℂ).filter fun z ↦ z.im = 0) := by
  have hdeg : Multiset.card (P.aroots ℂ) = P.natDegree := IsAlgClosed.card_aroots_eq_natDegree
  rw [aroots_eq_filter_add P] at hdeg
  simp only [Multiset.card_add, Multiset.card_map] at hdeg
  omega

/-- Over `ℂ`, the real quadratic `X ^ 2 - 2 (Re z) X + ‖z‖ ^ 2` factors as
`(X - C z) * (X - C (star z))`. -/
theorem map_ofReal_quadratic_eq_mul_star (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ) =
      (X - C z) * (X - C (star z)) := by
  have h1 : ((2 * z.re : ℝ) : ℂ) = z + star z := by
    rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, Complex.coe_algebraMap, h1, h2]
  simp only [map_add, map_mul]
  ring

/-- The complex roots of a real polynomial partition, with multiplicity, into real singletons
and pairs of nonreal complex conjugates. -/
theorem exists_sum_eq_roots_map_ofReal (p : ℝ[X]) :
    ∃ (k : ℕ) (s : Fin k → Multiset ℂ),
      (∀ j, (∃ r : ℝ, s j = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s j = {z, star z}) ∧
        ∑ j, s j = (p.map (algebraMap ℝ ℂ)).roots := by
  induction hn : p.natDegree using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hp0 : p.natDegree = 0
    · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      by_cases h0 : p = 0
      · simp [h0]
      · have hdeg' : (p.map (algebraMap ℝ ℂ)).natDegree = 0 := by
          rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hp0]
        exact (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
          ((card_roots' _).trans_eq hdeg'))).symm
    have hp_ne : p ≠ 0 := fun h ↦ hp0 (by simp [h])
    have hdeg_pos : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective, ← natDegree_pos_iff_degree_pos]
      exact Nat.pos_of_ne_zero hp0
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) (ne_of_gt hdeg_pos)
    have haeval : aeval z p = 0 := by rw [aeval_def, ← eval_map]; exact hz
    have hfac : ∃ (q₀ : ℝ[X]) (s₀ : Multiset ℂ), q₀ ∣ p ∧ q₀ ≠ 0 ∧ 0 < q₀.natDegree ∧
        ((∃ r : ℝ, s₀ = {(r : ℂ)}) ∨ ∃ w : ℂ, w.im ≠ 0 ∧ s₀ = {w, star w}) ∧
        (q₀.map (algebraMap ℝ ℂ)).roots = s₀ := by
      by_cases him : z.im = 0
      · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        refine ⟨X - C z.re, {(z.re : ℂ)}, ?_, X_sub_C_ne_zero _, by simp, .inl ⟨z.re, rfl⟩,
          by simp [roots_X_sub_C]⟩
        rw [dvd_iff_isRoot, IsRoot, ← Complex.ofReal_eq_zero, ← Complex.coe_algebraMap,
          ← aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap, ← hzr, haeval]
      · have hd : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by
          compute_degree!
        refine ⟨X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2), {z, star z},
          quadratic_dvd_of_aeval_eq_zero_im_ne_zero p haeval him,
          fun h ↦ by rw [h, natDegree_zero] at hd; exact absurd hd (by decide), by omega,
          .inr ⟨z, him, rfl⟩, ?_⟩
        rw [map_ofReal_quadratic_eq_mul_star,
          roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
          roots_X_sub_C, roots_X_sub_C, Multiset.insert_eq_cons, Multiset.singleton_add]
    obtain ⟨q₀, s₀, ⟨q, hq⟩, hq₀_ne, hq₀_pos, hs₀, hq₀_roots⟩ := hfac
    have hq0 : q ≠ 0 := fun h ↦ hp_ne (by simp [hq, h])
    have hqdeg : q.natDegree < n := by
      have := congrArg natDegree hq; rw [natDegree_mul hq₀_ne hq0] at this; omega
    obtain ⟨k, s, hs, hsum⟩ := ih q.natDegree hqdeg q rfl
    refine ⟨k + 1, Fin.cons s₀ s, Fin.cases hs₀ hs, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [hsum, hq, Polynomial.map_mul, roots_mul, hq₀_roots]
    exact mul_ne_zero ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq₀_ne)
      ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq0)

end Polynomial
