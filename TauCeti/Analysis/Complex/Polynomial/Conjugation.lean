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
conjugates of those in the open upper half-plane (`Polynomial.filter_im_neg_aroots`). Hence the
complex roots split into the roots in the open upper half-plane, the real roots and the conjugates
of the former (`Polynomial.aroots_eq_filter_add`), the degree is twice the number of roots in
the open upper half-plane plus the number of real roots
(`Polynomial.natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero`), and the complex
roots partition with multiplicity into real singletons and pairs of nonreal complex conjugates
(`Polynomial.exists_sum_eq_roots_map_ofReal`).
More generally, the roots of the image of a polynomial under the conjugate `star φ` of a ring
homomorphism `φ` into `ℂ` are the conjugates of those of its image under `φ`
(`Polynomial.roots_map_star`).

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

/-- The roots of the image of `P` under the conjugate `star φ` of a ring homomorphism
`φ : E → ℂ` are the complex conjugates of those of `φ(P)`, with multiplicity. -/
theorem roots_map_star {E : Type*} [Semiring E] (P : E[X]) (φ : E →+* ℂ) :
    (P.map (star φ)).roots = (P.map φ).roots.map (starRingEnd ℂ) := by
  rw [RingHom.star_def, ← map_map]
  exact (roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    IsAlgClosed.card_roots_eq_natDegree).symm

/-- Complex conjugation permutes the complex roots of a real polynomial, preserving
multiplicities. -/
theorem map_conj_aroots (P : ℝ[X]) : (P.aroots ℂ).map (starRingEnd ℂ) = P.aroots ℂ := by
  have h : star (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    rw [RingHom.star_def]
    exact RingHom.ext Complex.conj_ofReal
  rw [aroots_def, ← roots_map_star, h]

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

/-- The complex roots of a real polynomial partition, with multiplicity, into real singletons
and pairs of nonreal complex conjugates. -/
theorem exists_sum_eq_roots_map_ofReal (p : ℝ[X]) :
    ∃ (k : ℕ) (s : Fin k → Multiset ℂ),
      (∀ j, (∃ r : ℝ, s j = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s j = {z, star z}) ∧
        ∑ j, s j = (p.map (algebraMap ℝ ℂ)).roots := by
  let s_pos := (p.aroots ℂ).filter fun z ↦ 0 < z.im
  let s_real := (p.aroots ℂ).filter fun z ↦ z.im = 0
  let M : Multiset (Multiset ℂ) :=
    s_pos.map (fun z ↦ ({z, star z} : Multiset ℂ)) +
      s_real.map (fun z ↦ ({(z.re : ℂ)} : Multiset ℂ))
  refine ⟨M.toList.length, fun i ↦ M.toList[i.val], fun j ↦ ?_, ?_⟩
  · have hj : M.toList[j.val] ∈ M := Multiset.mem_toList.mp (List.getElem_mem j.isLt)
    rcases Multiset.mem_add.mp hj with h | h
    · obtain ⟨z, hz, hzq⟩ := Multiset.mem_map.mp h
      exact .inr ⟨z, (Multiset.mem_filter.mp hz).2.ne', hzq.symm⟩
    · obtain ⟨z, _, hzq⟩ := Multiset.mem_map.mp h
      exact .inl ⟨z.re, hzq.symm⟩
  · rw [Fin.sum_univ_getElem, Multiset.sum_toList, Multiset.sum_add]
    have hpos : (s_pos.map fun z ↦ ({z, star z} : Multiset ℂ)).sum =
        s_pos + s_pos.map (starRingEnd ℂ) := by
      have hpair : ∀ z : ℂ, ({z, star z} : Multiset ℂ) = {z} + {starRingEnd ℂ z} := fun z ↦ by
        simp [Multiset.insert_eq_cons]
      simp_rw [hpair, Multiset.sum_map_add, Multiset.sum_map_singleton]
      rw [show (s_pos.map fun i ↦ ({(starRingEnd ℂ) i} : Multiset ℂ)) =
          (s_pos.map (starRingEnd ℂ)).map fun w ↦ ({w} : Multiset ℂ) from
        (Multiset.map_map _ _ _).symm, Multiset.sum_map_singleton]
    have hreal : (s_real.map fun z ↦ ({(z.re : ℂ)} : Multiset ℂ)).sum = s_real := by
      have hmap : (s_real.map fun z ↦ ({(z.re : ℂ)} : Multiset ℂ)) = s_real.map fun z ↦ {z} :=
        Multiset.map_congr rfl fun z hz ↦
          congrArg (fun w : ℂ ↦ ({w} : Multiset ℂ))
            (Complex.ext rfl (by simp [(Multiset.mem_filter.mp hz).2]))
      rw [hmap, Multiset.sum_map_singleton]
    rw [hpos, hreal, ← aroots_def, aroots_eq_filter_add p]
    abel

end Polynomial
