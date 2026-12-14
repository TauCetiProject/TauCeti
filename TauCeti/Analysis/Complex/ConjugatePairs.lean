/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Products over complex-conjugate pairs

A finite set of complex numbers that is stable under conjugation and contains no real number
splits into conjugate pairs `z, conj z` with `0 < z.im`. If `f` commutes with conjugation, the
product of `f` over such a set is therefore the product of the squared absolute values
`normSq (f z)` over the points with positive imaginary part, a nonnegative real number. This
applies to the values of an integer polynomial (`Polynomial.aeval_conj_int`) at the primitive
`n`-th roots of unity, `n ≥ 3`, which are not real (`IsPrimitiveRoot.im_ne_zero`).

## Main results

* `Complex.prod_eq_ofReal_prod_normSq`: the product over a conjugation-stable set without real
  points of a function commuting with conjugation.

## References

The proofs are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
file `POLY/Cyclotomic/Discriminant.lean`.
-/

public section

open ComplexConjugate

namespace Complex

/-- If a finite set `s` of complex numbers is stable under conjugation and contains no real
number, and `f` commutes with conjugation on `s`, then `∏ z ∈ s, f z` is the real number
`∏ z ∈ s with 0 < z.im, normSq (f z)`. -/
theorem prod_eq_ofReal_prod_normSq {s : Finset ℂ} (hs : ∀ z ∈ s, conj z ∈ s)
    (hre : ∀ z ∈ s, z.im ≠ 0) {f : ℂ → ℂ} (hf : ∀ z ∈ s, f (conj z) = conj (f z)) :
    ∏ z ∈ s, f z = ((∏ z ∈ s with 0 < z.im, normSq (f z) : ℝ) : ℂ) := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun z ↦ 0 < z.im)]
  -- Conjugation maps the points with negative imaginary part onto those with positive part.
  have h : ∏ z ∈ s with ¬ 0 < z.im, f z = ∏ z ∈ s with 0 < z.im, conj (f z) := by
    refine Finset.prod_nbij' conj conj (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (fun z _ ↦ conj_conj z) (fun z _ ↦ conj_conj z)
      (fun z hz ↦ by rw [hf z (Finset.mem_filter.1 hz).1, conj_conj])
    · simp only [Finset.mem_filter] at hz ⊢
      refine ⟨hs z hz.1, ?_⟩
      rw [conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hz.2) (hre z hz.1))
    · simp only [Finset.mem_filter] at hz ⊢
      refine ⟨hs z hz.1, ?_⟩
      rw [conj_im]
      linarith [hz.2]
  rw [h, ← Finset.prod_mul_distrib, ofReal_prod]
  exact Finset.prod_congr rfl fun z _ ↦ mul_conj (f z)

/-- Split off the real points before pairing the nonreal points. The function is
unrestricted on the real points, whose factors remain in the product. -/
theorem prod_eq_prod_real_mul_ofReal_prod_normSq {s : Finset ℂ} (hs : ∀ z ∈ s, conj z ∈ s)
    {f : ℂ → ℂ} (hf : ∀ z ∈ s, z.im ≠ 0 → f (conj z) = conj (f z)) :
    ∏ z ∈ s, f z = (∏ z ∈ s with z.im = 0, f z) *
      ((∏ z ∈ s with 0 < z.im, normSq (f z) : ℝ) : ℂ) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun z ↦ z.im = 0)]
  congr 1
  have hc : ∀ z ∈ s.filter (fun z ↦ ¬z.im = 0), conj z ∈ s.filter (fun z ↦ ¬z.im = 0) := by
    intro z hz
    obtain ⟨hz, hn⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hs z hz, by simpa using hn⟩
  rw [prod_eq_ofReal_prod_normSq hc (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
    (fun z hz ↦ hf z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)]
  rw [Finset.filter_filter]
  rw [Finset.filter_congr (q := fun z : ℂ ↦ 0 < z.im)
    (fun _ _ ↦ and_iff_right_of_imp fun h ↦ h.ne')]

end Complex
