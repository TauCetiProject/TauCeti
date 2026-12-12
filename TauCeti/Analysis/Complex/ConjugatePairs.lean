/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Products over complex-conjugate pairs

A finite set of complex numbers that is stable under conjugation and contains no real number
splits into conjugate pairs `z, conj z` with `0 < z.im`. If `f` commutes with conjugation, the
product of `f` over such a set is therefore the product of the squared absolute values
`normSq (f z)` over the points with positive imaginary part, a nonnegative real number. This
applies to the values of an integer polynomial at the primitive `n`-th roots of unity, `n ≥ 3`,
which are not real.

## Main results

* `Complex.prod_eq_ofReal_prod_normSq`: the product over a conjugation-stable set without real
  points of a function commuting with conjugation.
* `Polynomial.aeval_conj_int`: conjugation commutes with evaluating an integer polynomial.
* `IsPrimitiveRoot.im_ne_zero`: a primitive `n`-th root of unity in `ℂ` with `n ≥ 3` is not real.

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

end Complex

namespace Polynomial

/-- Conjugation commutes with evaluating an integer polynomial: `g(conj z) = conj (g z)`. -/
theorem aeval_conj_int {K : Type*} [RCLike K] (g : ℤ[X]) (z : K) :
    aeval (conj z) g = conj (aeval z g) := by
  simpa only [aeval_map_algebraMap] using aeval_conj (g.map (algebraMap ℤ ℝ)) z

end Polynomial

namespace IsPrimitiveRoot

/-- A primitive `n`-th root of unity in `ℂ` with `2 < n` is not real. -/
theorem im_ne_zero {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) : ζ.im ≠ 0 := by
  intro him
  have h1 := hζ.norm'_eq_one (by omega)
  -- With `ζ.im = 0`, `ζ` is the real number `ζ.re` of absolute value `1`, so `ζ ^ 2 = 1`.
  have h2 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  have h3 : ζ ^ 2 = 1 := by rw [h2, ← Complex.ofReal_pow, ← sq_abs, h1, one_pow, Complex.ofReal_one]
  have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h3)
  omega

end IsPrimitiveRoot
