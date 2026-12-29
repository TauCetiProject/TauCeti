/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Nonnegative sesquilinear forms, tested on two vectors

Let `A`, `B`, `C`, `D` be the values `⟨f, f⟩`, `⟨f, g⟩`, `⟨g, f⟩`, `⟨g, g⟩` of a form that is linear
in the first and conjugate linear in the second argument. The form is nonnegative at every
`f + z g` exactly when `0 ≤ A + conj z * B + z * C + z * conj z * D` for all complex `z`. This
condition alone makes the form Hermitian on the two vectors, `C = conj B`, and gives the
Cauchy–Schwarz inequality `‖B‖ ^ 2 ≤ A.re * D.re`.

The statements are about four complex numbers, so they apply where the form is defined only on some
pairs of vectors, for instance an integral `∫ f * conj g` of functions whose products need not all
be integrable. For a Hermitian form on a module see
`LinearMap.norm_apply_sq_le_re_apply_self_mul`.

## Main results

* `Complex.eq_conj_of_forall_nonneg`: Hermitian symmetry.
* `Complex.norm_sq_le_of_forall_nonneg`: the Cauchy–Schwarz inequality.
-/

public section

open scoped ComplexConjugate ComplexOrder

namespace Complex

variable {A B C D : ℂ}

/-- If the form with values `A`, `B`, `C`, `D` on a pair of vectors is nonnegative on all complex
combinations, it is Hermitian. -/
theorem eq_conj_of_forall_nonneg (hz : ∀ z : ℂ, 0 ≤ A + conj z * B + z * C + z * conj z * D) :
    C = conj B := by
  -- Subtract the imaginary parts at opposite arguments.
  have him (z : ℂ) := (Complex.nonneg_iff.mp (hz z)).2
  have h1 := him 1
  have h1' := him (-1)
  have hI := him I
  have hI' := him (-I)
  simp only [add_im, mul_im, mul_re, conj_re, conj_im, neg_re, neg_im, one_re, one_im, I_re,
    I_im] at h1 h1' hI hI'
  apply Complex.ext
  · rw [conj_re]
    linarith
  · rw [conj_im]
    linarith

/-- The **Cauchy–Schwarz inequality** for a form with values `A`, `B`, `C`, `D` on a pair of vectors
that is nonnegative on all complex combinations. -/
theorem norm_sq_le_of_forall_nonneg (hz : ∀ z : ℂ, 0 ≤ A + conj z * B + z * C + z * conj z * D) :
    ‖B‖ ^ 2 ≤ A.re * D.re := by
  obtain rfl := eq_conj_of_forall_nonneg hz
  have hre (z : ℂ) := (Complex.nonneg_iff.mp (hz z)).1
  rw [← normSq_eq_norm_sq]
  rcases (normSq_nonneg B).eq_or_lt with h0 | h0
  · -- For `B = 0` the form on the real axis is `A + t ^ 2 D`.
    obtain rfl : B = 0 := normSq_eq_zero.mp h0.symm
    have key (t : ℝ) : 0 ≤ D.re * (t * t) + 0 * t + A.re := by
      have ht := hre t
      simp only [map_zero, mul_zero, add_zero, add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re,
        ofReal_im] at ht
      linarith
    have hd := discrim_le_zero key
    rw [discrim] at hd
    rw [map_zero]
    linarith
  · have key (t : ℝ) : 0 ≤ normSq B * D.re * (t * t) + -2 * normSq B * t + A.re := by
      have ht := hre ((-t : ℝ) * B)
      simp only [map_mul, conj_ofReal, add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re,
        ofReal_im] at ht
      rw [normSq_apply]
      linarith
    have hd := discrim_le_zero key
    rw [discrim] at hd
    by_contra! hlt
    nlinarith [mul_pos h0 (sub_pos.mpr hlt)]

end Complex
