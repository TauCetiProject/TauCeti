/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Arcs on which a rotated complex number has positive real part

For `w ≠ 0` and a positive integer `r`, the real part of `w exp (-i r φ)` is a sinusoid in the
direction `φ`, with period `2 π / r`. Its zeros are simple, and it changes sign under
`φ ↦ φ + π / r`. Hence an open arc of directions on which it is positive has length at most
`π / r`, and an open arc containing a direction where it is not positive also contains one where it
is negative. The sign at `φ` decides whether `exp (w z^(-r))` grows or decays as `z → 0` along the
ray `arg z = φ`, which governs the flatness of the exponentials of an irregular singular point.

## Main results

* `TauCeti.exists_mem_Ioo_re_mul_cexp_neg`: near a direction where the real part is not positive
  there is one where it is negative.
* `TauCeti.sub_le_pi_div_of_forall_re_mul_cexp_pos`: an open arc on which the real part is positive
  has length at most `π / r`.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

variable {r : ℕ} {w : ℂ} {a b : ℝ}

/-- The zeros of `φ ↦ re (w exp (-i r φ))` are simple: near a direction where it is not positive
there is one where it is negative. -/
theorem exists_mem_Ioo_re_mul_cexp_neg (hr : r ≠ 0) (hw : w ≠ 0) {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Ioo a b) (h : (w * cexp (-(r * φ₀ * I))).re ≤ 0) :
    ∃ φ ∈ Ioo a b, (w * cexp (-(r * φ * I))).re < 0 := by
  by_contra! hpos
  -- otherwise `φ₀` is a local minimum with value `0`, where the real and imaginary parts vanish
  have hmin : IsLocalMin (fun φ : ℝ ↦ (w * cexp (-(r * φ * I))).re) φ₀ := by
    filter_upwards [Ioo_mem_nhds hφ₀.1 hφ₀.2] with φ hφ using h.trans (hpos φ hφ)
  have hd : HasDerivAt (fun φ : ℝ ↦ (w * cexp (-(r * φ * I))).re)
      (w * (cexp (-(r * φ₀ * I)) * (-(r * I)))).re φ₀ := by
    have h₁ : HasDerivAt (fun z : ℂ ↦ w * cexp (-(r * z * I)))
        (w * (cexp (-(r * φ₀ * I)) * (-(r * I)))) (φ₀ : ℂ) := by
      convert ((((hasDerivAt_id' (φ₀ : ℂ)).const_mul (r : ℂ)).mul_const I).fun_neg.cexp).const_mul
        w using 1
      simp
    exact h₁.real_of_complex
  have him := hmin.hasDerivAt_eq_zero hd
  have hrw : w * (cexp (-(r * φ₀ * I)) * (-(r * I))) =
      (r : ℝ) * (-(w * cexp (-(r * φ₀ * I))) * I) := by push_cast; ring
  rw [hrw, re_ofReal_mul, mul_I_re, neg_im, neg_neg] at him
  exact mul_ne_zero hw (Complex.exp_ne_zero _) (Complex.ext (h.antisymm (hpos φ₀ hφ₀))
    ((mul_eq_zero.1 him).resolve_left (by exact_mod_cast hr)))

/-- An open arc on which `re (w exp (-i r φ))` is positive has length at most `π / r`: this real
part changes sign under `φ ↦ φ + π / r`. -/
theorem sub_le_pi_div_of_forall_re_mul_cexp_pos (hr : r ≠ 0)
    (h : ∀ φ ∈ Ioo a b, 0 < (w * cexp (-(r * φ * I))).re) : b - a ≤ π / r := by
  by_contra! hab
  have hpi : 0 < π / r := div_pos Real.pi_pos (by exact_mod_cast hr.bot_lt)
  have h₁ := h ((a + b - π / r) / 2) ⟨by linarith, by linarith⟩
  have h₂ := h ((a + b - π / r) / 2 + π / r) ⟨by linarith, by linarith⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [show -(r * (((a + b - π / r) / 2 + π / r : ℝ) : ℂ) * I) =
    -(r * (((a + b - π / r) / 2 : ℝ) : ℂ) * I) - π * I by push_cast; field_simp; ring,
    exp_sub_pi_mul_I, mul_neg, neg_re] at h₂
  linarith

end TauCeti
