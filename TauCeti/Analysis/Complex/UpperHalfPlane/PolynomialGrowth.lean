/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic

/-!
# Holomorphic functions of polynomial growth in `Im z` are bounded at `i∞`

If `f` is holomorphic on the upper half-plane and `|f(z)| ≤ A (Im z)ⁿ` on a half-plane `Im z ≥ B`,
uniformly in `Re z`, then `f` is bounded at `i∞`. This is the Phragmén–Lindelöf principle: `f` is
bounded on a horizontal line and has subexponential growth above it, so the bound on the line holds
above it. Uniformity in `Re z` is needed: `f(z) = z` has polynomial growth on vertical strips.

For a periodic function it suffices to have the bound on one vertical strip.
-/

public section

open UpperHalfPlane
open scoped Manifold Nat

namespace TauCeti.UpperHalfPlane

/-- A holomorphic function on `ℍ` that is bounded by `A · (Im z)ⁿ` for `Im z ≥ B` is bounded at
`i∞`. -/
theorem isBoundedAtImInfty_of_norm_le_mul_im_pow {f : ℍ → ℂ} (hf : MDiff f) {A B : ℝ} {n : ℕ}
    (h : ∀ τ : ℍ, B ≤ τ.im → ‖f τ‖ ≤ A * τ.im ^ n) : IsBoundedAtImInfty f := by
  set b := max B 1
  have hb : 0 < b := one_pos.trans_le (le_max_right B 1)
  -- Move the line `Im z = b` to the real axis.
  set g : ℂ → ℂ := fun w ↦ (f ∘ ofComplex) (w + b * Complex.I) with hg
  have him (w : ℂ) : (w + b * Complex.I).im = w.im + b := by simp
  have hgd : DiffContOnCl ℂ g {w | 0 < w.im} := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [Complex.closure_setOfPred_lt_im]
    refine (mdifferentiable_iff.mp hf).comp (differentiable_id.add_const _).differentiableOn
      fun w hw ↦ ?_
    simpa using add_pos_of_nonneg_of_pos hw hb
  have hgb {w : ℂ} (hw : 0 ≤ w.im) : ‖g w‖ ≤ |A| * (w.im + b) ^ n := by
    have hpos : 0 < (w + b * Complex.I).im := him w ▸ add_pos_of_nonneg_of_pos hw hb
    have hτ := h ⟨_, hpos⟩ (by
      rw [UpperHalfPlane.mk_im, him]
      exact (le_max_left B 1).trans (le_add_of_nonneg_left hw))
    rw [UpperHalfPlane.mk_im, him] at hτ
    simp only [hg, Function.comp_apply, ofComplex_apply_of_im_pos hpos]
    exact hτ.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
  have hbound {w : ℂ} (hw : 0 ≤ w.im) : ‖g w‖ ≤ |A| * b ^ n := by
    have hPL := PhragmenLindelof.norm_le_mul_rpow_mul_exp_im_of_forall_pos_norm_le_exp (a := 0)
      (N := 0) (C := |A| * b ^ n) hgd (fun ε hε ↦ ?_) (fun x ↦ ?_) hw
    · simpa using hPL
    · -- `(y + b)ⁿ ≤ n! ε⁻ⁿ exp (ε (y + b))`.
      refine ⟨|A| * (n ! / ε ^ n * Real.exp (ε * b)), fun w hw ↦ (hgb hw.le).trans ?_⟩
      have hexp := Real.pow_div_factorial_le_exp (ε * (w.im + b)) (by positivity) n
      rw [div_le_iff₀ (by positivity), mul_pow, ← le_div_iff₀' (by positivity)] at hexp
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (abs_nonneg A)
      have hle : Real.exp (ε * (w.im + b)) ≤ Real.exp (ε * b) * Real.exp ((0 + ε) * ‖w‖) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [(le_abs_self w.im).trans (Complex.abs_im_le_norm w)]
      calc Real.exp (ε * (w.im + b)) * n ! / ε ^ n
          ≤ Real.exp (ε * b) * Real.exp ((0 + ε) * ‖w‖) * n ! / ε ^ n := by gcongr
        _ = _ := by ring
    · simpa using hgb (w := x) (by simp)
  refine isBoundedAtImInfty_iff.mpr ⟨|A| * b ^ n, b, fun τ hτ ↦ ?_⟩
  have hτb := hbound (w := τ - b * Complex.I) (by simpa using hτ)
  simpa only [hg, sub_add_cancel, Function.comp_apply, ofComplex_apply] using hτb

end TauCeti.UpperHalfPlane
