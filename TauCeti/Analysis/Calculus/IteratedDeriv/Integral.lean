/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Affine changes of time in integrals of iterated derivatives

The squared integral norm of an iterated derivative transforms under an affine change
of the argument by a power of its slope.
-/

public section

namespace TauCeti

/-- For `u` of class `C^m`, `k` times the oriented integral over `[b, c]` of the squared
norm of the `m`th derivative of `s ↦ u (a + k * s)` equals `k^(2m)` times the oriented
integral over `[a + k * b, a + k * c]` of the squared norm of the `m`th derivative of `u`. -/
theorem mul_integral_norm_iteratedDeriv_comp_add_mul_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) {u : ℝ → E}
    (hu : ContDiff ℝ m u) (a k b c : ℝ) :
    k * (∫ t in b..c, ‖iteratedDeriv m (fun s ↦ u (a + k * s)) t‖ ^ 2) =
      k ^ (2 * m) * ∫ t in (a + k * b)..(a + k * c), ‖iteratedDeriv m u t‖ ^ 2 := by
  have huv : ContDiff ℝ m (fun t ↦ u (a + t)) := hu.comp (by fun_prop)
  have heq := iteratedDeriv_comp_const_smul huv k
  simp_rw [heq, iteratedDeriv_comp_const_add, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, ← pow_mul]
  rw [intervalIntegral.integral_const_mul, mul_left_comm k, mul_comm m 2]
  congr 1
  simpa only [smul_eq_mul] using
    intervalIntegral.smul_integral_comp_add_mul (f := fun t ↦ ‖iteratedDeriv m u t‖ ^ 2)
      (a := b) (b := c) k a

end TauCeti
