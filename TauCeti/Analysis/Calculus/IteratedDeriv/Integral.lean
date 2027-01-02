/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Affine changes of time in iterated derivatives and their integrals

Under an affine change of the argument, the `m`th derivative is multiplied by the `m`th power of
the slope (`TauCeti.iteratedDeriv_comp_add_mul`), and the squared integral norm of an iterated
derivative by a power of the slope.
-/

public section

namespace TauCeti

/-- The `m`th derivative of `s ↦ u (a + k * s)` at `t` is `k ^ m` times the `m`th derivative of `u`
at `a + k * t`, with no differentiability assumption on `u`. -/
theorem iteratedDeriv_comp_add_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (m : ℕ) (u : 𝕜 → E) (a k t : 𝕜) :
    iteratedDeriv m (fun s ↦ u (a + k * s)) t = k ^ m • iteratedDeriv m u (a + k * t) := by
  rw [iteratedDeriv_comp_mul_left m k fun s ↦ u (a + s), iteratedDeriv_comp_const_add]

/-- `k` times the oriented integral over `[b, c]` of the squared norm of the `m`th derivative of
`s ↦ u (a + k * s)` equals `k^(2m)` times the oriented integral over `[a + k * b, a + k * c]` of
the squared norm of the `m`th derivative of `u`, with no differentiability assumption on `u`. -/
theorem mul_integral_norm_iteratedDeriv_comp_add_mul_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (u : ℝ → E) (a k b c : ℝ) :
    k * (∫ t in b..c, ‖iteratedDeriv m (fun s ↦ u (a + k * s)) t‖ ^ 2) =
      k ^ (2 * m) * ∫ t in (a + k * b)..(a + k * c), ‖iteratedDeriv m u t‖ ^ 2 := by
  simp_rw [iteratedDeriv_comp_add_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]
  rw [intervalIntegral.integral_const_mul, mul_left_comm k, mul_comm m 2]
  congr 1
  simpa only [smul_eq_mul] using
    intervalIntegral.smul_integral_comp_add_mul (f := fun t ↦ ‖iteratedDeriv m u t‖ ^ 2)
      (a := b) (b := c) k a

end TauCeti
