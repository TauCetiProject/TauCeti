/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.MaxPool.Derivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Worked example: max pooling has no derivative at a tie

The derivative of `TauCeti.maxPool` in `TauCeti.hasFDerivAt_maxPool` needs a unique maximizer in
each nonempty window. Without it the pool need not be differentiable: for one window containing
both positions of `Fin 2`, the pool along `t ↦ (t, 0)` is `max t 0`, which has slopes `1` and
`0` on the two sides of `t = 0`. So max pooling is not differentiable at `x = (0, 0)`, whichever
maximizer a tie-breaking rule picks, and `TauCeti.ae_hasFDerivAt_maxPool` cannot be strengthened to
every `x`.
-/

public section

open Finset

namespace TauCeti.MaxPoolExamples

/-- A single window containing both positions of `Fin 2`. -/
def window : Unit → Finset (Fin 2) := fun _ => univ

/-- Along the first coordinate axis, the pool of the window `{0, 1}` is `max t 0`. -/
theorem maxPool_window_smul_single (t : ℝ) :
    maxPool window (t • Pi.single 0 1) () = max t 0 := by
  have h1 : (t • Pi.single 0 1 : Fin 2 → ℝ) 1 = 0 := by simp
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
    refine (maxPool_eq_of_forall_le (S := window) (i := 0) (mem_univ _) fun j _ => ?_).trans ?_
    · fin_cases j <;> simp [ht]
    · simp
  · rw [max_eq_right ht]
    refine (maxPool_eq_of_forall_le (S := window) (i := 1) (mem_univ _) fun j _ => ?_).trans h1
    fin_cases j <;> simp [ht]

/-- **Max pooling is not differentiable at a tie.** -/
theorem not_differentiableAt_maxPool_window : ¬DifferentiableAt ℝ (maxPool window) 0 := by
  intro h
  -- Restricting to the line `t ↦ t • e₀` and to the single output gives `t ↦ max t 0`.
  have hline : DifferentiableAt ℝ (fun t : ℝ => maxPool window (t • Pi.single 0 1) ()) 0 := by
    have hg : DifferentiableAt ℝ (fun t : ℝ => t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 :=
      differentiableAt_id.smul_const _
    have hh : DifferentiableAt ℝ (maxPool window) ((0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
      rwa [zero_smul]
    exact differentiableAt_pi.1 (hh.comp 0 hg) ()
  simp only [maxPool_window_smul_single] at hline
  -- `|t| = 2 * max t 0 - t` would then be differentiable at `0`.
  refine not_differentiableAt_abs_zero ?_
  have habs : (fun t : ℝ => 2 * max t 0 - t) = abs := by
    ext t
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]
      ring
    · rw [max_eq_right ht, abs_of_nonpos ht]
      ring
  exact habs ▸ (hline.const_mul 2).sub differentiableAt_id

end TauCeti.MaxPoolExamples
