/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.MaxPool.Deriv
import TauCeti.Examples.Analysis.Matrix.SpectralGradient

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

@[simp]
theorem window_apply (k : Unit) : window k = univ :=
  (rfl)

/-- Along the first coordinate axis, the pool of the window `{0, 1}` is `max t 0`. -/
theorem maxPool_window_smul_single (t : ℝ) :
    maxPool window (t • (Pi.single 0 1 : Fin 2 → ℝ)) () = max t 0 := by
  rw [maxPool_apply_of_nonempty window _ univ_nonempty]
  simp only [window_apply, univ_fin2]
  rw [sup'_insert (H := singleton_nonempty _), sup'_singleton]
  simp

/-- **Max pooling is not differentiable at a tie.** -/
theorem not_differentiableAt_maxPool_window :
    ¬DifferentiableAt ℝ (maxPool window : (Fin 2 → ℝ) → Unit → ℝ) 0 := by
  intro h
  -- Restricting to the line `t ↦ t • e₀` and to the single output gives `t ↦ max t 0`.
  have hline :
      DifferentiableAt ℝ (fun t : ℝ => maxPool window (t • (Pi.single 0 1 : Fin 2 → ℝ)) ()) 0 := by
    have hg : DifferentiableAt ℝ (fun t : ℝ => t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 :=
      differentiableAt_id.smul_const _
    have hh : DifferentiableAt ℝ (maxPool window : (Fin 2 → ℝ) → Unit → ℝ)
        ((0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
      rwa [zero_smul]
    exact differentiableAt_pi.1 (hh.comp 0 hg) ()
  simp only [maxPool_window_smul_single] at hline
  -- `t ↦ 1 + max t 0` would then be differentiable at `0`.
  exact SpectralGradientExamples.not_differentiableAt_one_add_max_zero
    ((differentiableAt_const (1 : ℝ)).add hline)

end TauCeti.MaxPoolExamples
