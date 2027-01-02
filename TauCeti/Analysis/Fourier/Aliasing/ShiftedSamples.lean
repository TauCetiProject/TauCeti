/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Periodic
import Mathlib.Tactic.Ring

/-!
# Errors in demodulated samples

Multiplying a sample at a complex argument by the real-frequency demodulation factor
scales its error by an exponential depending on the height of the argument.
-/

public section

open Complex Real

namespace TauCeti

/-- Demodulation at `τ` with frequency `α` and width `w` transports a sample error by
`exp (2 * π * α * τ.im / w)`. In particular, the height contributes to the error factor. -/
theorem norm_demodulated_sample_sub_le (w α : ℝ) (τ a b : ℂ) {ε : ℝ}
    (h : ‖a - b‖ ≤ ε) :
    ‖Function.Periodic.qParam w (-(α : ℂ) * τ) * a -
      Function.Periodic.qParam w (-(α : ℂ) * τ) * b‖ ≤
        Real.exp (2 * π * α * τ.im / w) * ε := by
  have hn : ‖Function.Periodic.qParam w (-(α : ℂ) * τ)‖ =
      Real.exp (2 * π * α * τ.im / w) := by
    rw [Function.Periodic.norm_qParam]
    congr 1
    simp [Complex.mul_im]
    <;> ring
  rw [← mul_sub, norm_mul, hn]
  exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

end TauCeti
