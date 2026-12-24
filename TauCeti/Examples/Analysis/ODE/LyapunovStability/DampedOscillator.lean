/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.ODE.LyapunovStability.AsymptoticStability

/-!
# The damped oscillator is globally asymptotically stable

The damped oscillator `x′ = y`, `y′ = -x - y` on `ℝ × ℝ` has the origin as an equilibrium. The
energy `V (x, y) = x ^ 2 + y ^ 2` vanishes there, is positive elsewhere and tends to infinity at
infinity, and its derivative along the field is `-2 y ^ 2 ≤ 0`. That derivative vanishes on the
whole line `y = 0`, so Lyapunov's asymptotic stability theorem does not apply. But a solution
defined for all real times along which it stays zero has `y = 0` throughout, hence
`x = -y′ - y = 0`: the only such solution is the equilibrium. The Barbashin–Krasovskii theorem
`TauCeti.isGloballyAsymptoticallyStable_of_lyapunov` therefore makes the origin globally
asymptotically stable
(`TauCeti.LyapunovStabilityExample.isGloballyAsymptoticallyStable_dampedOscillator`).

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Example 5.7.11.
-/

public section

open Filter Set

namespace TauCeti.LyapunovStabilityExample

/-- The energy `V (x, y) = x ^ 2 + y ^ 2` dominates the square of the sup norm of `(x, y)`. -/
private theorem sq_norm_le_energy (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg p.2]

/-- The derivative of the energy `V (x, y) = x ^ 2 + y ^ 2` at `p` along the damped oscillator
`x′ = y`, `y′ = -x - y` is `-2 y ^ 2`. -/
private theorem fderiv_energy_dampedOscillator (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p (p.2, -p.1 - p.2) = -2 * p.2 ^ 2 := by
  have hV : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) _ p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).fun_add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  simp [hV.fderiv]
  ring

/-- The origin is a globally asymptotically stable equilibrium of the damped oscillator
`x′ = y`, `y′ = -x - y`. -/
theorem isGloballyAsymptoticallyStable_dampedOscillator :
    IsGloballyAsymptoticallyStable (fun p : ℝ × ℝ ↦ (p.2, -p.1 - p.2)) 0 := by
  refine isGloballyAsymptoticallyStable_of_lyapunov (V := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
    (by fun_prop) (by fun_prop) (by simp) ?_ ?_ (fun p _ ↦ ?_) ?_
  · exact fun p hp ↦ (pow_pos (norm_pos_iff.2 hp) 2).trans_le (sq_norm_le_energy p)
  · exact tendsto_atTop_mono sq_norm_le_energy
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  · rw [fderiv_energy_dampedOscillator]
    nlinarith [sq_nonneg p.2]
  · -- A complete solution keeping the derivative of the energy zero has `y = 0`, hence `x = 0`.
    intro y hmem
    obtain ⟨η, rfl, hη, hZ⟩ := mem_completeOrbitSet_iff.1 hmem
    have hy : ∀ t, (η t).2 = 0 := fun t ↦ by
      have := hZ t
      simp only [mem_ofPred_eq, fderiv_energy_dampedOscillator] at this
      simpa using this
    have hx : ∀ t, (η t).1 = 0 := fun t ↦ by
      have hd := (hη t).snd
      simp only [hy, sub_zero] at hd
      simpa using (hasDerivAt_const t (0 : ℝ)).unique hd
    exact Prod.ext (hx 0) (hy 0)

end TauCeti.LyapunovStabilityExample
