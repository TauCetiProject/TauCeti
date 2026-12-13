/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod

/-!
# The harmonic oscillator is Lyapunov stable

The harmonic oscillator `x′ = y`, `y′ = -x` on `ℝ × ℝ` has the origin as an equilibrium. The
energy `V (x, y) = x ^ 2 + y ^ 2` vanishes there, is positive elsewhere, and is constant along the
field: its derivative along it is `2 x y - 2 y x = 0`. Lyapunov's stability theorem
`TauCeti.isLyapunovStable_of_lyapunov` therefore makes the origin Lyapunov stable
(`TauCeti.LyapunovStabilityExample.isLyapunovStable_harmonicOscillator`). This is an instance
where the derivative of `V` along the field vanishes identically rather than being negative away
from the equilibrium; the solutions are rotations about the origin.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, the example on p. 202.
-/

public section

namespace TauCeti.LyapunovStabilityExample

/-- The origin is a Lyapunov stable equilibrium of the harmonic oscillator `x′ = y`, `y′ = -x`. -/
theorem isLyapunovStable_harmonicOscillator :
    IsLyapunovStable (fun p : ℝ × ℝ ↦ (p.2, -p.1)) 0 := by
  refine isLyapunovStable_of_lyapunov (V := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (r := 1)
    (by fun_prop) one_pos (by fun_prop) (by simp) ?_ fun p _ ↦ ?_
  · rintro ⟨a, b⟩ - hne
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : b ≠ 0 := fun hb ↦ hne (by simp [hb])
      positivity
    · positivity
  · have hV : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) _ p :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).fun_add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
    rw [hV.fderiv]
    refine le_of_eq ?_
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.coe_snd', mul_neg]
    ring

end TauCeti.LyapunovStabilityExample
