/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.ODE.LyapunovStability.Chetaev
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod

/-!
# Stable and unstable equilibria from Lyapunov and Chetaev functions

The harmonic oscillator `x′ = y`, `y′ = -x` on `ℝ × ℝ` has the origin as an equilibrium. The
energy `V (x, y) = x ^ 2 + y ^ 2` vanishes there, is positive elsewhere, and is constant along the
field: its derivative along it is `2 x y - 2 y x = 0`
(`TauCeti.LyapunovStabilityExample.fderiv_energy_harmonicOscillator`). Lyapunov's stability theorem
`TauCeti.isLyapunovStable_of_lyapunov` therefore makes the origin Lyapunov stable
(`TauCeti.LyapunovStabilityExample.isLyapunovStable_harmonicOscillator`). This is an instance
where the derivative of `V` along the field vanishes identically rather than being negative away
from the equilibrium; the solutions are rotations about the origin.

Chetaev's instability theorem `TauCeti.not_isLyapunovStable_of_chetaev` shows that the origin is
not Lyapunov stable for the scalar field `x′ = x ^ 3`, with `V x = x ^ 2`, whose derivative
`2 x ^ 4` along the field is positive away from `0`
(`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_cube`), and for the saddle `x′ = x`,
`y′ = -y`, with `V (x, y) = x ^ 2 - y ^ 2`, whose derivative `2 x ^ 2 + 2 y ^ 2` along the field
is positive away from the origin (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_saddle`).
The field `x ^ 3` has derivative `0` at the origin, so its instability is invisible to the
linearization.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, the example on p. 202.
-/

public section

namespace TauCeti.LyapunovStabilityExample

/-- The derivative of the energy `x ^ 2 + y ^ 2` along the harmonic oscillator `x′ = y`, `y′ = -x`
vanishes at every point. -/
theorem fderiv_energy_harmonicOscillator (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p (p.2, -p.1) = 0 := by
  have hV : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) _ p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).fun_add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  simp [hV.fderiv]
  ring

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
  · exact (fderiv_energy_harmonicOscillator p).le

open Filter Topology in
/-- The origin is not a Lyapunov stable equilibrium of the scalar field `x′ = x ^ 3`, although
the derivative of the field vanishes there: `V x = x ^ 2` is positive away from `0` and its
derivative `2 x ^ 4` along the field is positive there. -/
theorem not_isLyapunovStable_cube : ¬ IsLyapunovStable (fun x : ℝ ↦ x ^ 3) 0 := by
  refine not_isLyapunovStable_of_chetaev (V := fun x : ℝ ↦ x ^ 2) (r := 1) (by fun_prop) one_pos
    (by fun_prop) ?_ fun x _ hx ↦ ?_
  · exact mem_closure_of_tendsto (f := id) (b := 𝓝[>] 0)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (eventually_mem_nhdsWithin.mono fun x (hx : x ∈ Set.Ioi 0) ↦ (pow_pos hx 2 : 0 < x ^ 2))
  · rw [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]
    have hx' : x ^ 3 * (2 * x) = 2 * (x ^ 2) ^ 2 := by ring
    simpa [hx'] using pow_pos hx 2

open Filter Topology in
/-- The origin is not a Lyapunov stable equilibrium of the saddle `x′ = x`, `y′ = -y`:
`V (x, y) = x ^ 2 - y ^ 2` is positive at the points `(s, 0)`, `s ≠ 0`, and its derivative
`2 x ^ 2 + 2 y ^ 2` along the field is positive wherever `V` is. -/
theorem not_isLyapunovStable_saddle : ¬ IsLyapunovStable (fun p : ℝ × ℝ ↦ (p.1, -p.2)) 0 := by
  refine not_isLyapunovStable_of_chetaev (V := fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) (r := 1)
    (by fun_prop) one_pos (by fun_prop) ?_ fun p _ hp ↦ ?_
  · have hc : Continuous fun s : ℝ ↦ (s, (0 : ℝ)) := by fun_prop
    refine mem_closure_of_tendsto (b := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds
      (hc.tendsto' 0 0 rfl)) (eventually_mem_nhdsWithin.mono fun s (hs : s ∈ Set.Ioi 0) ↦ ?_)
    simpa using pow_pos hs 2
  · have hV : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 - q.2 ^ 2) _ p :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).fun_sub
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
    simp [hV.fderiv]
    nlinarith [sq_nonneg p.2]

end TauCeti.LyapunovStabilityExample
