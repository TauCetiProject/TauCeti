/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Reachability on harmonic oscillator energy levels

`TauCeti.exists_ge_oscillatorEvolution_eq` shows that every forward tail of an orbit
covers its whole energy level, including the singleton level at zero.
-/

public section

namespace TauCeti

/-- A harmonic oscillator visits every point of its energy level after any prescribed time.
The angle of the initial point fixes the time shift of the standard circular orbit. -/
theorem exists_ge_oscillatorEvolution_eq {p q : ℝ × ℝ}
    (h : q.1 ^ 2 + q.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2) (T : ℝ) :
    ∃ t ≥ T, oscillatorEvolution t p = q := by
  have phase (z : ℝ × ℝ) (a : ℝ) :
      ∃ s ≥ a, oscillatorEvolution s (Real.sqrt (z.1 ^ 2 + z.2 ^ 2), 0) = z := by
    obtain ⟨s, hs, hc, hsin⟩ :=
      Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq a z.1 (-z.2)
    rw [neg_sq] at hc hsin
    refine ⟨s, hs.1, ?_⟩
    simp [oscillatorEvolution_apply, mul_comm (Real.cos s), mul_comm (Real.sin s), hc, hsin]
  obtain ⟨s, -, hs⟩ := phase p 0
  obtain ⟨u, hu, hq⟩ := phase q (T + s)
  rw [h] at hq
  refine ⟨u - s, le_sub_iff_add_le.mpr hu, ?_⟩
  rw [← hs, ← oscillatorEvolution_add, sub_add_cancel]
  exact hq

end TauCeti
