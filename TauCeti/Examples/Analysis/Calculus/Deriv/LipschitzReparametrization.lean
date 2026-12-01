/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.LipschitzReparametrization
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Checks for changes of parameter

The cube `s ↦ s³` is a strictly increasing homeomorphism of the line, but not an admissible
change of parameter for curves with nonzero velocity: it has derivative `0` at `0`, so every
curve differentiable at `0` acquires velocity `0` there after reparametrizing by it
(`hasDerivAt_comp_cube_zero`). Accordingly its inverse is not Lipschitz near `0`: no bound
`|a| ≤ K |a³|` holds for all small `a ≠ 0` (`not_exists_abs_le_mul_abs_pow_three`), so the cube is
not locally bi-Lipschitz there.
-/

public section

namespace TauCeti.Examples

/-- Reparametrizing a curve differentiable at `0` by the cube gives velocity `0` at `0`. -/
theorem hasDerivAt_comp_cube_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → F} (hγ : DifferentiableAt ℝ γ 0) :
    HasDerivAt (γ ∘ fun s : ℝ ↦ s ^ 3) 0 0 := by
  have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  have := hγ.hasDerivAt.scomp_of_eq (0 : ℝ) hc (by simp)
  simpa using this

/-- The inverse of the cube is not Lipschitz near `0`: there is no `K` with `|a| ≤ K |a|³` for all
`0 < |a| < 1`. -/
theorem not_exists_abs_le_mul_abs_pow_three :
    ¬∃ K : ℝ, ∀ a : ℝ, 0 < |a| → |a| < 1 → |a| ≤ K * |a| ^ 3 := by
  rintro ⟨K, hK⟩
  set a : ℝ := 1 / (2 * (|K| + 1))
  have hK1 : 0 < |K| + 1 := by positivity
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [abs_nonneg K]
  have h := hK a (by rwa [abs_of_pos ha]) (by rwa [abs_of_pos ha])
  rw [abs_of_pos ha] at h
  have h1 : 1 ≤ K * a ^ 2 := by
    have : a * 1 ≤ a * (K * a ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this ha
  have h2 : K * a ^ 2 < 1 := by
    have hKa : K * a ^ 2 ≤ |K| * a ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    have : |K| * a ^ 2 < 1 := by
      simp only [a, div_pow, one_pow, mul_one_div]
      rw [div_lt_one (by positivity)]
      nlinarith [abs_nonneg K]
    linarith
  linarith

end TauCeti.Examples
