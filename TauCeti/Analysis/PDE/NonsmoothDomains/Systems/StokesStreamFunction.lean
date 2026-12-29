/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Biharmonic stream functions in an angle at `λ = 0`

At `λ = 0` the biharmonic functions in an angle are
`r F(θ)` with `F(θ) = c₀ cos θ + c₁ sin θ + c₂ θ cos θ + c₃ θ sin θ`. The four boundary
conditions `F(0) = F′(0) = F(ω) = F′(ω) = 0` for `ω > 0` force all four coefficients to vanish.
The proof reduces the four conditions to the two-by-two homogeneous system for `c₁` and `c₃`
whose determinant is `sin² ω - ω²`, which is nonzero by `Real.sin_sq_lt_sq`.

## References

* H. K. Moffatt, *Viscous and resistive eddies near a sharp corner*, J. Fluid Mech. 18 (1964),
  1–18.
-/

public section

namespace TauCeti.PDE

/-- At `λ = 0`, the four boundary conditions of a biharmonic function `r F(θ)` in an angle of
opening `ω > 0` force all coefficients to vanish. -/
theorem stokes_streamFunction_zero_eq_zero {ω : ℝ} (hω : 0 < ω) {c : Fin 4 → ℝ}
    (h0 : c 0 = 0) (h0' : c 1 + c 2 = 0)
    (h1 : c 0 * Real.cos ω + c 1 * Real.sin ω + c 2 * ω * Real.cos ω + c 3 * ω * Real.sin ω = 0)
    (h1' : -c 0 * Real.sin ω + c 1 * Real.cos ω + c 2 * (Real.cos ω - ω * Real.sin ω) +
      c 3 * (Real.sin ω + ω * Real.cos ω) = 0) : c = 0 := by
  have hc2 : c 2 = -c 1 := by linarith
  have hA : c 1 * (Real.sin ω - ω * Real.cos ω) + c 3 * (ω * Real.sin ω) = 0 := by
    rw [h0, hc2] at h1
    linear_combination h1
  have hB : c 1 * (ω * Real.sin ω) + c 3 * (Real.sin ω + ω * Real.cos ω) = 0 := by
    rw [h0, hc2] at h1'
    linear_combination h1'
  have hdet : Real.sin ω ^ 2 - ω ^ 2 ≠ 0 := by
    have hlt : Real.sin ω ^ 2 < ω ^ 2 := Real.sin_sq_lt_sq hω.ne'
    linarith
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * (Real.sin ω ^ 2 - ω ^ 2) = 0 := by
      linear_combination (Real.sin ω + ω * Real.cos ω) * hA -
        (ω * Real.sin ω) * hB + c 1 * ω ^ 2 * (Real.sin_sq_add_cos_sq ω)
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hc3 : c 3 = 0 := by
    have hmul : c 3 * (Real.sin ω ^ 2 - ω ^ 2) = 0 := by
      linear_combination (Real.sin ω - ω * Real.cos ω) * hB -
        (ω * Real.sin ω) * hA + c 3 * ω ^ 2 * (Real.sin_sq_add_cos_sq ω)
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  funext i
  fin_cases i <;> simp [h0, hc1, hc2, hc3]

end TauCeti.PDE
