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
import Mathlib.Tactic.NormNum

/-!
# Biharmonic stream functions in an angle at `λ = 1`

At `λ = 1` the biharmonic functions in an angle are
`r² F(θ)` with `F(θ) = c₀ cos 2θ + c₁ sin 2θ + c₂ + c₃ θ`. The four boundary conditions
`F(0) = F′(0) = F(ω) = F′(ω) = 0` have a nonzero solution `c` if and only if
`sin ω (sin ω - ω cos ω) = 0`. Eliminating `c₂ = -c₀` and `c₃ = -2c₁` leaves a two-by-two
system for `c₀` and `c₁` with determinant
`(cos 2ω - 1)² + (sin 2ω - 2ω) sin 2ω = 4 sin ω (sin ω - ω cos ω)`.

## References

* H. K. Moffatt, *Viscous and resistive eddies near a sharp corner*, J. Fluid Mech. 18 (1964),
  1–18.
-/

public section

namespace TauCeti.PDE

private theorem stokes_streamFunction_one_det_eq (ω : ℝ) :
    (Real.cos (2 * ω) - 1) ^ 2 + (Real.sin (2 * ω) - 2 * ω) * Real.sin (2 * ω) =
      4 * (Real.sin ω * (Real.sin ω - ω * Real.cos ω)) := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hsc : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
  linear_combination 4 * (Real.cos ω ^ 2 - 1) * hsc

private theorem stokes_streamFunction_one_forward (ω : ℝ) {c : Fin 4 → ℝ}
    (hcne : c ≠ 0) (h0 : c 0 + c 2 = 0) (h1 : 2 * c 1 + c 3 = 0)
    (h2 : c 0 * Real.cos (2 * ω) + c 1 * Real.sin (2 * ω) + c 2 + c 3 * ω = 0)
    (h3 : -2 * c 0 * Real.sin (2 * ω) + 2 * c 1 * Real.cos (2 * ω) + c 3 = 0) :
    Real.sin ω * (Real.sin ω - ω * Real.cos ω) = 0 := by
  set A : ℝ := Real.cos (2 * ω) - 1 with hAdef
  set B : ℝ := Real.sin (2 * ω) - 2 * ω with hBdef
  have hdet_eq : A ^ 2 + B * Real.sin (2 * ω) =
      4 * (Real.sin ω * (Real.sin ω - ω * Real.cos ω)) := by
    simpa [hAdef, hBdef] using stokes_streamFunction_one_det_eq ω
  have hc2 : c 2 = -c 0 := by linarith
  have hc3 : c 3 = -2 * c 1 := by linarith
  have hEqA : A * c 0 + B * c 1 = 0 := by
    rw [hc2, hc3] at h2
    rw [hAdef, hBdef]
    linear_combination h2
  have hEqB : -Real.sin (2 * ω) * c 0 + A * c 1 = 0 := by
    rw [hc3] at h3
    rw [hAdef]
    linear_combination (1 / 2) * h3
  have hD : A ^ 2 + B * Real.sin (2 * ω) = 0 := by
    by_cases hc0 : c 0 = 0
    · have hc1 : c 1 ≠ 0 := by
        intro hc1
        have hc2' : c 2 = 0 := by simpa [hc0] using hc2
        have hc3' : c 3 = 0 := by simpa [hc1] using hc3
        apply hcne
        funext i
        fin_cases i <;> simp [hc0, hc1, hc2', hc3']
      have hB0 : B = 0 := by
        have : B * c 1 = 0 := by simpa [hc0] using hEqA
        exact (mul_eq_zero.mp this).resolve_right hc1
      have hA0 : A = 0 := by
        have : A * c 1 = 0 := by simpa [hc0] using hEqB
        exact (mul_eq_zero.mp this).resolve_right hc1
      rw [hA0, hB0]
      simp
    · have hdet0 : (A ^ 2 + B * Real.sin (2 * ω)) * c 0 = 0 := by
        linear_combination A * hEqA - B * hEqB
      exact (mul_eq_zero.mp hdet0).resolve_right hc0
  have h4 : 4 * (Real.sin ω * (Real.sin ω - ω * Real.cos ω)) = 0 := by
    linarith [hdet_eq, hD]
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

private theorem stokes_streamFunction_one_backward (ω : ℝ)
    (hzero : Real.sin ω * (Real.sin ω - ω * Real.cos ω) = 0) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ c 0 + c 2 = 0 ∧ 2 * c 1 + c 3 = 0 ∧
      c 0 * Real.cos (2 * ω) + c 1 * Real.sin (2 * ω) + c 2 + c 3 * ω = 0 ∧
      -2 * c 0 * Real.sin (2 * ω) + 2 * c 1 * Real.cos (2 * ω) + c 3 = 0 := by
  set A : ℝ := Real.cos (2 * ω) - 1 with hAdef
  set B : ℝ := Real.sin (2 * ω) - 2 * ω with hBdef
  have hdet_eq : A ^ 2 + B * Real.sin (2 * ω) =
      4 * (Real.sin ω * (Real.sin ω - ω * Real.cos ω)) := by
    simpa [hAdef, hBdef] using stokes_streamFunction_one_det_eq ω
  have hD : A ^ 2 + B * Real.sin (2 * ω) = 0 := by
    rw [hdet_eq, hzero, mul_zero]
  by_cases hAB : A = 0 ∧ B = 0
  · have hcos : Real.cos (2 * ω) = 1 := by
      have hA0 := hAB.1
      rw [hAdef] at hA0
      linarith
    have hsin : Real.sin (2 * ω) = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * ω)
      have hsq : Real.sin (2 * ω) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq
    refine ⟨![1, 0, -1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro hc
      have h10 : (1 : ℝ) = 0 := by simpa using congrFun hc 0
      norm_num at h10
    · simp
    · simp
    · simp [hcos]
    · simp [hsin]
  · refine ⟨![B, -A, -B, 2 * A], ?_, ?_, ?_, ?_, ?_⟩
    · intro hc
      by_cases hB0 : B = 0
      · have hAne : A ≠ 0 := fun hA0 => hAB ⟨hA0, hB0⟩
        have hnegA0 : -A = 0 := by simpa using congrFun hc 1
        exact hAne (neg_eq_zero.mp hnegA0)
      · have hB0' : B = 0 := by simpa using congrFun hc 0
        exact hB0 hB0'
    · simp
    · simp
    · simp [A, B]
      ring
    · simp [A, B]
      linear_combination -2 * hD

/-- At `λ = 1`, the four boundary conditions of a biharmonic function `r² F(θ)` in an angle of
opening `ω` have a nonzero solution if and only if
`sin ω (sin ω - ω cos ω) = 0`. -/
theorem stokes_streamFunction_one_iff {ω : ℝ} :
    (∃ c : Fin 4 → ℝ, c ≠ 0 ∧ c 0 + c 2 = 0 ∧ 2 * c 1 + c 3 = 0 ∧
        c 0 * Real.cos (2 * ω) + c 1 * Real.sin (2 * ω) + c 2 + c 3 * ω = 0 ∧
        -2 * c 0 * Real.sin (2 * ω) + 2 * c 1 * Real.cos (2 * ω) + c 3 = 0) ↔
      Real.sin ω * (Real.sin ω - ω * Real.cos ω) = 0 := by
  constructor
  · rintro ⟨c, hcne, h0, h1, h2, h3⟩
    exact stokes_streamFunction_one_forward ω hcne h0 h1 h2 h3
  · exact stokes_streamFunction_one_backward ω

end TauCeti.PDE
