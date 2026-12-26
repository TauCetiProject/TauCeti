/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Bound
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window
import TauCeti.Topology.Algebra.GroupWithZero

/-!
# Safe heights for the completed Riemann zeta function

Contour arguments for the completed Riemann zeta function `Λ = completedRiemannZeta` integrate
`Λ'/Λ` along horizontal segments `[-1, 2] ± iT`, and need heights `T` at which these segments meet
no zero of `Λ` and `Λ'/Λ` stays small. Every window `[T, T + 1]` with `T ≥ 2` contains such a height
`T'`, at which `‖Λ'/Λ(σ ± iT')‖ ≤ C log² (T + 2)` for every `σ ∈ [-1, 2]`.

On `[1/2, 2]` this follows from the safe heights of `ζ'/ζ` (`TauCeti.riemannZeta_safe_height`),
since `Λ'/Λ - ζ'/ζ = Γℝ'/Γℝ` grows only like `log (|Im s| + 2)` there
(`TauCeti.exists_norm_logDeriv_completedRiemannZeta_le`). The functional equation
`Λ'/Λ(1 - s) = -Λ'/Λ(s)` reflects the rest of the segment onto this part.

## Main results

* `TauCeti.exists_norm_logDeriv_completedRiemannZeta_le`: on `a ≤ re s ≤ b` with `0 < a`,
  `‖Λ'/Λ(s)‖ ≤ ‖ζ'/ζ(s)‖ + C log (|Im s| + 2)`.
* `TauCeti.LFunctions.exists_safe_height_norm_logDeriv_completedRiemannZeta_le`: the safe heights.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open Complex Set

namespace TauCeti

/-- On a vertical strip `a ≤ re s ≤ b` with `0 < a`, the logarithmic derivative of the completed
zeta function exceeds that of `ζ` by at most a logarithm of the height. At the pole `1` and at the
zeros of `ζ` the left side is the junk value `0`. -/
theorem exists_norm_logDeriv_completedRiemannZeta_le {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖logDeriv completedRiemannZeta s‖ ≤
        ‖logDeriv riemannZeta s‖ + C * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hΓ⟩ := exists_norm_logDeriv_Gammaℝ_le_log (b := b) ha
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have h₀ : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith [hs.1]
  have hR : 0 ≤ ‖logDeriv riemannZeta s‖ + C * Real.log (|s.im| + 2) :=
    add_nonneg (norm_nonneg _) (mul_nonneg hC.le (Real.log_nonneg (by linarith [abs_nonneg s.im])))
  -- At the pole `1`, `Λ` is not differentiable, so `Λ'/Λ` takes the junk value `0`.
  rcases eq_or_ne s 1 with rfl | h₁
  · have hnc : ¬ContinuousAt completedRiemannZeta 1 :=
      not_continuousAt_of_tendsto_mul_nhdsNE (g := fun s : ℂ ↦ s - 1) (by fun_prop) (sub_self 1)
        one_ne_zero completedRiemannZeta_residue_one
    rwa [logDeriv_eq_zero_of_not_differentiableAt _ _ fun h ↦ hnc h.continuousAt, norm_zero]
  -- At a zero of `ζ` with `0 < re s`, `Λ` vanishes too, so `Λ'/Λ` takes the junk value `0`.
  rcases eq_or_ne (riemannZeta s) 0 with hζ | hζ
  · rw [riemannZeta_def_of_ne_zero h₀, div_eq_zero_iff] at hζ
    rwa [logDeriv_apply, hζ.resolve_right (Gammaℝ_ne_zero_of_re_pos (by linarith [hs.1])),
      div_zero, norm_zero]
  rw [logDeriv_completedRiemannZeta_eq_riemannZeta_add_Gammaℝ h₀ h₁ hζ]
  exact (norm_add_le _ _).trans (by gcongr; exact hΓ s hs)

end TauCeti

namespace TauCeti.LFunctions

/-- **Safe heights, right half.** There is a constant `C` such that every `T ≥ 2` has a height
`T' ∈ [T, T + 1]` at which no zero of `Λ` lies and `‖Λ'/Λ(σ ± iT')‖ ≤ C log² (T + 2)` for every
`σ ∈ [1/2, 2]`. -/
private theorem exists_safe_height_norm_logDeriv_completedRiemannZeta_le_of_half_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ T' ∈ Icc T (T + 1),
      (∀ z ∈ zetaZerosWithinHeight T', |z.im| < T') ∧
      ∀ x ∈ Icc (1 / 2 : ℝ) 2, ∀ ε ∈ ({T', -T'} : Set ℝ),
        ‖logDeriv completedRiemannZeta (x + ε * I)‖ ≤ C * Real.log (T + 2) ^ 2 := by
  obtain ⟨Cζ, hCζ⟩ := riemannZeta_safe_height
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_logDeriv_completedRiemannZeta_le (a := 1 / 2) (b := 2)
    one_half_pos
  refine ⟨|Cζ| + 2 * CΓ, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hsafe⟩ := hCζ T hT
  have hsafe' (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 2) (ε : ℝ) (hε : ε ∈ ({T', -T'} : Set ℝ)) :
      riemannZeta (x + ε * I) ≠ 0 ∧
        ‖deriv riemannZeta (x + ε * I) / riemannZeta (x + ε * I)‖ ≤
          Cζ * Real.log (T + 2) ^ 2 := by
    refine hsafe x hx.1 hx.2 _ ?_
    rcases (show ε = T' ∨ ε = -T' by simpa using hε) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.2 (by push_cast; ring))
  refine ⟨T', hT', fun z hz ↦ ?_, fun x hx ε hε ↦ ?_⟩
  · -- No zero lies on the horizontal segments.
    obtain ⟨hm, hle⟩ := mem_zetaZerosWithinHeight.1 hz
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    have hε : z.im ∈ ({T', -T'} : Set ℝ) := (abs_eq (by linarith [hT'.1])).1 heq
    have hζ := (hsafe' z.re ⟨by linarith, by linarith⟩ z.im hε).1
    rw [re_add_im] at hζ
    exact hζ (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.1 hm).1
  obtain ⟨-, hζb⟩ := hsafe' x ⟨by linarith [hx.1], hx.2⟩ ε hε
  have him : ((x : ℂ) + ε * I).im = ε := by simp
  have habs : |ε| = T' := by
    rcases (show ε = T' ∨ ε = -T' by simpa using hε) with h | h <;>
      simp [h, abs_of_nonneg (by linarith [hT'.1] : (0 : ℝ) ≤ T')]
  have hL : 1 ≤ Real.log (T + 2) := (Real.one_lt_log_of_three_le (by linarith)).le
  have hlog : Real.log (|ε| + 2) ≤ 2 * Real.log (T + 2) :=
    Real.log_add_two_le_two_mul_log_add_two (by linarith) (abs_nonneg ε)
      (by rw [habs]; linarith [hT'.2])
  have hb := hΓ ((x : ℂ) + ε * I) (by simpa using hx)
  rw [him] at hb
  rw [← logDeriv_apply] at hζb
  have hLL : Real.log (T + 2) ≤ Real.log (T + 2) ^ 2 := by nlinarith
  nlinarith [hζb.trans (mul_le_mul_of_nonneg_right (le_abs_self Cζ) (by positivity)),
    mul_le_mul_of_nonneg_left hlog hCΓ.le, mul_le_mul_of_nonneg_left hLL hCΓ.le]

/-- **Safe heights for the completed zeta function.** There is a constant `C` such that every
`T ≥ 2` has a height `T' ∈ [T, T + 1]` at which no zero of `Λ` lies and
`‖Λ'/Λ(σ ± iT')‖ ≤ C log² (T + 2)` for every `σ ∈ [-1, 2]`. -/
theorem exists_safe_height_norm_logDeriv_completedRiemannZeta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ T' ∈ Icc T (T + 1),
      (∀ z ∈ zetaZerosWithinHeight T', |z.im| < T') ∧
      ∀ x ∈ Icc (-1 : ℝ) 2, ∀ ε ∈ ({T', -T'} : Set ℝ),
        ‖logDeriv completedRiemannZeta (x + ε * I)‖ ≤ C * Real.log (T + 2) ^ 2 := by
  obtain ⟨C, hC, hright⟩ := exists_safe_height_norm_logDeriv_completedRiemannZeta_le_of_half_le
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hclear, hb⟩ := hright T hT
  refine ⟨T', hT', hclear, fun x hx ε hε ↦ ?_⟩
  rcases le_or_gt (1 / 2) x with hx' | hx'
  · exact hb x ⟨hx', hx.2⟩ ε hε
  -- To the left of the critical line, reflect by the functional equation.
  have h := logDeriv_completedRiemannZeta_one_sub (x + ε * I)
  have harg : (1 : ℂ) - (x + ε * I) = ((1 - x : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg] at h
  have hε' : -ε ∈ ({T', -T'} : Set ℝ) := by
    rcases (show ε = T' ∨ ε = -T' by simpa using hε) with h | h <;> simp [h]
  rw [← norm_neg, ← h]
  exact hb (1 - x) ⟨by linarith, by linarith [hx.1]⟩ (-ε) hε'

end TauCeti.LFunctions
