/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Bound
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic

/-!
# Logarithmic derivatives of completed Dirichlet L-functions

The archimedean factor of a Dirichlet character `χ` has the logarithmic derivative of `Γℝ` at
`s + a`, where `a` is `0` for even and `1` for odd characters; off its poles this is
`ψ((s + a)/2)/2 − ½ log π`. On each compact subset of the positive half-plane these logarithmic
derivatives are bounded by one constant for all characters of all moduli, and on the real interval
`[1, 2]` their norm is bounded explicitly by `TauCeti.gammaLogDerivBound`.

Away from the poles of the completed function and the zeros of `L(χ, ·)`, the logarithmic
derivative of Mathlib's completed function `Λ(χ, s)` is the sum of those of the archimedean
factor and of `L(χ, s)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapters 12 and 14.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I* (2006), §10.2.
-/

public section

open Complex Filter Topology

namespace DirichletCharacter

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- The archimedean factor of an even character has the real-place logarithmic derivative. -/
theorem Even.logDeriv_gammaFactor {χ : DirichletCharacter ℂ N} (he : χ.Even) (s : ℂ) :
    logDeriv χ.gammaFactor s = logDeriv Gammaℝ s := by
  rw [show χ.gammaFactor = Gammaℝ from funext he.gammaFactor_def]

/-- The archimedean factor of an odd character has the shifted real-place logarithmic
derivative. -/
theorem Odd.logDeriv_gammaFactor {χ : DirichletCharacter ℂ N} (ho : χ.Odd) (s : ℂ) :
    logDeriv χ.gammaFactor s = logDeriv Gammaℝ (s + 1) := by
  rw [show χ.gammaFactor = fun z ↦ Gammaℝ (z + 1) from funext ho.gammaFactor_def,
    logDeriv_apply, logDeriv_apply, deriv_comp_add_const]

open scoped Classical in
/-- The logarithmic derivative of the archimedean factor is that of `Γℝ` at the parity shift. -/
theorem logDeriv_gammaFactor (s : ℂ) :
    logDeriv χ.gammaFactor s = logDeriv Gammaℝ (s + if χ.Even then 0 else 1) := by
  rcases χ.even_or_odd with he | ho
  · rw [he.logDeriv_gammaFactor, ite_eq_left he, add_zero]
  · rw [ho.logDeriv_gammaFactor, ite_eq_right ho.not_even]

open scoped Classical in
/-- Off its poles, the logarithmic derivative of the archimedean factor is a digamma value. -/
theorem logDeriv_gammaFactor_eq_digamma {s : ℂ} (hs : χ.gammaFactor s ≠ 0) :
    logDeriv χ.gammaFactor s =
      digamma ((s + if χ.Even then 0 else 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
  rw [χ.logDeriv_gammaFactor]
  refine logDeriv_Gammaℝ fun n hn ↦ hs ?_
  rcases χ.even_or_odd with he | ho
  · rw [ite_eq_left he, add_zero] at hn
    exact (gammaFactor_eq_zero_iff_of_even he).mpr ⟨n, hn⟩
  · rw [ite_eq_right ho.not_even] at hn
    exact (gammaFactor_eq_zero_iff_of_odd ho).mpr ⟨n, hn⟩

open scoped Classical in
/-- The distance from zero to the first strictly negative pole of the archimedean factor:
`2` for an even character and `1` for an odd character. -/
noncomputable def gammaPoleOffset : ℝ := if χ.Even then 2 else 1

/-- The first strictly negative gamma pole of an even character is at `-2`. -/
theorem gammaPoleOffset_of_even (he : χ.Even) : χ.gammaPoleOffset = 2 := by
  simp [gammaPoleOffset, he]

/-- The first strictly negative gamma pole of an odd character is at `-1`. -/
theorem gammaPoleOffset_of_odd (ho : χ.Odd) : χ.gammaPoleOffset = 1 := by
  simp [gammaPoleOffset, ho.not_even]

/-- The offset to the first strictly negative gamma pole is positive. -/
theorem gammaPoleOffset_pos : 0 < χ.gammaPoleOffset := by
  rcases χ.even_or_odd with he | ho
  · rw [χ.gammaPoleOffset_of_even he]; norm_num
  · rw [χ.gammaPoleOffset_of_odd ho]; exact zero_lt_one

/-- Away from the poles, shifting the real gamma factor by the first negative pole's offset
`a` puts the contribution of the possible pole at the origin into `(a - 1) / s`. -/
theorem logDeriv_gammaFactor_eq_logDeriv_Gammaℝ_add_sub_div {s : ℂ} (hs : χ.gammaFactor s ≠ 0) :
    logDeriv χ.gammaFactor s = logDeriv Gammaℝ (s + χ.gammaPoleOffset) -
      ((χ.gammaPoleOffset : ℂ) - 1) / s := by
  rcases χ.even_or_odd with he | ho
  · rw [χ.gammaPoleOffset_of_even he, he.logDeriv_gammaFactor, ofReal_ofNat,
      logDeriv_Gammaℝ_add_two (he.gammaFactor_def s ▸ hs)]
    ring
  · simp [χ.gammaPoleOffset_of_odd ho, ho.logDeriv_gammaFactor]

/-- On every compact subset of the positive half-plane, the logarithmic derivatives of the
archimedean factors of all Dirichlet characters are bounded by one constant. -/
theorem exists_norm_logDeriv_gammaFactor_le (K : Set ℂ) (hK : IsCompact K)
    (hKre : K ⊆ {s : ℂ | 0 < s.re}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (χ : DirichletCharacter ℂ N), ∀ s ∈ K,
      ‖logDeriv χ.gammaFactor s‖ ≤ C := by
  have hK' : IsCompact (K ∪ (· + 1) '' K) := hK.union (hK.image (by fun_prop))
  obtain ⟨C, hC0, hC⟩ := exists_norm_logDeriv_Gammaℝ_le _ hK' <| by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hKre hz
    · have := (hKre hw).out
      simp only [Set.mem_ofPred_eq, add_re, one_re]
      linarith
  refine ⟨C, hC0, fun χ s hs ↦ ?_⟩
  rcases χ.even_or_odd with he | ho
  · rw [he.logDeriv_gammaFactor]
    exact hC s (.inl hs)
  · rw [ho.logDeriv_gammaFactor]
    exact hC (s + 1) (.inr ⟨s, hs, rfl⟩)

/-- For `σ ∈ [1, 2]`, the logarithmic derivative of the archimedean factor of any Dirichlet
character has norm at most `TauCeti.gammaLogDerivBound`. -/
theorem norm_logDeriv_gammaFactor_ofReal_le {σ : ℝ} (hσ : σ ∈ Set.Icc 1 2) :
    ‖logDeriv χ.gammaFactor σ‖ ≤ TauCeti.gammaLogDerivBound := by
  rcases χ.even_or_odd with he | ho
  · rw [he.logDeriv_gammaFactor]
    exact norm_logDeriv_Gammaℝ_ofReal_le ⟨hσ.1, by linarith [hσ.2]⟩
  · rw [ho.logDeriv_gammaFactor, ← ofReal_one, ← ofReal_add]
    exact norm_logDeriv_Gammaℝ_ofReal_le ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

variable [NeZero N]

/-- Away from the exceptional point `s = 0` at level one, a nonzero L-value implies that
both the completed L-value and the archimedean factor are nonzero. -/
theorem completedLFunction_ne_zero_and_gammaFactor_ne_zero {s : ℂ} (hs₀ : s ≠ 0 ∨ N ≠ 1)
    (hL : χ.LFunction s ≠ 0) : χ.completedLFunction s ≠ 0 ∧ χ.gammaFactor s ≠ 0 := by
  rwa [χ.LFunction_eq_completed_div_gammaFactor s hs₀, div_ne_zero_iff] at hL

/-- Away from the poles of the completed function and the zeros of `L(χ, ·)`, its logarithmic
derivative splits into its archimedean and ordinary L-function parts. -/
theorem logDeriv_completedLFunction {s : ℂ} (hs₀ : s ≠ 0 ∨ N ≠ 1) (hs₁ : s ≠ 1 ∨ χ ≠ 1)
    (hL : χ.LFunction s ≠ 0) :
    logDeriv χ.completedLFunction s = logDeriv χ.gammaFactor s + logDeriv χ.LFunction s := by
  obtain ⟨hΛ, hΓ⟩ := χ.completedLFunction_ne_zero_and_gammaFactor_ne_zero hs₀ hL
  have he : χ.LFunction =ᶠ[𝓝 s] χ.completedLFunction / χ.gammaFactor := by
    rcases hs₀ with hs₀ | hN
    · filter_upwards [eventually_ne_nhds hs₀] with z hz
      exact χ.LFunction_eq_completed_div_gammaFactor z (.inl hz)
    · exact Eventually.of_forall fun z ↦ χ.LFunction_eq_completed_div_gammaFactor z (.inr hN)
  have hdΓ : DifferentiableAt ℂ χ.gammaFactor s := by
    simpa only [Pi.inv_def, inv_inv] using
      (χ.differentiable_inv_gammaFactor s).inv (inv_ne_zero hΓ)
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_div s hΛ hΓ (χ.differentiableAt_completedLFunction s hs₀ hs₁) hdΓ]
  ring

end DirichletCharacter
