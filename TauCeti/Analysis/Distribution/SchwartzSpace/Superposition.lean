/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Superpositions of Schwartz functions

Let `H : Z → 𝓢(E, F)` be a family of Schwartz functions indexed by a measure space `(Z, μ)`, such
that every derivative `D^n (H z) x` is measurable in `z` and every Schwartz seminorm
`p_{k,n}(H z)` is dominated by an integrable function of `z`. Then the superposition
`Φ x = ∫ z, H z x ∂μ` is a Schwartz function, and `p_{k,n}(Φ) ≤ ∫ g` for every integrable `g` with
`p_{k,n}(H z) ≤ g z` for almost every `z`
(`SchwartzMap.exists_apply_eq_integral_and_seminorm_le`). Indeed, the derivatives of `Φ` are the
integrals of the derivatives of the `H z`, by differentiation under the integral sign at every
order (`hasFTaylorSeriesUpToOn_integral_of_le_bound`), and the weighted bounds
`‖x‖ ^ k ‖D^n (H z) x‖ ≤ p_{k,n}(H z)` pass through the integral.

The Schwartz space is not normed, so `Φ` is not a Bochner integral in `𝓢(E, F)`; it is built
pointwise. A typical family is `H z = w z • G z`, for a family `G` whose seminorms grow at most
polynomially in `z` and a weight `w` whose moments `∫ (1 + ‖z‖) ^ N ‖w z‖ ∂μ` are all finite.

## Main results

* `SchwartzMap.exists_apply_eq_integral_and_seminorm_le`: the superposition of a family of
  Schwartz functions dominated in every seminorm is a Schwartz function, with the seminorm bounds.

## References

* Differentiation under the integral sign at every order is Mathlib's
  `hasFTaylorSeriesUpToOn_integral_of_le_bound`, in `Mathlib.Analysis.Calculus.ParametricIntegral`.
-/

public section

open MeasureTheory
open scoped SchwartzMap

namespace SchwartzMap

variable {Z E F 𝕜 : Type*} [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedField 𝕜] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

/-- **Superpositions of Schwartz functions.** Let `H : Z → 𝓢(E, F)` be a family of Schwartz
functions whose derivatives `D^n (H z) x` are measurable in `z`, and such that for all `k`, `n`
some integrable function dominates `p_{k,n}(H z)` almost everywhere. Then
`x ↦ ∫ z, H z x ∂μ` is a Schwartz function `Φ`, and `p_{k,n}(Φ) ≤ ∫ g` for every integrable `g`
that dominates `p_{k,n}(H ·)` almost everywhere. -/
theorem exists_apply_eq_integral_and_seminorm_le {H : Z → 𝓢(E, F)}
    (hmeas : ∀ n x, AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ n (H z) x) μ)
    (hH : ∀ k n, ∃ g : Z → ℝ, Integrable g μ ∧ ∀ᵐ z ∂μ, SchwartzMap.seminorm 𝕜 k n (H z) ≤ g z) :
    ∃ Φ : 𝓢(E, F), (∀ x, Φ x = ∫ z, H z x ∂μ) ∧ ∀ (k n : ℕ) (g : Z → ℝ), Integrable g μ →
      (∀ᵐ z ∂μ, SchwartzMap.seminorm 𝕜 k n (H z) ≤ g z) →
        SchwartzMap.seminorm 𝕜 k n Φ ≤ ∫ z, g z ∂μ := by
  choose b hb hHb using hH
  -- Differentiation under the integral sign, with the bounds `p_{0,n}(H z) ≤ b 0 n z`.
  have hT := hasFTaylorSeriesUpToOn_univ_iff.1 (hasFTaylorSeriesUpToOn_integral_of_le_bound
    (p := fun x z n ↦ iteratedFDeriv ℝ n (H z) x) isOpen_univ (fun x _ n _ ↦ hmeas n x)
    ((ae_all_iff.2 (hHb 0)).mono fun z h x _ n _ ↦
      (norm_iteratedFDeriv_le_seminorm 𝕜 (H z) n x).trans (h n))
    (fun n _ ↦ hb 0 n) (.of_forall fun z ↦ hasFTaylorSeriesUpToOn_univ_iff.2
      ((H z).smooth ⊤).ftaylorSeries))
  -- The weighted bound `‖x‖ ^ k ‖D^n (H z) x‖ ≤ p_{k,n}(H z)` passes through the integral.
  have hdecay (k n : ℕ) (g : Z → ℝ) (hg : Integrable g μ)
      (hHg : ∀ᵐ z ∂μ, SchwartzMap.seminorm 𝕜 k n (H z) ≤ g z) (x : E) :
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x ↦ ∫ z, H z x ∂μ) x‖ ≤ ∫ z, g z ∂μ := by
    rw [← hT.eq_iteratedFDeriv (by exact_mod_cast le_top) x]
    calc ‖x‖ ^ k * ‖∫ z, iteratedFDeriv ℝ n (H z) x ∂μ‖
        ≤ ‖x‖ ^ k * ∫ z, ‖iteratedFDeriv ℝ n (H z) x‖ ∂μ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = ∫ z, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (H z) x‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ z, g z ∂μ := integral_mono_of_nonneg (.of_forall fun z ↦ by positivity) hg
          (hHg.mono fun z h ↦ (le_seminorm 𝕜 k n (H z) x).trans h)
  refine ⟨⟨fun x ↦ ∫ z, H z x ∂μ, hT.contDiff, fun k n ↦ ⟨_, hdecay k n _ (hb k n) (hHb k n)⟩⟩,
    fun x ↦ rfl, fun k n g hg hHg ↦ seminorm_le_bound 𝕜 k n _ ?_ (hdecay k n g hg hHg)⟩
  exact integral_nonneg_of_ae (hHg.mono fun z h ↦ (apply_nonneg _ _).trans h)

end SchwartzMap
