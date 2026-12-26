/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Dominated

/-!
# Superpositions of Schwartz functions

Let `H : Z → 𝓢(E, F)` be a family of Schwartz functions indexed by a measure space `(Z, μ)`, such
that every derivative `D^n (H z) x` is measurable in `z` and every Schwartz seminorm
`p_{k,n}(H z)` is dominated by an integrable function of `z`. Then the superposition
`Φ x = ∫ z, H z x ∂μ` is a Schwartz function, and `p_{k,n}(Φ) ≤ ∫ g` for every integrable `g` with
`p_{k,n}(H z) ≤ g z` for almost every `z`
(`SchwartzMap.exists_apply_eq_integral_and_seminorm_le`). Indeed, the derivatives of `Φ` are the
integrals of the derivatives of the `H z`, by differentiation under the integral sign at every
order (`TauCeti.hasFTaylorSeriesUpTo_integral_of_dominated`), and the weighted bounds
`‖x‖ ^ k ‖D^n (H z) x‖ ≤ p_{k,n}(H z)` pass through the integral.

The Schwartz space is not normed, so `Φ` is not a Bochner integral in `𝓢(E, F)`; it is built
pointwise. A typical family is `H z = w z • G z`, for a family `G` whose seminorms grow at most
polynomially in `z` and a weight `w` whose moments `∫ (1 + ‖z‖) ^ N ‖w z‖ ∂μ` are all finite.

Paired with an integrable function `g`, the superposition is computed by Fubini's theorem:
`∫ x, g x • Φ x ∂ν = ∫ z, ∫ x, g x • H z x ∂ν ∂μ` (`SchwartzMap.integral_smul_integral_swap`).

## Main results

* `SchwartzMap.exists_apply_eq_integral_and_seminorm_le`: the superposition of a family of
  Schwartz functions dominated in every seminorm is a Schwartz function, with the seminorm bounds.
* `SchwartzMap.integral_smul_integral_swap`: the pairing of the superposition with an integrable
  function is the superposition of the pairings.

## References

* Differentiation under the integral sign at every order is that of
  `TauCeti.Analysis.Calculus.ParametricIntegral.Dominated`.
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
  have hT := TauCeti.hasFTaylorSeriesUpTo_integral_of_dominated (.of_forall fun z ↦ (H z).smooth ⊤)
    (fun n _ ↦ hmeas n) (fun n _ ↦ hb 0 n) fun n _ ↦
      (hHb 0 n).mono fun z h x ↦ (norm_iteratedFDeriv_le_seminorm 𝕜 (H z) n x).trans h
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

/-- **Pairing a superposition of Schwartz functions.** Let `H : Z → 𝓢(E, F)` be a family of
Schwartz functions, jointly measurable in `(z, x)`, with `p_{0,0}(H z) = sup ‖H z‖` dominated
almost everywhere by an integrable function. For every integrable `g : E → 𝕜`,
`∫ x, g x • (∫ z, H z x ∂μ) ∂ν = ∫ z, ∫ x, g x • H z x ∂ν ∂μ`. -/
theorem integral_smul_integral_swap [SFinite μ] [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    {H : Z → 𝓢(E, F)} (hmeas : AEStronglyMeasurable (fun p : Z × E ↦ H p.1 p.2) (μ.prod ν))
    {b : Z → ℝ} (hb : Integrable b μ) (hHb : ∀ᵐ z ∂μ, SchwartzMap.seminorm 𝕜 0 0 (H z) ≤ b z)
    {g : E → 𝕜} (hg : Integrable g ν) :
    ∫ x, g x • (∫ z, H z x ∂μ) ∂ν = ∫ z, ∫ x, g x • H z x ∂ν ∂μ := by
  -- `‖g x • H z x‖ ≤ b z ‖g x‖`, which is integrable on the product.
  have hint : Integrable (fun p : Z × E ↦ g p.2 • H p.1 p.2) (μ.prod ν) := by
    refine (hb.mul_prod hg.norm).mono' ((hg.aestronglyMeasurable.comp_snd).smul hmeas) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hHb] with p hp
    rw [norm_smul, mul_comm]
    gcongr
    exact (norm_le_seminorm 𝕜 (H p.1) p.2).trans hp
  rw [integral_integral_swap (f := fun z x ↦ g x • H z x) hint]
  simp only [integral_smul]

end SchwartzMap
