/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Tempered
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.MeasureTheory.Integral.RieszPotential.Decay
import TauCeti.MeasureTheory.Integral.RieszPotential.Inversion

/-!
# A measure is determined by its Riesz potential

Let `E` be a real inner product space of finite dimension `n` and `0 < α < n`. Two positive measures
whose Riesz potentials `U^μ_α(x) = ∫ ‖x - y‖ ^ (α - n) dμ(y)` agree at almost every point are equal,
as soon as one of them is locally finite and `α`-tempered, that is, as soon as the common potential
is not identically `∞`. Equivalently, a signed measure `μ₁ - μ₂` whose potential vanishes almost
everywhere is zero.

A Schwartz function `f` is the potential of a density `ψ` of order `(1 + ‖y‖) ^ (-(n + α))`
(`TauCeti.exists_rieszPotential_eq`). By reciprocity,

`∫ f dμ = ∫ U^μ_α(y) ψ(y) dy`,

which depends only on the values of `U^μ_α` almost everywhere, and smooth functions of compact
support determine a measure.

The hypotheses are needed. For `α = n` the potential is the constant `μ(E)`. For `α ≤ 0` every
measure with a positive continuous density has potential `∞` everywhere when `n ≥ 1`, and so have,
for every `α`, the distinct measures `∞ • λ` and `∞ • λ + δ₀`, where `λ` is Lebesgue measure.

## Main declarations

* `SchwartzMap.exists_integral_eq_integral_rieszPotential_mul`: the integral of a Schwartz function
  against a tempered measure, in terms of the potential of the measure.
* `TauCeti.eq_of_rieszPotential_ae_eq`: the uniqueness theorem.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, Theorem 1.12, p. 74.
-/

public section

open MeasureTheory Module
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α : ℝ}

/-- **Integrals of Schwartz functions in terms of Riesz potentials.** Let `0 < α < n`, where
`n = finrank ℝ E`. For every real Schwartz function `f` there is a continuous density `ψ`, bounded
by a multiple of `(1 + ‖y‖) ^ (-(n + α))`, such that `∫ f dμ = ∫ U^μ_α(y) ψ(y) dy` for every locally
finite `α`-tempered measure `μ`, the right side converging absolutely. -/
theorem SchwartzMap.exists_integral_eq_integral_rieszPotential_mul (f : 𝓢(E, ℝ)) (hα : 0 < α)
    (hαn : α < finrank ℝ E) :
    ∃ ψ : E → ℝ, Continuous ψ ∧
      (∃ C : ℝ, ∀ y, |ψ y| ≤ C * (1 + ‖y‖) ^ (-(finrank ℝ E + α))) ∧
      ∀ (μ : Measure E) [IsLocallyFiniteMeasure μ], TauCeti.IsRieszTempered α μ →
        Integrable (fun y ↦
          (TauCeti.rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y).toReal * ψ y) ∧
        ∫ x, f x ∂μ =
          ∫ y, (TauCeti.rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y).toReal * ψ y := by
  obtain ⟨ψ, hψ, ⟨C, hC⟩, -, hf⟩ := TauCeti.exists_rieszPotential_eq hα hαn f
  have hb : (finrank ℝ E : ℝ) < finrank ℝ E + α := by linarith
  refine ⟨ψ, hψ, ⟨C, hC⟩, fun μ _ hμ ↦ ⟨?_, ?_⟩⟩
  · exact hμ.integrable_toReal_rieszPotential_mul hα hαn.le hb hψ.aemeasurable (.of_forall hC)
  · rw [← hμ.integral_toReal_rieszPotential_sub hα hαn.le hb hψ.aemeasurable (.of_forall hC)]
    exact integral_congr_ae (.of_forall fun x ↦ (hf x).2.2)

namespace TauCeti

/-- **Uniqueness theorem for Riesz potentials** (Landkof, Theorem 1.12, p. 74). Let `0 < α < n`,
where `n = finrank ℝ E`, and let `μ₁` be a locally finite `α`-tempered measure. If the Riesz
potentials of order `α` of `μ₁` and of a measure `μ₂` agree almost everywhere, then `μ₁ = μ₂`. The
measure `μ₂` is then itself locally finite and `α`-tempered, so this need not be assumed. -/
theorem eq_of_rieszPotential_ae_eq (hα : 0 < α) (hαn : α < finrank ℝ E) {μ₁ μ₂ : Measure E}
    [IsLocallyFiniteMeasure μ₁] (h₁ : IsRieszTempered α μ₁)
    (h : rieszPotential μ₁ α (fun _ : E ↦ (1 : ℝ)) =ᵐ[volume]
      rieszPotential μ₂ α (fun _ : E ↦ (1 : ℝ))) :
    μ₁ = μ₂ := by
  obtain ⟨x, hx⟩ : ∃ x, rieszPotential μ₂ α (fun _ : E ↦ (1 : ℝ)) x < ∞ := by
    obtain ⟨x, hx, hxe⟩ := ((h₁.ae_rieszPotential_lt_top (ν := volume) hα hαn.le).and h).exists
    exact ⟨x, hxe ▸ hx⟩
  have := isLocallyFiniteMeasure_of_rieszPotential_lt_top hαn.le hx
  have h₂ : IsRieszTempered α μ₂ := isRieszTempered_of_rieszPotential_lt_top hαn.le hx
  refine Measure.ext_of_forall_integral_eq_of_contDiff fun φ hφ hφc ↦ ?_
  obtain ⟨ψ, -, -, hψ⟩ :=
    (hφc.toSchwartzMap hφ).exists_integral_eq_integral_rieszPotential_mul hα hαn
  have e₁ := (hψ μ₁ h₁).2
  have e₂ := (hψ μ₂ h₂).2
  simp only [HasCompactSupport.toSchwartzMap_toFun] at e₁ e₂
  rw [e₁, e₂]
  exact integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

end TauCeti
