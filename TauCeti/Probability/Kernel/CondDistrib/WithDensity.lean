/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional distributions under a change of density

Reweighting a law by a function of the conditioning variable alone does not change the
conditional distribution given that variable: the weight cancels in the normalization.

In Bayesian terms, let the parameter `(θ, φ)` have a product prior and let the likelihood of the
data `s` factor as `g (φ, s) * L (θ, s)`. Integrating out the nuisance parameter `φ` leaves the
factor `∫ g (φ, s) dφ`, a function of the data alone, so the posterior of `θ` is the one obtained
from the likelihood `L`. The factors need not be positive, and `L` need not be normalized.

## Main statements

* `ProbabilityTheory.condDistrib_ae_eq_of_eq_withDensity_comp`: the conditional distribution of `Y`
  given `X` is the same under `μ` and under `μ.withDensity (r ∘ X)`.
* `ProbabilityTheory.condDistrib_fst_ae_eq_of_withDensity_mul`: under a product prior and a
  factored likelihood, the posterior of `θ` does not involve the factor of `φ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **Reweighting by the conditioning variable.** If the finite measure `ν` has density `r ∘ X` with
respect to the finite measure `μ`, then the conditional distribution of `Y` given `X` is the same
under `ν` and under `μ`, almost everywhere for the law of `X` under `ν`. -/
theorem condDistrib_ae_eq_of_eq_withDensity_comp {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : Ω → β} {Y : Ω → γ} {r : β → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hr : AEMeasurable r (μ.map X))
    (hν : ν = μ.withDensity (r ∘ X)) :
    condDistrib Y X ν =ᵐ[ν.map X] condDistrib Y X μ := by
  have hac : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous μ (r ∘ X)
  refine condDistrib_ae_eq_of_measure_eq_compProd (hX.mono_ac hac) (hY.mono_ac hac) ?_
  -- it suffices to treat a measurable version `q` of `r`
  set q := hr.mk r
  have hq : Measurable q := hr.measurable_mk
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hνq : ν = μ.withDensity ((q ∘ Prod.fst) ∘ fun ω ↦ (X ω, Y ω)) :=
    hν.trans (withDensity_congr_ae (ae_of_ae_map hX hr.ae_eq_mk))
  have hνX : ν.map X = (μ.map X).withDensity q := by
    rw [hν, Measure.map_withDensity_comp hX hr, withDensity_congr_ae hr.ae_eq_mk]
  rw [hνX, hνq,
    Measure.map_withDensity_comp hXY (hq.comp measurable_fst).aemeasurable,
    ← compProd_map_condDistrib hX hY, Measure.withDensity_compProd hq, Function.comp_def]

/-- **Eliminating a nuisance parameter.** Let `J` be a finite law of `((θ, φ), s)` with density
`g (φ, s) * L (θ, s)` with respect to `(pθ ⊗ pφ) ⊗ μ`, and let `K` be a finite law of `(θ, s)` with
density `L` with respect to `pθ ⊗ μ`. Then the conditional distribution of `θ` given `s` is the
same under `J` and under `K`, almost everywhere for the law of `s` under `J`. -/
theorem condDistrib_fst_ae_eq_of_withDensity_mul {Θ Φ S : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Φ] [MeasurableSpace S]
    {pθ : Measure Θ} {pφ : Measure Φ} {μ : Measure S} {g : Φ × S → ℝ≥0∞} {L : Θ × S → ℝ≥0∞}
    (hg : Measurable g) (hL : Measurable L) {J : Measure ((Θ × Φ) × S)} [IsFiniteMeasure J]
    (hJ : J = ((pθ.prod pφ).prod μ).withDensity fun ω ↦ g (ω.1.2, ω.2) * L (ω.1.1, ω.2))
    {K : Measure (Θ × S)} [IsFiniteMeasure K] (hK : K = (pθ.prod μ).withDensity L) :
    condDistrib (fun ω ↦ ω.1.1) Prod.snd J =ᵐ[J.map Prod.snd] condDistrib Prod.fst Prod.snd K := by
  -- a product whose second factor is not s-finite is zero by convention
  by_cases hfin : SFinite μ ∧ SFinite pφ
  swap
  · have h0 : J.map Prod.snd = 0 := by
      rcases not_and_or.1 hfin with h | h <;> simp [hJ, Measure.prod_eq_zero_of_not_sfinite h]
    rw [h0, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨_, _⟩ := hfin
  let T : (Θ × Φ) × S → Θ × S := fun ω ↦ (ω.1.1, ω.2)
  have hT : Measurable T := by fun_prop
  let r : S → ℝ≥0∞ := fun s ↦ ∫⁻ φ, g (φ, s) ∂pφ
  have hr : Measurable r := hg.lintegral_prod_left'
  have hgL : Measurable fun ω : (Θ × Φ) × S ↦ g (ω.1.2, ω.2) * L (ω.1.1, ω.2) := by fun_prop
  -- integrating out `φ` reweights `K` by a function of `s`
  have hmap : J.map T = K.withDensity (r ∘ Prod.snd) := by
    refine Measure.ext_of_lintegral _ fun h hh ↦ ?_
    rw [lintegral_map hh hT, hJ, hK, lintegral_withDensity_eq_lintegral_mul _ hgL
        (by fun_prop : Measurable fun ω ↦ h (T ω)),
      lintegral_withDensity_eq_lintegral_mul _ (hr.comp measurable_snd) hh,
      lintegral_withDensity_eq_lintegral_mul _ hL (by fun_prop),
      lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun θ ↦ ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun s ↦ ?_
    simp only [Pi.mul_apply, Function.comp_apply, T, r, mul_assoc]
    rw [lintegral_mul_const _ (by fun_prop), mul_left_comm]
  have hcomp := condDistrib_map (ν := J) (f := T) (X := Prod.snd) (Y := Prod.fst)
    measurable_snd.aemeasurable measurable_fst.aemeasurable hT.aemeasurable
  have hweight := condDistrib_ae_eq_of_eq_withDensity_comp (μ := K) (ν := J.map T)
    (X := Prod.snd) (Y := Prod.fst) measurable_snd.aemeasurable measurable_fst.aemeasurable
    hr.aemeasurable hmap
  rw [Measure.map_map measurable_snd hT] at hweight
  exact hcomp.symm.trans hweight

end ProbabilityTheory
