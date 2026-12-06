/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Progressive

/-!
# Brownian Itô integral for strongly progressive integrands

Every strongly progressive integrand `H` with almost surely finite pathwise square energy on every
integer horizon admits a predictable representative `G` agreeing product-a.e. with `H` on every
finite horizon (`MeasureTheory.IsStronglyProgressive.exists_locallyBrownianIntegrable_ae_prod`)
and a strongly progressive continuous local-martingale Itô integral `I`
(`MeasureTheory.IsStronglyProgressive.exists_isItoIntegral`), unique up to indistinguishability
among all predictable representatives. For a fixed horizon `T`, finite pathwise square energy
through `T` alone suffices (`MeasureTheory.IsStronglyProgressive.exists_isItoIntegral_Iic`), with
uniqueness almost surely on `[0, T]`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D and §5.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.IsStronglyProgressive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ}

/-- **Existence of the continuous Brownian Itô integral for strongly progressive integrands**:
against an a.s. continuous filtered pre-Brownian motion `W`, any strongly progressive integrand `H`
with a.s. finite pathwise square energy on every integer horizon admits a predictable representative
`G` agreeing product-a.e. with `H` on every horizon and a strongly progressive continuous
local-martingale Itô integral `I`, unique up to indistinguishability among all predictable
representatives. -/
theorem exists_isItoIntegral
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : IsStronglyProgressive ℱ H)
    (henergy : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∫⁻ t, ‖H t ω‖ₑ ^ 2 ∂TauCeti.Probability.timeMeasure n) < ∞) :
    ∃ G I : ℝ≥0 → Ω → ℝ, TauCeti.LocallyBrownianIntegrable ℱ P G ∧
      (∀ T : ℝ≥0, Function.uncurry G =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry H) ∧
      TauCeti.Probability.IsItoIntegral ℱ P W G I ∧ IsStronglyProgressive ℱ I ∧
      Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ ⦃G' I' : ℝ≥0 → Ω → ℝ⦄,
        (∀ T : ℝ≥0, Function.uncurry G' =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
          Function.uncurry H) →
        TauCeti.Probability.IsItoIntegral ℱ P W G' I' → I ≡ᵐ[P] I' := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨G, hG, hGH⟩ := hH.exists_locallyBrownianIntegrable_ae_prod henergy
  obtain ⟨I, hI_ito, hI_prog, hI_loc⟩ := hG.exists_isItoIntegral hW hcont
  refine ⟨G, I, hG, hGH, hI_ito, hI_prog, hI_loc, fun G' I' hG'H hI' ↦ ?_⟩
  exact hI_ito.indist_of_ae_eq hW (fun T ↦ (hGH T).trans (hG'H T).symm) hI'

/-- **Fixed-horizon Brownian Itô integral for strongly progressive integrands**: against an a.s.
continuous filtered pre-Brownian motion `W`, any strongly progressive integrand `H` with a.s.
finite pathwise square energy through horizon `T` admits a predictable representative `G` agreeing
product-a.e. with `H` through `T` and a strongly progressive continuous local-martingale Itô
integral `I`, unique almost surely on `[0, T]` among all predictable representatives agreeing with
`H` through `T`. -/
theorem exists_isItoIntegral_Iic
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : IsStronglyProgressive ℱ H) {T : ℝ≥0}
    (henergy : ∀ᵐ ω ∂P,
      (∫⁻ t, ‖H t ω‖ₑ ^ 2 ∂TauCeti.Probability.timeMeasure T) < ∞) :
    ∃ G I : ℝ≥0 → Ω → ℝ, TauCeti.LocallyBrownianIntegrable ℱ P G ∧
      Function.uncurry G =ᵐ[(TauCeti.Probability.timeMeasure T).prod P] Function.uncurry H ∧
      TauCeti.Probability.IsItoIntegral ℱ P W G I ∧ IsStronglyProgressive ℱ I ∧
      Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ ⦃G' I' : ℝ≥0 → Ω → ℝ⦄,
        Function.uncurry G' =ᵐ[(TauCeti.Probability.timeMeasure T).prod P] Function.uncurry H →
        TauCeti.Probability.IsItoIntegral ℱ P W G' I' →
        ∀ᵐ ω ∂P, EqOn (I · ω) (I' · ω) (Iic T) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let HT : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Iic T).indicator (H · ω) t
  have hHT : IsStronglyProgressive ℱ HT := fun s ↦
    (hH s).indicator ((measurableSet_Iic.preimage measurable_subtypeVal).preimage measurable_fst)
  have hHT_energy (n : ℕ) : ∀ᵐ ω ∂P,
      (∫⁻ t, ‖HT t ω‖ₑ ^ 2 ∂TauCeti.Probability.timeMeasure n) < ∞ := by
    filter_upwards [henergy] with ω hω
    have hpt (t : ℝ≥0) : ‖HT t ω‖ₑ ^ 2 = (Iic T).indicator (fun s ↦ ‖H s ω‖ₑ ^ 2) t := by
      by_cases ht : t ∈ Iic T <;> simp [HT, ht]
    simp_rw [hpt]
    rw [lintegral_indicator measurableSet_Iic, TauCeti.Probability.timeMeasure_def,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
      ← TauCeti.Probability.timeMeasure_def]
    exact (lintegral_mono' (TauCeti.Probability.timeMeasure_mono (min_le_right (n : ℝ≥0) T))
      le_rfl).trans_lt hω
  obtain ⟨G, I, hG, hG_eq, hI_ito, hI_prog, hI_loc, -⟩ :=
    hHT.exists_isItoIntegral hW hcont hHT_energy
  have hGH : Function.uncurry G =ᵐ[(TauCeti.Probability.timeMeasure T).prod P] Function.uncurry H :=
    (hG_eq T).trans ((TauCeti.Probability.ae_mem_Ioc_timeMeasure_prod P T).mono fun p hp ↦
      Set.indicator_of_mem (s := Iic T) hp.2 (H · p.2))
  refine ⟨G, I, hG, hGH, hI_ito, hI_prog, hI_loc, fun G' I' hG'H hI' ↦ ?_⟩
  exact hI_ito.ae_eqOn_Iic_of_ae_eq hW (hGH.trans hG'H.symm) hI'

end MeasureTheory.IsStronglyProgressive
