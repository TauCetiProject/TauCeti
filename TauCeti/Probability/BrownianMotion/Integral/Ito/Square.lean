/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.TimeIntegral

/-!
# Square-compensation martingale of the continuous Brownian Itô integral

For a `BrownianIntegrable` integrand `H` and a strongly adapted Itô integral `I`, the square-
compensated process `t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t` is a martingale on the
original raw filtration, without assuming path continuity of the driving pre-Brownian motion
(`TauCeti.Probability.IsItoIntegral.martingale_sq_sub_integral`).

The proof combines `TauCeti.Probability.IsItoIntegral.martingale`,
`MeasureTheory.Martingale.condExp_sq`, and `TauCeti.Probability.IsItoIntegral.condExp_sq_sub`,
splitting the compensator integral at `s` and pulling out its `ℱ s`-measurable past part.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B (Proposition 3.2.10) and §3.2.D.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ}

/-- **Square-compensation martingale of the Brownian Itô integral**: for a `BrownianIntegrable`
integrand `H` and a strongly adapted Itô integral `I`, `I_t² - ∫_{(0, t]} H_s² ds` is a true
martingale on the original raw filtration, without assuming path continuity of `W`. -/
theorem martingale_sq_sub_integral (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hIa : StronglyAdapted ℱ I) :
    Martingale (fun t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t) ℱ P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcomp_adapt : StronglyAdapted ℱ (fun t ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t) := by
    simpa only [sq, timeMeasure_def, ← nnvolume_def] using
      ((hH.isStronglyPredictable.mul hH.isStronglyPredictable).isStronglyProgressive.integral_Ioc
        nnvolume 0).stronglyAdapted
  refine ⟨fun t ↦ ((hIa t).pow 2).sub (hcomp_adapt t), fun s t hst ↦ ?_⟩
  have hIm : Martingale I ℱ P := hI.martingale hW hH hIa
  have hI_mem : MemLp (I t) 2 P := hI.memLp hW (hH.memLp_timeMeasure t)
  have hH_prod : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsplit : (fun ω ↦ ∫ u, H u ω ^ 2 ∂timeMeasure t) =ᵐ[P]
      fun ω ↦ (∫ u, H u ω ^ 2 ∂timeMeasure s) +
        ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t := by
    filter_upwards [hH_prod.prod_left_ae] with ω hω
    conv_lhs => rw [← timeMeasure_restrict_of_le (le_rfl : t ≤ t)]
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hst,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hω.integrableOn hω.integrableOn,
      timeMeasure_restrict_of_le hst]
  have hinc : P[fun ω ↦ I t ω ^ 2 | ℱ s] =ᵐ[P]
      fun ω ↦ I s ω ^ 2 + P[fun ω ↦ ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t | ℱ s] ω := by
    refine (hIm.condExp_sq hst hI_mem).trans ?_
    filter_upwards [hI.condExp_sq_sub hW hst
      ((hH.memLp_timeMeasure t).mono_measure Measure.restrict_le_self)] with ω hω
    simp only [hω]
  have hHs_int : Integrable (fun ω ↦ ∫ u, H u ω ^ 2 ∂timeMeasure s) P :=
    (hH.memLp_timeMeasure s).integrable_sq.integral_prod_right
  have hinc_int : Integrable (fun ω ↦ ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t) P :=
    (hH_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integral_prod_right
  have hcomp_cond : P[fun ω ↦ ∫ u, H u ω ^ 2 ∂timeMeasure t | ℱ s] =ᵐ[P]
      fun ω ↦ (∫ u, H u ω ^ 2 ∂timeMeasure s) +
        P[fun ω ↦ ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t | ℱ s] ω := by
    refine (condExp_congr_ae hsplit).trans ((condExp_add hHs_int hinc_int (ℱ s)).trans ?_)
    exact ae_of_all P fun ω ↦ by
      simp only [Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le s) (hcomp_adapt s) hHs_int]
  filter_upwards [condExp_sub hI_mem.integrable_sq hH_prod.integral_prod_right (ℱ s),
    hinc, hcomp_cond] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h1
  change P[(fun ω ↦ I t ω ^ 2) - fun ω ↦ ∫ u, H u ω ^ 2 ∂timeMeasure t | ℱ s] ω =
    I s ω ^ 2 - ∫ u, H u ω ^ 2 ∂timeMeasure s
  rw [h1, h2, h3]
  ring

end TauCeti.Probability.IsItoIntegral
