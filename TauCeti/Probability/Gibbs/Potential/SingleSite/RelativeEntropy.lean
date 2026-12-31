/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Gibbs.Potential.SingleSite
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Relative entropy of single-site laws

We compare single-site laws for two potentials with a common a priori measure. The sites and
boundary conditions may differ. For admissible potentials the relative entropy is computed
from the log densities. A uniform upper bound on the first density and a positive lower bound
on the second imply finiteness even without admissibility.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] [Countable I]
  {ρ : Measure E}

variable {Φ Ψ : Potential I E}

/-- The single-site laws of any potential are absolutely continuous with respect to those of an
admissible potential, whatever the sites and the boundary conditions. -/
theorem IsAdmissible.absolutelyContinuous_singleSiteLaw (hΨ : Ψ.IsAdmissible ρ)
    (Φ : Potential I E) (i j : I) (ω η : I → E) :
    Φ.singleSiteLaw ρ i ω ≪ Ψ.singleSiteLaw ρ j η := by
  have := hΨ.sigmaFinite j
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [singleSiteLaw_def, withDensity_zero_left]
    exact Measure.AbsolutelyContinuous.zero _
  rw [singleSiteLaw_def, singleSiteLaw_def]
  refine (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    (measurable_singleSiteDensity Ψ ρ (hΨ.measurable_hamiltonian {j}) η).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.2 (Ψ.singleSiteDensity_pos ρ y
      (hΨ.partitionFunctionWith_ne_zero _ _) (hΨ.partitionFunctionWith_ne_top _ _))).ne'))

/-- Almost everywhere under the first single-site law, the log-likelihood ratio of two
admissible potentials equals the difference of the logarithms of their densities. -/
theorem IsAdmissible.llr_singleSiteLaw_ae_eq (hΦ : Φ.IsAdmissible ρ) (hΨ : Ψ.IsAdmissible ρ)
    (i j : I) (ω η : I → E) :
    llr (Φ.singleSiteLaw ρ i ω) (Ψ.singleSiteLaw ρ j η) =ᵐ[Φ.singleSiteLaw ρ i ω]
      fun y ↦ Real.log (Φ.singleSiteDensity ρ i ω y) - Real.log (Ψ.singleSiteDensity ρ j η y) := by
  have hac := hΨ.absolutelyContinuous_singleSiteLaw Φ i j ω η
  have hσ : SigmaFinite (Ψ.singleSiteLaw ρ j η) := inferInstance
  rw [singleSiteLaw_def Ψ] at hσ hac ⊢
  rw [singleSiteLaw_def Φ] at hac ⊢
  exact llr_withDensity_ofReal_ae_eq
    (measurable_singleSiteDensity Φ ρ (hΦ.measurable_hamiltonian {i}) ω).aemeasurable
    (measurable_singleSiteDensity Ψ ρ (hΨ.measurable_hamiltonian {j}) η).aemeasurable hac

/-- The real value of the relative entropy between two single-site laws of admissible
potentials is the mean log density ratio under the first law. If the relative entropy is
infinite, the logarithm is not integrable and both sides are zero. -/
theorem IsAdmissible.toReal_klDiv_singleSiteLaw (hΦ : Φ.IsAdmissible ρ) (hΨ : Ψ.IsAdmissible ρ)
    (i j : I) (ω η : I → E) :
    (klDiv (Φ.singleSiteLaw ρ i ω) (Ψ.singleSiteLaw ρ j η)).toReal =
      ∫ y, (Real.log (Φ.singleSiteDensity ρ i ω y) - Real.log (Ψ.singleSiteDensity ρ j η y))
        ∂Φ.singleSiteLaw ρ i ω := by
  have := hΦ.sigmaFinite i
  rcases eq_zero_or_neZero ρ with rfl | _
  · simp [singleSiteLaw_def]
  have := Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero {i} ω)
    (hΦ.partitionFunctionWith_ne_top {i} ω)
  have := Ψ.isProbabilityMeasure_singleSiteLaw ρ (hΨ.partitionFunctionWith_ne_zero {j} η)
    (hΨ.partitionFunctionWith_ne_top {j} η)
  rw [toReal_klDiv_of_measure_eq (hΨ.absolutelyContinuous_singleSiteLaw Φ i j ω η)
    (by simp only [measure_univ])]
  exact integral_congr_ae (hΦ.llr_singleSiteLaw_ae_eq hΨ i j ω η)

omit [Countable I] in
/-- If two single-site densities take values in `[c, M]` at `y`, with `c > 0`, their
logarithms there differ by at most `log (M / c)`. -/
theorem abs_log_singleSiteDensity_sub_le {c M : ℝ} (hc : 0 < c)
    {i j : I} {ω η : I → E} {y : E}
    (hΦb : Φ.singleSiteDensity ρ i ω y ∈ Icc c M) (hΨb : Ψ.singleSiteDensity ρ j η y ∈ Icc c M) :
    |Real.log (Φ.singleSiteDensity ρ i ω y) - Real.log (Ψ.singleSiteDensity ρ j η y)| ≤
      Real.log (M / c) := by
  -- an upper bound `M` for one value is at most `M / c` times any other value
  have h {p q : ℝ} (hp : p ∈ Icc c M) (hq : q ∈ Icc c M) : p ≤ M / c * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul hp.2 hq.1 hc.le (hc.le.trans (hp.1.trans hp.2))
  exact Real.abs_log_sub_log_le_log (hc.trans_le hΦb.1) (hc.trans_le hΨb.1) (h hΦb hΨb) (h hΨb hΦb)

omit [Countable I] in
/-- An upper bound on the first density and a positive lower bound on the second suffice
for finite relative entropy between single-site laws. -/
theorem klDiv_singleSiteLaw_ne_top {c M : ℝ} (hc : 0 < c) {i j : I} {ω η : I → E}
    (hΦb : ∀ y, Φ.singleSiteDensity ρ i ω y ≤ M)
    (hΨb : ∀ y, c ≤ Ψ.singleSiteDensity ρ j η y) :
    klDiv (Φ.singleSiteLaw ρ i ω) (Ψ.singleSiteLaw ρ j η) ≠ ∞ := by
  refine klDiv_ne_top_of_le_smul (c := (M / c).toNNReal) ?_
  rw [singleSiteLaw_def, singleSiteLaw_def]
  refine (withDensity_mono (ae_of_all _ fun y ↦ ?_)).trans_eq
    (withDensity_smul' ((M / c).toNNReal : ℝ≥0∞) _ ENNReal.coe_ne_top)
  have hM : 0 ≤ M := (Φ.singleSiteDensity_nonneg ρ i ω y).trans (hΦb y)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (div_nonneg hM hc.le)]
  refine ENNReal.ofReal_le_ofReal ((hΦb y).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (hΨb y) hM

end TauCeti.Potential
