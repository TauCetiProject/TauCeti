/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Integral.DistRpow
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lower semicontinuity of Riesz potentials and the punctured lower limit

The Riesz potential `I_α f (x) = ∫⁻ y, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ∂μ` of a function whose
extended norm is a.e.-measurable with respect to an arbitrary measure `μ` is a lower semicontinuous
function of `x`. The kernel is a power in `ℝ≥0∞`, so for `α < n` it is `∞` at `y = x`. For `f = 1`
this is the lower semicontinuity of the potential `U^μ_α` of a positive measure `μ`.

For `0 < α ≤ n`, where `n` is the dimension, the potential of a function with a.e.-measurable
extended norm at every point `x` moreover equals its lower limit at points `y → x` with `y ≠ x`.
The inequality `≤` is the lower semicontinuity. For `≥`, take means over balls with respect to an
additive Haar measure `ν`, while the source measure `μ` stays arbitrary. The `ν`-means of the
potential over small balls around `x` tend to its value at `x` (by lower semicontinuity at an
infinite value, and by dominated convergence at a finite value, with a uniform bound on the
`ν`-means of the kernel over balls), and a `ν`-mean over a ball is at least the infimum over the
ball minus its centre, which is a `ν`-null set.

## Main declarations

* `TauCeti.lowerSemicontinuous_rieszPotential`: the Riesz potential is lower semicontinuous.
* `TauCeti.tendsto_setLAverage_rieszPotential`: for `0 < α ≤ n`, the means of the potential, with
  respect to an arbitrary measure, of a function with a.e.-measurable extended norm, over balls
  shrinking to a point and taken with respect to an additive Haar measure, converge to its value
  there (Frostman's theorem on spatial means); the dominating bound is
  `TauCeti.setLAverage_ball_enorm_sub_rpow_le_ofReal_mul`.
* `TauCeti.rieszPotential_eq_liminf_nhdsNE`: the potential equals its punctured lower limit.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, (1.3.7), p. 59, and
  Theorem 1.11 and (1.3.13), pp. 72–73 (spatial means of potentials, due to Frostman).
-/

public section

namespace TauCeti

open MeasureTheory Filter Topology Module
open scoped ENNReal

section Semicontinuity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [ENorm F]

/-- **Lower semicontinuity of Riesz potentials.** For every measure `μ`, every order `α` and every
`f` whose extended norm is almost everywhere measurable, the Riesz potential `I_α f` is a lower
semicontinuous function, with values in `ℝ≥0∞`. With `f = 1` this is the lower semicontinuity of
the potential of the measure `μ` (Landkof, (1.3.7), p. 59). -/
theorem lowerSemicontinuous_rieszPotential (μ : Measure E) (α : ℝ) {f : E → F}
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) : LowerSemicontinuous (rieszPotential μ α f) := by
  have h : rieszPotential (μ.withDensity fun y ↦ ‖f y‖ₑ) α (fun _ : E ↦ (1 : ℝ)) =
      fun x ↦ ∫⁻ y, edist x y ^ (-(finrank ℝ E - α)) ∂(μ.withDensity fun y ↦ ‖f y‖ₑ) :=
    funext fun x ↦ by
      simp only [rieszPotential_def, eNorm_one, mul_one, eDist_eq_eNorm_sub, neg_sub]
  rw [rieszPotential_eq_rieszPotential_withDensity μ α hf, h]
  exact lowerSemicontinuous_lintegral_edist_rpow_neg

end Semicontinuity

section PuncturedLiminf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [ENorm F]

/-- **Convergence of ball means of a Riesz potential** (Frostman; Landkof, Theorem 1.11,
pp. 72–73). Let `0 < α ≤ n`, where `n = finrank ℝ E`, let `μ` be any measure, let `‖f‖ₑ` be
a.e.-measurable with respect to `μ`, and let `ν` be an additive Haar measure. The means with respect
to `ν` of the Riesz potential of `f` with respect to `μ`, over balls centred at a point, converge to
its value there as the radius tends to zero from the right, also when that value is infinite. -/
theorem tendsto_setLAverage_rieszPotential {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : Measure E} {α : ℝ} (hα : 0 < α) (hαn : α ≤ Module.finrank ℝ E) (x : E) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Tendsto (fun r ↦ ⨍⁻ y in Metric.ball x r, rieszPotential μ α f y ∂ν)
      (𝓝[>] 0) (𝓝 (rieszPotential μ α f x)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  have hx : x ∈ ν.support := by simp [Measure.support_eq_univ]
  by_cases hU : rieszPotential μ α f x = ∞
  · rw [hU]
    refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
    simpa [hU] using LowerSemicontinuousAt.le_liminf_setLAverage_ball
      (lowerSemicontinuous_rieszPotential μ α hf x) hx (ν.finiteAt_nhds x)
  rw [rieszPotential_eq_rieszPotential_withDensity μ α hf] at hU ⊢
  rw [rieszPotential_def] at hU
  simp only [eNorm_one, mul_one] at hU
  have : SigmaFinite (μ.withDensity fun y ↦ ‖f y‖ₑ) :=
    sigmaFinite_of_lintegral_edist_rpow_ne_top (sub_nonpos.2 hαn) (x := x)
      (by simpa only [eDist_eq_eNorm_sub] using hU)
  let C : ℝ := finrank ℝ E * 4 ^ finrank ℝ E / α
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEMeasurable
      (fun z ↦ ⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν)
      (μ.withDensity fun y ↦ ‖f y‖ₑ) := by
    refine .of_forall fun r ↦ Measurable.aemeasurable ?_
    have h := measurable_rieszPotential (α := α) (f := fun _ : E ↦ (1 : ℝ)) measurable_const
      (μ := (ν.restrict (Metric.ball x r) Set.univ)⁻¹ • ν.restrict (Metric.ball x r))
    rw [funext (rieszPotential_def _ α _)] at h
    simpa only [laverage, eNorm_one, mul_one, eNorm_sub_rev] using h
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂(μ.withDensity fun y ↦ ‖f y‖ₑ),
      (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
        ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) :=
    .of_forall fun r ↦ ae_of_all _ fun z ↦
      setLAverage_ball_enorm_sub_rpow_le_ofReal_mul hα hαn x z r
  have hfin : (∫⁻ z, ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E)
      ∂(μ.withDensity fun y ↦ ‖f y‖ₑ)) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU
  have hlim : ∀ᵐ z ∂(μ.withDensity fun y ↦ ‖f y‖ₑ), Tendsto
      (fun r ↦ ⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) (𝓝[>] 0)
      (𝓝 (‖x - z‖ₑ ^ (α - Module.finrank ℝ E))) := .of_forall fun z ↦
    ContinuousAt.tendsto_setLAverage_ball (by fun_prop) hx (ν.finiteAt_nhds x)
  have hD := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := μ.withDensity fun y ↦ ‖f y‖ₑ) (l := 𝓝[>] (0 : ℝ))
    (fun z ↦ ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E)) hmeas hb hfin hlim
  rw [rieszPotential_def]
  simp only [eNorm_one, mul_one]
  refine hD.congr fun r ↦ ?_
  simpa using (setLAverage_rieszPotential (ν := ν)
    (μ := μ.withDensity fun y ↦ ‖f y‖ₑ) α (f := fun _ : E ↦ (1 : ℝ)) aemeasurable_const
    (Metric.ball x r)).symm

/-- **The potential is its punctured lower limit** (Landkof, (1.3.7), p. 59). For `0 < α ≤ n`,
where `n = finrank ℝ E`, and `f` with a.e.-measurable extended norm, the Riesz potential of `f`
with respect to `μ` at `x` is its lower limit at points `y → x` with `y ≠ x`. -/
theorem rieszPotential_eq_liminf_nhdsNE {α : ℝ} (hα : 0 < α) (hαn : α ≤ Module.finrank ℝ E)
    (μ : Measure E) (x : E) {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    rieszPotential μ α f x = liminf (rieszPotential μ α f) (𝓝[≠] x) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  refine le_antisymm ((lowerSemicontinuousAt_iff_le_liminf.1
    (lowerSemicontinuous_rieszPotential μ α hf x)).trans
    (liminf_le_liminf_of_le nhdsWithin_le_nhds)) ?_
  -- Below the punctured `liminf`, the potential is eventually larger; so are its means over small
  -- balls, which tend to its value at `x`.
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_lt_of_lt_liminf hb)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  refine ge_of_tendsto
    (tendsto_setLAverage_rieszPotential (ν := Measure.addHaar) hα hαn x hf) ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hne : ∀ᵐ y ∂(Measure.addHaar : Measure E).restrict (Metric.ball x r),
      b ≤ rieszPotential μ α f y := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton x))] with y hy hyx
    exact (hsub ⟨Metric.ball_subset_ball hr.2.le hy, hyx⟩).le
  calc
    b = ⨍⁻ _y in Metric.ball x r, b ∂Measure.addHaar :=
      (setLAverage_const (Metric.measure_ball_pos _ x hr.1).ne' measure_ball_lt_top.ne b).symm
    _ ≤ _ := laverage_mono_ae hne

end PuncturedLiminf

end TauCeti
