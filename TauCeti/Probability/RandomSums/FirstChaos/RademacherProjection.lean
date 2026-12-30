/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.Probability.Distributions.Rademacher.Walsh
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The Rademacher projection on the cube and on independent signs

The first-order Rademacher projection can be realized on two probability spaces. On the cube
`ι → ZMod 2` with its uniform law it is `TauCeti.rademacherProjection`, which keeps the Walsh
coefficients at singletons. On `ι → ℝ` with the product of the laws of a random sign it is the
projection `TauCeti.BiorthogonalAt.truncation` onto the sums `∑ i, z i • x i` in the coordinates
`z i`. The singleton Walsh characters carry the first law to the second
(`TauCeti.measurePreserving_walsh_singleton`), and composing with them carries the second
projection to the first
(`TauCeti.BiorthogonalAt.enorm_truncation_univ_toLp_eq_eLpNorm_rademacherProjection`). Hence, for
every Banach space `E` and `1 ≤ p ≤ ∞`, a constant bounds the operator norm of the second projection
on `Lᵖ` exactly if it bounds the first projection in the uniform `Lᵖ` norm
(`TauCeti.BiorthogonalAt.enorm_truncation_univ_le_iff_rademacherProjection`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.1–7.4.6, pp. 109–113.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The projection of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in independent random signs `z i`
corresponds to the first-order Rademacher projection on the cube: evaluating `F` at the singleton
Walsh characters and then projecting on the cube gives a function with the uniform `Lᵖ` norm of the
projection of `F`. -/
theorem BiorthogonalAt.enorm_truncation_univ_toLp_eq_eLpNorm_rademacherProjection
    (h : BiorthogonalAt (fun (i : ι) (z : ι → ℝ) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ rademacherMeasure))
    {F : (ι → ℝ) → E} (hF : MemLp F p (Measure.pi fun _ ↦ rademacherMeasure)) :
    ‖h.truncation E Finset.univ (hF.toLp F)‖ₑ =
      eLpNorm (rademacherProjection fun x : ι → ZMod 2 ↦ F fun i ↦ walsh {i} x) p
        (uniformOn Set.univ) := by
  have hφ := measurePreserving_walsh_singleton ι
  have hcoeff (i : ι) : ∫ z : ι → ℝ, conj (z i) • hF.toLp F z
      ∂(Measure.pi fun _ ↦ rademacherMeasure) =
        walshCoeff (fun x : ι → ZMod 2 ↦ F fun i ↦ walsh {i} x) {i} := by
    have hm : AEStronglyMeasurable (fun z : ι → ℝ ↦ z i • F z)
        (Measure.pi fun _ ↦ rademacherMeasure) :=
      (continuous_apply i).aestronglyMeasurable.smul hF.aestronglyMeasurable
    calc _ = ∫ z : ι → ℝ, z i • F z ∂(Measure.pi fun _ ↦ rademacherMeasure) :=
          integral_congr_ae (hF.coeFn_toLp.mono fun z hz ↦ by simp only [hz, conj_trivial])
      _ = ∫ x : ι → ZMod 2, walsh {i} x • F (fun i ↦ walsh {i} x) ∂uniformOn Set.univ :=
        (hφ.hasLaw.integral_comp hm).symm
      _ = _ := by rw [integral_uniformOn_univ, walshCoeff_eq_inv_card_smul_sum]
  rw [← ofReal_norm (h.truncation E Finset.univ _), ← Submodule.norm_coe, ofReal_norm,
    h.coe_truncation_apply]
  simp only [hcoeff, h.coord_def]
  rw [← synthesisLp_eq_sum_compLp h.memLp_left, enorm_synthesisLp, jointSumNorm_def,
    ← eLpNorm_comp_measurePreserving (Continuous.aestronglyMeasurable (by fun_prop)) hφ]
  congr 1
  ext x
  simp

/-- A constant bounds the projection of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in independent random
signs `z i` exactly if it bounds the first-order Rademacher projection on `E`-valued functions on
the cube `ι → ZMod 2` in the uniform `Lᵖ` norm. -/
theorem BiorthogonalAt.enorm_truncation_univ_le_iff_rademacherProjection
    (h : BiorthogonalAt (fun (i : ι) (z : ι → ℝ) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ rademacherMeasure)) {C : ℝ≥0∞} :
    ‖h.truncation E Finset.univ‖ₑ ≤ C ↔ ∀ f : (ι → ZMod 2) → E,
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ) := by
  have hφ := measurePreserving_walsh_singleton ι
  constructor
  · intro hC f
    -- Extend `f` from the cube along a measurable left inverse `ψ` of the Walsh characters.
    let ψ (z : ι → ℝ) (i : ι) : ZMod 2 := if z i = 1 then 0 else 1
    have hψφ (x : ι → ZMod 2) : ψ (fun i ↦ walsh {i} x) = x := by
      have hc (c : ZMod 2) : (if (-1 : ℝ) ^ c.val = 1 then (0 : ZMod 2) else 1) = c := by
        obtain rfl | rfl : c = 0 ∨ c = 1 := by decide +revert
        · simp
        · norm_num [ZMod.val_one]
      simp only [ψ, walsh_singleton, hc]
    have hψ : Measurable ψ := .of_eval fun i ↦
      .ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const
        measurable_const
    have hm : AEStronglyMeasurable (f ∘ ψ) (Measure.pi fun _ ↦ rademacherMeasure) :=
      ((StronglyMeasurable.of_discrete (f := f)).comp_measurable hψ).aestronglyMeasurable
    have hfψ : (f ∘ ψ) ∘ (fun (x : ι → ZMod 2) (i : ι) ↦ walsh {i} x) = f :=
      funext fun x ↦ congrArg f (hψφ x)
    have hF : MemLp (f ∘ ψ) p (Measure.pi fun _ ↦ rademacherMeasure) := by
      rw [← hφ.map_eq] at hm ⊢
      rw [memLp_map_measure_iff hm hφ.aemeasurable, hfψ]
      exact .of_discrete
    have hP := h.enorm_truncation_univ_toLp_eq_eLpNorm_rademacherProjection hF
    simp only [Function.comp_apply, hψφ] at hP
    have hf : eLpNorm f p (uniformOn Set.univ) = ‖hF.toLp (f ∘ ψ)‖ₑ := by
      rw [Lp.eNorm_toLp, ← eLpNorm_comp_measurePreserving hm hφ, hfψ]
    rw [← hP, hf]
    exact (ContinuousLinearMap.le_opENorm _ _).trans (by gcongr)
  · intro hC
    refine ContinuousLinearMap.opENorm_le_bound _ fun F ↦ ?_
    have hF := h.enorm_truncation_univ_toLp_eq_eLpNorm_rademacherProjection (Lp.memLp F)
    rw [Lp.toLp_coeFn] at hF
    rw [hF, Lp.eNorm_def, ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) hφ]
    exact hC _

end TauCeti
