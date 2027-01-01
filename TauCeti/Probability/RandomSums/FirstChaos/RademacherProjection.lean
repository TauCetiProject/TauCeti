/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Distributions.Rademacher.Observation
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
  have hφ := measurePreserving_walsh_singleton (ι := ι)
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
  rw [h.enorm_truncation_apply_eq_eLpNorm]
  simp only [hcoeff]
  rw [eLpNorm_rademacherProjection_eq_lawNorm, lawNorm_def]

/-- A constant bounds the projection of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in independent random
signs `z i` exactly if it bounds the first-order Rademacher projection on `E`-valued functions on
the cube `ι → ZMod 2` in the uniform `Lᵖ` norm. -/
theorem BiorthogonalAt.enorm_truncation_univ_le_iff_rademacherProjection
    (h : BiorthogonalAt (fun (i : ι) (z : ι → ℝ) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ rademacherMeasure)) {C : ℝ≥0∞} :
    ‖h.truncation E Finset.univ‖ₑ ≤ C ↔ ∀ f : (ι → ZMod 2) → E,
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ) := by
  have hφ := measurePreserving_walsh_singleton (ι := ι)
  constructor
  · intro hC f
    -- Extend `f` from the cube along the Walsh characters, which embed the cube into `ι → ℝ`.
    have hemb : MeasurableEmbedding fun (x : ι → ZMod 2) (i : ι) ↦ walsh {i} x :=
      measurableEmbedding_iff_injective.2 fun x y hxy ↦
        funext fun i ↦ walsh_singleton_eq_walsh_singleton_iff.1 (congrFun hxy i)
    obtain ⟨F, hFm, hFf⟩ := hemb.exists_stronglyMeasurable_extend (.of_discrete (f := f))
      fun _ ↦ ⟨0⟩
    have hF : MemLp F p (Measure.pi fun _ ↦ rademacherMeasure) := by
      rw [← hφ.map_eq, hemb.memLp_map_measure_iff, hFf]
      exact .of_discrete
    have hP := h.enorm_truncation_univ_toLp_eq_eLpNorm_rademacherProjection hF
    rw [← Function.comp_def F, hFf] at hP
    have hf : eLpNorm f p (uniformOn Set.univ) = ‖hF.toLp F‖ₑ := by
      rw [Lp.eNorm_toLp, ← eLpNorm_comp_measurePreserving hFm.aestronglyMeasurable hφ, hFf]
    rw [← hP, hf]
    exact (ContinuousLinearMap.le_opENorm _ _).trans (by gcongr)
  · intro hC
    refine ContinuousLinearMap.opENorm_le_bound _ fun F ↦ ?_
    have hF := h.enorm_truncation_univ_toLp_eq_eLpNorm_rademacherProjection (Lp.memLp F)
    rw [Lp.toLp_coeFn] at hF
    rw [hF, Lp.eNorm_def, ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) hφ]
    exact hC _

end TauCeti
