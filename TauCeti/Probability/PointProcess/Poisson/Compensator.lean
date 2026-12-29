/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Temporal.Compensator
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Mecke
import TauCeti.Probability.PointProcess.Poisson.PointProcess
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Compensators and stochastic intensities of Poisson processes

The canonical process under a Poisson law is the basic example: if the canonical process on
`TemporalPointMeasure E` is a Poisson random measure with intensity `Λ`, then the deterministic
measure `Λ` is a compensator of the canonical process in its internal history. In particular,
under the unit-rate marked Poisson law with intensity `dt ⊗ Q(dz)` for s-finite `Q`, the process has
stochastic intensity `1` relative to `Q`. The proof applies the Mecke equation: an integrand
that is predictable for the internal history depends on the path only through its strict past
`ω.restrict (Iio t ×ˢ univ)`, which is not changed by adding a point at time `t`.

## Main results

* `TauCeti.hasStochasticIntensity_of_isPoissonRandomMeasure`: a deterministic measurable density
  of the Poisson intensity relative to `dt ⊗ Q(dz)` for σ-finite `Q` is a stochastic intensity
  in the internal history.
* `TauCeti.isCompensator_of_isPoissonRandomMeasure`: the intensity of a Poisson canonical
  process is a compensator in its internal history.
* `TauCeti.hasStochasticIntensity_one_of_isPoissonRandomMeasure`: under the marked Poisson law
  with intensity `dt ⊗ Q(dz)` for s-finite `Q`, the canonical process has stochastic intensity
  `1` relative to `Q` in its internal history.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27, for the Mecke equation.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

open Probability in
/-- **The intensity of a Poisson process is its compensator.** If the canonical process on
`TemporalPointMeasure E` is, under `P₀`, a Poisson random measure with intensity `Λ`, then the
deterministic measure `Λ` is a compensator of the canonical process in its internal history. -/
theorem isCompensator_of_isPoissonRandomMeasure {P₀ : Measure (TemporalPointMeasure E)}
    {Λ : MarkedLocallyFiniteMeasure ℝ≥0 E}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (TemporalPointMeasure E))}
    (hP₀ : IsPoissonRandomMeasure P₀ (fun ω ↦ (ω : Measure (ℝ≥0 × E))) Λ)
    (h𝓕 : IsInternalHistory 𝓕) :
    IsCompensator P₀ 𝓕 id fun _ ↦ Λ := by
  have := hP₀.isProbabilityMeasure
  obtain rfl := isInternalHistory_iff_eq.1 h𝓕
  refine isCompensator_iff.2 ⟨fun t ↦ ?_, measurable_const, fun B _ ↦ ?_, fun H hH ↦ ?_⟩
  · have h : Measurable[internalHistory E t] fun ω ↦ pastRestrict t ω :=
      h𝓕.measurable_pastRestrict t
    simpa only [pastRestrict_def, id] using h
  · exact (Monotone.measurable fun s t hst ↦ measure_mono
      (prod_mono (Ioc_subset_Ioc_right hst) subset_rfl)).comp
        (internalHistory E).measurable_fst_predictable
  obtain ⟨K, hK, hHK⟩ := hH.exists_measurable_eq_restrict_Iio
  -- `f x μ` evaluates the integrand at the point `x` on the strict past of `μ` before `x`.
  set f : ℝ≥0 × E → Measure (ℝ≥0 × E) → ℝ≥0∞ :=
    fun x μ ↦ K ((x.1, μ.restrict (Iio x.1 ×ˢ univ)), x.2)
  have hf : Measurable (Function.uncurry f) := by
    have hr : Measurable fun q : (ℝ≥0 × E) × Measure (ℝ≥0 × E) ↦
        q.2.restrict (Iio q.1.1 ×ˢ univ) := by
      simp_rw [prod_univ]
      exact (Measure.measurable_restrict_preimage_Iio measurable_fst).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact hK.comp (((measurable_fst.comp measurable_fst).prodMk hr).prodMk
      (measurable_snd.comp measurable_fst))
  -- Adding the point `x` does not change the strict past before `x`.
  have hdirac (x : ℝ≥0 × E) (μ : Measure (ℝ≥0 × E)) : f x (μ + Measure.dirac x) = f x μ := by
    classical
    simp only [f, Measure.restrict_add, restrict_dirac' (measurableSet_Iio.prod .univ),
      mem_prod, mem_Iio, lt_irrefl, false_and, ite_false, add_zero]
  have hHm : Measurable fun q : (ℝ≥0 × E) × TemporalPointMeasure E ↦ H (q.1.1, q.2, q.1.2) :=
    hH.measurable.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  calc ∫⁻ ω, ∫⁻ p, H (p.1, ω, p.2) ∂(id ω : Measure (ℝ≥0 × E)) ∂P₀
      = ∫⁻ ω, ∫⁻ x, f x ω ∂(ω : Measure (ℝ≥0 × E)) ∂P₀ := by simp only [id, f, ← hHK]
    _ = ∫⁻ x, ∫⁻ ω, f x (ω + Measure.dirac x) ∂P₀ ∂(Λ : Measure (ℝ≥0 × E)) :=
      hP₀.lintegral_mecke hf
    _ = ∫⁻ x, ∫⁻ ω, H (x.1, ω, x.2) ∂P₀ ∂(Λ : Measure (ℝ≥0 × E)) := by
      simp only [hdirac, f, ← hHK]
    _ = ∫⁻ ω, ∫⁻ x, H (x.1, ω, x.2) ∂(Λ : Measure (ℝ≥0 × E)) ∂P₀ :=
      lintegral_lintegral_swap hHm.aemeasurable

open Probability

variable {P₀ : Measure (TemporalPointMeasure E)} {Q : Measure E}
  {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (TemporalPointMeasure E))}

/-- The intensity of the canonical Poisson process is finite on compact time cylinders. -/
theorem Probability.IsPoissonRandomMeasure.measure_prod_univ_lt_top {μ : Measure (ℝ≥0 × E)}
    (hP₀ : IsPoissonRandomMeasure P₀ (fun ω ↦ (ω : Measure (ℝ≥0 × E))) μ) :
    ∀ K : Set ℝ≥0, IsCompact K → μ (K ×ˢ univ) < ∞ := by
  have h : IsPoissonPointProcess P₀ (fun ω ↦ ω.toMarkedPointMeasure.ground) μ.fst := by
    simpa only [isPoissonPointProcess_iff, MarkedPointMeasure.toMeasure_ground,
      TemporalPointMeasure.toMeasure_toMarkedPointMeasure, Measure.fst] using hP₀.map measurable_fst
  exact Measure.isFiniteMeasureOnCompacts_fst_iff.mp h.isFiniteMeasureOnCompacts

/-- For σ-finite `Q`, a measurable density of the Poisson intensity relative to `nnvolume ⊗ Q`
is a deterministic stochastic intensity of the canonical process in its internal history. -/
theorem hasStochasticIntensity_of_isPoissonRandomMeasure [SigmaFinite Q]
    {g : ℝ≥0 × E → ℝ≥0∞} (hg : Measurable g)
    (hP₀ : IsPoissonRandomMeasure P₀ (fun ω ↦ (ω : Measure (ℝ≥0 × E)))
      ((nnvolume.prod Q).withDensity g))
    (h𝓕 : IsInternalHistory 𝓕) :
    HasStochasticIntensity P₀ 𝓕 id Q fun q ↦ g (q.1, q.2.2) := by
  refine hasStochasticIntensity_iff.2 ⟨inferInstance, isPredictableIntegrand_of_measurable hg,
    fun _ ↦ MarkedLocallyFiniteMeasure.mk' _ hP₀.measure_prod_univ_lt_top,
    isCompensator_of_isPoissonRandomMeasure (by rwa [MarkedLocallyFiniteMeasure.toMeasure_mk']) h𝓕,
    ae_of_all _ fun _ ↦ ?_⟩
  exact MarkedLocallyFiniteMeasure.toMeasure_mk' _ _

/-- Under the Poisson law with intensity `nnvolume ⊗ Q` for s-finite `Q`, the canonical process
has stochastic intensity `1` in its internal history. The intensity of `(0, 1] × E` equals
`Q univ`, so local finiteness forces `Q` to be finite. -/
theorem hasStochasticIntensity_one_of_isPoissonRandomMeasure [SFinite Q]
    (hP₀ : IsPoissonRandomMeasure P₀ (fun ω ↦ (ω : Measure (ℝ≥0 × E))) (nnvolume.prod Q))
    (h𝓕 : IsInternalHistory 𝓕) :
    HasStochasticIntensity P₀ 𝓕 id Q fun _ ↦ 1 := by
  have hfin : nnvolume.prod Q (Ioc 0 1 ×ˢ univ) < ∞ :=
    lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self subset_rfl))
      (hP₀.measure_prod_univ_lt_top _ isCompact_Icc)
  have : IsFiniteMeasure Q := ⟨by simpa [Measure.nnvolume_prod_Ioc] using hfin⟩
  exact hasStochasticIntensity_of_isPoissonRandomMeasure (Q := Q) (g := fun _ ↦ 1)
    measurable_const (by rwa [withDensity_const, one_smul]) h𝓕

end TauCeti
