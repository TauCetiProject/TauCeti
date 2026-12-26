/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LimitProcess

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Uniqueness
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable

/-!
# Absolute continuity and uniform integrability of a density process

Let `μ` and `ν` be finite measures on `Ω`, let `ℱ` be a filtration whose σ-algebras generate the
σ-algebra of `Ω`, and let `X t : Ω → ℝ≥0∞` be a density of `μ` with respect to `ν` on `ℱ t` for
every time `t`: it is `ℱ t`-measurable and `μ s = ∫⁻ ω in s, X t ω ∂ν` for every `ℱ t`-measurable
set `s`. So `μ` is absolutely continuous with respect to `ν` on every `ℱ t`. This does not imply
`μ ≪ ν`: for instance, the laws of two Brownian motions with different constant drifts are
equivalent on every bounded time interval and mutually singular on `[0, ∞)`.

This file proves that `μ ≪ ν` if and only if `X` is uniformly integrable for `ν`, and that `μ` and
`ν` have the same null sets if and only if moreover the limit of `X t` as `t → ∞` is positive
`ν`-almost everywhere. The time set may be any nonempty directed preorder, and the limit is taken in
measure. For a right-continuous density process on a linear order such as `ℝ≥0` it is the terminal
value `ℱ.limitProcess`. That `X` is a martingale needs only that `ν` is σ-finite on every `ℱ t`.

For a filtration indexed by `ℕ`, the file `TauCeti/Probability/Martingale/DensityProcess.lean` gives
the Lebesgue decomposition of `μ` with respect to `ν` in terms of `limsup X n`, and criteria for
absolute continuity and singularity which do not mention uniform integrability.

## Main results

* `TauCeti.MeasureTheory.martingale_toReal_of_forall_setLIntegral_eq`: a density process is a
  martingale.
* `TauCeti.MeasureTheory.toReal_ae_eq_condExp_rnDeriv`: if `μ ≪ ν`, it is closed by the
  Radon–Nikodym derivative `μ.rnDeriv ν`, and
  `TauCeti.MeasureTheory.tendsto_eLpNorm_toReal_sub_rnDeriv`: it converges to it in `L¹(ν)`.
* `TauCeti.MeasureTheory.absolutelyContinuous_iff_uniformIntegrable`: `μ ≪ ν` if and only if the
  density process is uniformly integrable.
* `TauCeti.MeasureTheory.equivalent_iff_of_tendstoInMeasure` and
  `TauCeti.MeasureTheory.equivalent_iff_limitProcess_pos`: `μ` and `ν` have the same
  null sets if and only if the density process is uniformly integrable with a positive limit.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Section 3.5.
* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  Chapter VIII, Section 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} [IsFiniteMeasure μ]

section Preorder

variable [Preorder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ≥0∞}

/-- The integral of `X t` over an `ℱ t`-measurable set `s` is `μ.real s`. -/
private theorem setIntegral_toReal_eq (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (t : ι) {s : Set Ω}
    (hs : MeasurableSet[ℱ t] s) : ∫ ω in s, (X t ω).toReal ∂ν = μ.real s := by
  have hXm' : Measurable (X t) := (hXm t).mono (ℱ.le t) le_rfl
  rw [integral_toReal hXm'.aemeasurable, ← hX t s hs, measureReal_def]
  exact ae_lt_top hXm' (by rw [← hX t s hs]; exact measure_ne_top _ _)

/-- The function `X t` is integrable for `ν`. -/
private theorem integrable_toReal (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (t : ι) :
    Integrable (fun ω ↦ (X t ω).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top ((hXm t).mono (ℱ.le t) le_rfl).aemeasurable
    (by rw [← setLIntegral_univ, ← hX t univ .univ]; exact measure_ne_top _ _)

section SigmaFinite

variable [SigmaFiniteFiltration ν ℱ]

/-- **A density process is a martingale.** If `X t` is a density of `μ` with respect to `ν` on
`ℱ t` for every `t`, then `X` is a martingale for `ν`. Here `ν` may be infinite, as long as it is
σ-finite on every `ℱ t`. -/
theorem martingale_toReal_of_forall_setLIntegral_eq (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) :
    Martingale (fun t ω ↦ (X t ω).toReal) ℱ ν :=
  (StronglyAdapted.martingale_iff_setIntegral_eq
    (fun t ↦ (hXm t).ennreal_toReal.stronglyMeasurable) (integrable_toReal hXm hX)).2
    fun s t hst A hA ↦ by
      rw [setIntegral_toReal_eq hXm hX s hA, setIntegral_toReal_eq hXm hX t (ℱ.mono hst A hA)]

/-- If `μ ≪ ν`, a density of `μ` with respect to `ν` on `ℱ t` is the conditional expectation of the
Radon–Nikodym derivative `μ.rnDeriv ν` given `ℱ t`. -/
theorem toReal_ae_eq_condExp_rnDeriv (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (hμν : μ ≪ ν) (t : ι) :
    (fun ω ↦ (X t ω).toReal) =ᵐ[ν] ν[fun ω ↦ (μ.rnDeriv ν ω).toReal | ℱ t] :=
  ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) Measure.integrable_toReal_rnDeriv
    (fun _ _ _ ↦ (integrable_toReal hXm hX t).integrableOn)
    (fun s hs _ ↦ by
      have : SigmaFinite ν := SigmaFinite.of_trim (ℱ.le t)
      rw [setIntegral_toReal_eq hXm hX t hs, Measure.setIntegral_toReal_rnDeriv hμν])
    (hXm t).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable

end SigmaFinite

variable [IsFiniteMeasure ν]

/-- If `μ ≪ ν`, a density process of `μ` with respect to `ν` is uniformly integrable for `ν`. -/
private theorem uniformIntegrable_toReal (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (hμν : μ ≪ ν) :
    UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν :=
  (Measure.integrable_toReal_rnDeriv.uniformIntegrable_condExp_filtration (f := ℱ)).ae_eq
    fun t ↦ (toReal_ae_eq_condExp_rnDeriv hXm hX hμν t).symm

variable [IsDirectedOrder ι]

/-- A uniformly integrable density process converges in `L¹(ν)`, to a function whose integral over
every measurable set `s` is `μ.real s`. -/
private theorem exists_tendsto_eLpNorm_of_uniformIntegrable [Nonempty ι] (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν)
    (hUI : UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν) :
    ∃ Z : Ω → ℝ, Integrable Z ν ∧ (∀ s, MeasurableSet s → ∫ ω in s, Z ω ∂ν = μ.real s) ∧
      Tendsto (fun t ↦ eLpNorm ((fun ω ↦ (X t ω).toReal) - Z) 1 ν) atTop (𝓝 0) := by
  obtain ⟨Z, -, hZint, hZ, hlim⟩ :=
    (martingale_toReal_of_forall_setLIntegral_eq hXm hX).exists_ae_eq_condExp_of_uniformIntegrable
      (hasRNP_rclike ℝ) hUI
  have h (t : ι) (s : Set Ω) (hs : MeasurableSet[ℱ t] s) : ∫ ω in s, Z ω ∂ν = μ.real s := by
    rw [← setIntegral_toReal_eq hXm hX t hs, ← setIntegral_condExp (ℱ.le t) hZint hs]
    exact integral_congr_ae (ae_restrict_of_ae (hZ t).symm)
  refine ⟨Z, hZint, fun s hs ↦ ?_, hlim⟩
  -- The sets which are measurable at some time are a π-system generating the σ-algebra.
  have hpi : IsPiSystem (⋃ t, {s | MeasurableSet[ℱ t] s}) :=
    isPiSystem_iUnion_of_directed_le _ (fun t ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (ℱ t))
      (Monotone.directed_le fun _ _ hij ↦ ℱ.mono hij)
  have key : ν.withDensityᵥ Z = μ.toSignedMeasure := by
    refine VectorMeasure.ext_of_generateFrom _ (fun s hs ↦ ?_)
      (hℱ.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet fun t ↦ ℱ t).symm) hpi ?_
    · obtain ⟨t, ht⟩ := mem_iUnion.1 hs
      rw [withDensityᵥ_apply hZint (ℱ.le t s ht), h t s ht,
        Measure.toSignedMeasure_apply_measurable (ℱ.le t s ht)]
    · rw [withDensityᵥ_apply hZint .univ, h (Classical.arbitrary ι) univ .univ,
        Measure.toSignedMeasure_apply_measurable .univ]
  rw [← withDensityᵥ_apply hZint hs, key, Measure.toSignedMeasure_apply_measurable hs]

/-- **Absolute continuity is uniform integrability of the density process.** Let `X t` be a density
of `μ` with respect to `ν` on `ℱ t` for every time `t`, where the `ℱ t` generate the σ-algebra. Then
`μ ≪ ν` if and only if `X` is uniformly integrable for `ν`. -/
theorem absolutelyContinuous_iff_uniformIntegrable [Nonempty ι] (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) :
    μ ≪ ν ↔ UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν := by
  refine ⟨uniformIntegrable_toReal hXm hX, fun h ↦ .mk fun s hs hνs ↦ ?_⟩
  obtain ⟨Z, -, hZ, -⟩ := exists_tendsto_eLpNorm_of_uniformIntegrable hℱ hXm hX h
  have := hZ s hs
  rwa [setIntegral_measure_zero _ hνs, eq_comm, measureReal_eq_zero_iff] at this

omit [IsDirectedOrder ι] in
/-- If the `ℱ t` generate the σ-algebra and `μ ≪ ν`, the density process of `μ` with respect to `ν`
converges in `L¹(ν)` to the Radon–Nikodym derivative `μ.rnDeriv ν`. -/
theorem tendsto_eLpNorm_toReal_sub_rnDeriv (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (hμν : μ ≪ ν) :
    Tendsto (fun t ↦ eLpNorm ((fun ω ↦ (X t ω).toReal) - fun ω ↦ (μ.rnDeriv ν ω).toReal) 1 ν)
      atTop (𝓝 0) := by
  rcases (atTop : Filter ι).eq_or_neBot with hι | hι
  · simp [hι]
  obtain ⟨_, _⟩ := atTop_neBot_iff.1 hι
  obtain ⟨Z, hZint, hZ, hlim⟩ := exists_tendsto_eLpNorm_of_uniformIntegrable hℱ hXm hX
    (uniformIntegrable_toReal hXm hX hμν)
  have hZeq : Z =ᵐ[ν] fun ω ↦ (μ.rnDeriv ν ω).toReal :=
    hZint.ae_eq_of_forall_setIntegral_eq _ _ Measure.integrable_toReal_rnDeriv fun s hs _ ↦ by
      rw [hZ s hs, Measure.setIntegral_toReal_rnDeriv hμν]
  exact hlim.congr fun t ↦ eLpNorm_congr_ae (.sub .rfl hZeq)

/-- **Equivalence of measures from a density process.** Let `X t` be a density of `μ` with respect
to `ν` on `ℱ t` for every time `t`, where the `ℱ t` generate the σ-algebra, and let `X t` converge
to `Z` in `ν`-measure as `t → ∞`. Then `μ` and `ν` have the same null sets if and only if `X` is
uniformly integrable for `ν` and `Z` is positive `ν`-almost everywhere. -/
theorem equivalent_iff_of_tendstoInMeasure [Nonempty ι] (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) {Z : Ω → ℝ}
    (hZ : TendstoInMeasure ν (fun t ω ↦ (X t ω).toReal) atTop Z) :
    μ ≪ ν ∧ ν ≪ μ ↔
      UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν ∧ ∀ᵐ ω ∂ν, 0 < Z ω := by
  rw [← absolutelyContinuous_iff_uniformIntegrable hℱ hXm hX]
  refine and_congr_right fun h ↦ ?_
  have hlim := hZ.ae_eq_of_neBot <| tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
    tendsto_eLpNorm_toReal_sub_rnDeriv hℱ hXm hX h
  rw [Measure.absolutelyContinuous_iff_ae_rnDeriv_pos]
  refine eventually_congr ?_
  filter_upwards [hlim, μ.rnDeriv_lt_top ν] with ω hω hlt
  rw [hω, ENNReal.toReal_pos_iff, and_iff_left hlt]

end Preorder

section RightContinuous

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [Nonempty ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ≥0∞}

/-- **Equivalence of measures from a right-continuous density process.** Let `X t` be a density of
`μ` with respect to `ν` on `ℱ t` for every time `t`, where the `ℱ t` generate the σ-algebra, with
`ν`-almost surely right-continuous paths. Then `μ` and `ν` have the same null sets if and only if
`X` is uniformly integrable for `ν` and its terminal value is positive `ν`-almost everywhere. -/
theorem equivalent_iff_limitProcess_pos [IsFiniteMeasure ν] (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν)
    (hRC : ∀ᵐ ω ∂ν, IsRightContinuous fun t ↦ (X t ω).toReal) :
    μ ≪ ν ∧ ν ≪ μ ↔ UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν ∧
      ∀ᵐ ω ∂ν, 0 < ℱ.limitProcess (fun t ω ↦ (X t ω).toReal) ν ω := by
  -- A uniformly integrable `X` converges to its terminal value, so the previous theorem applies.
  have hM := martingale_toReal_of_forall_setLIntegral_eq hXm hX
  have hiff (hUI : UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν) :=
    equivalent_iff_of_tendstoInMeasure hℱ hXm hX <|
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
      hM.tendsto_eLpNorm_limitProcess (hasRNP_rclike ℝ) hUI hRC ENNReal.one_ne_top <|
      memLp_one_iff_integrable.2 (hM.integrable_limitProcess (hasRNP_rclike ℝ) hUI hRC)
  exact ⟨fun h ↦ (hiff ((absolutelyContinuous_iff_uniformIntegrable hℱ hXm hX).1 h.1)).1 h,
    fun h ↦ (hiff h.1).2 h⟩

end RightContinuous

end TauCeti.MeasureTheory
