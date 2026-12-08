/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Martingale.Convergence

/-!
# Absolute continuity and singularity read off from a density process

Let `μ` and `ν` be finite measures on `Ω`, let `ℱ` be a filtration indexed by `ℕ`, and let
`X n : Ω → ℝ≥0∞` be `ℱ n`-measurable with `μ s = ∫⁻ ω in s, X n ω ∂ν` for every
`ℱ n`-measurable set `s`: each `X n` is a density of `μ` with respect to `ν` on `ℱ n`. Write
`X = limsup X n`. When the union of the `ℱ n` generates the σ-algebra of `Ω`, the Lebesgue
decomposition of `μ` with respect to `ν` is

`μ = ν.withDensity X + μ.restrict {X = ∞}`, with `X < ∞` `ν`-almost everywhere,

so `X` is a version of `μ.rnDeriv ν` and `μ.restrict {X = ∞}` is `μ.singularPart ν`. Hence
`μ ≪ ν` if and only if `X < ∞` `μ`-almost everywhere, if and only if `∫⁻ X ∂ν = μ univ`; and
`μ ⟂ₘ ν` if and only if `X = ∞` `μ`-almost everywhere, if and only if `∫⁻ X ∂ν = 0`.
Without the generating hypothesis, `X n` still converges in `ℝ≥0∞` almost everywhere for
`μ + ν`.

This dichotomy decides whether a change of measure on path space given by a nonnegative
martingale is absolutely continuous or singular, as in the conceptual proof of the
Kesten–Stigum theorem.

The proof compares both measures with `ρ = μ + ν`: on `ℱ n`, `(1 + X n)⁻¹` is a version of the
conditional expectation for `ρ` of the Radon–Nikodym derivative `ν.rnDeriv ρ`, so Lévy's upward
theorem `MeasureTheory.tendsto_ae_condExp` makes `X n` converge `ρ`-almost everywhere to
`(ν.rnDeriv ρ)⁻¹ - 1`.

## Main results

* `TauCeti.MeasureTheory.ae_tendsto_limsup_of_forall_setLIntegral_eq`: `X n` converges to its
  `limsup` almost everywhere for `μ + ν`.
* `TauCeti.MeasureTheory.eq_withDensity_limsup_add_restrict`: the decomposition above.
* `TauCeti.MeasureTheory.limsup_ae_eq_rnDeriv` and
  `TauCeti.MeasureTheory.singularPart_eq_restrict_limsup_eq_top`: its two parts.
* `TauCeti.MeasureTheory.absolutelyContinuous_iff_ae_limsup_lt_top`,
  `TauCeti.MeasureTheory.absolutelyContinuous_iff_lintegral_limsup_eq`,
  `TauCeti.MeasureTheory.mutuallySingular_iff_ae_limsup_eq_top` and
  `TauCeti.MeasureTheory.mutuallySingular_iff_lintegral_limsup_eq_zero`: the dichotomy.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → ℝ≥0∞}

/-- Against `μ`, the lower integral over an `ℱ n`-measurable set of an `ℱ n`-measurable function
is its lower integral against `ν` weighted by the density `X n`. -/
private lemma setLIntegral_eq_setLIntegral_mul {n : ℕ} (hXm : Measurable[ℱ n] (X n))
    (hX : ∀ s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) {f : Ω → ℝ≥0∞}
    (hf : Measurable[ℱ n] f) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, f ω ∂μ = ∫⁻ ω in s, f ω * X n ω ∂ν := by
  have htrim : μ.trim (ℱ.le n) = (ν.trim (ℱ.le n)).withDensity (X n) := by
    refine @Measure.ext Ω (ℱ n) _ _ fun t ht ↦ ?_
    rw [trim_measurableSet_eq _ ht, withDensity_apply _ ht, hX t ht,
      setLIntegral_trim _ hXm ht]
  rw [← setLIntegral_trim (ℱ.le n) hf hs, htrim,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hXm hf hs,
    setLIntegral_trim (ℱ.le n) (hXm.mul hf) hs]
  simp_rw [Pi.mul_apply, mul_comm]

/-- On `ℱ n`, `(1 + X n)⁻¹` is a version of the conditional expectation for `μ + ν` of the
Radon–Nikodym derivative of `ν` with respect to `μ + ν`. -/
private lemma toReal_inv_one_add_ae_eq_condExp [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {n : ℕ} (hXm : Measurable[ℱ n] (X n))
    (hX : ∀ s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    (fun ω ↦ ((1 + X n ω)⁻¹).toReal) =ᵐ[μ + ν]
      (μ + ν)[fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal | ℱ n] := by
  have hYm : Measurable[ℱ n] fun ω ↦ (1 + X n ω)⁻¹ := (measurable_const.add hXm).inv
  have hYm' : Measurable fun ω ↦ (1 + X n ω)⁻¹ := hYm.mono (ℱ.le n) le_rfl
  have hYlt : ∀ ω, (1 + X n ω)⁻¹ < ∞ := fun ω ↦ by simp
  have hXlt : ∀ᵐ ω ∂ν, X n ω < ∞ := by
    refine ae_lt_top (hXm.mono (ℱ.le n) le_rfl) ?_
    rw [← setLIntegral_univ, ← hX _ MeasurableSet.univ]
    exact measure_ne_top _ _
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n)
    (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne)
    (fun s _ _ ↦ ?_) (fun s hs _ ↦ ?_) hYm.ennreal_toReal.aestronglyMeasurable
  · refine (Integrable.of_bound hYm'.ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simp)
  have hν : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  rw [Measure.setIntegral_toReal_rnDeriv hν, integral_toReal hYm'.aemeasurable
    (ae_of_all _ hYlt), measureReal_def]
  congr 1
  rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_eq_setLIntegral_mul hXm hX hYm hs,
    ← lintegral_add_left (f := fun ω ↦ (1 + X n ω)⁻¹ * X n ω)
      ((hYm.mul hXm).mono (ℱ.le n) le_rfl), ← setLIntegral_one]
  refine setLIntegral_congr_fun_ae (ℱ.le n s hs) (hXlt.mono fun ω hω _ ↦ ?_)
  rw [← mul_add_one, add_comm (X n ω) 1,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hω.ne⟩)]

/-- Lévy's upward theorem for the density process: `X n` converges almost everywhere for
`μ + ν`, to `G⁻¹ - 1` where `G` is the conditional expectation of `ν.rnDeriv (μ + ν)` given
`⨆ n, ℱ n`. -/
private lemma ae_tendsto_inv_ofReal_condExp_sub_one [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ∀ᵐ ω ∂(μ + ν), Tendsto (fun n ↦ X n ω) atTop (𝓝
      ((ENNReal.ofReal ((μ + ν)[fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal | ⨆ n, ℱ n] ω))⁻¹ - 1)) := by
  filter_upwards [tendsto_ae_condExp (μ := μ + ν) (ℱ := ℱ)
      fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal,
    ae_all_iff.2 fun n ↦ toReal_inv_one_add_ae_eq_condExp (hXm n) (hX n)] with ω hω hv
  have hcont : Continuous fun y : ℝ ↦ (ENNReal.ofReal y)⁻¹ - 1 :=
    (ENNReal.continuous_sub_right 1).comp (continuous_inv.comp ENNReal.continuous_ofReal)
  refine ((hcont.tendsto _).comp (hω.congr fun n ↦ (hv n).symm)).congr fun n ↦ ?_
  rw [Function.comp_apply, ENNReal.ofReal_toReal (by simp), inv_inv,
    ENNReal.add_sub_cancel_left ENNReal.one_ne_top]

/-- When the `ℱ n` generate the σ-algebra, `limsup X n = (ν.rnDeriv (μ + ν))⁻¹ - 1` almost
everywhere for `μ + ν`. -/
private lemma limsup_ae_eq_inv_rnDeriv_sub_one [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    (fun ω ↦ limsup (fun n ↦ X n ω) atTop) =ᵐ[μ + ν]
      fun ω ↦ (ν.rnDeriv (μ + ν) ω)⁻¹ - 1 := by
  have h := ae_tendsto_inv_ofReal_condExp_sub_one hXm hX
  rw [hℱ, condExp_of_stronglyMeasurable le_rfl
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
    (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne)] at h
  filter_upwards [h, Measure.rnDeriv_ne_top ν (μ + ν)] with ω hω hne
  rw [ENNReal.ofReal_toReal hne] at hω
  exact hω.limsup_eq

/-- A density process converges in `ℝ≥0∞` to its `limsup` almost everywhere for `μ + ν`, so
both `μ`- and `ν`-almost everywhere. The filtration need not generate the σ-algebra. -/
theorem ae_tendsto_limsup_of_forall_setLIntegral_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ∀ᵐ ω ∂(μ + ν), Tendsto (fun n ↦ X n ω) atTop (𝓝 (limsup (fun n ↦ X n ω) atTop)) :=
  (ae_tendsto_inv_ofReal_condExp_sub_one hXm hX).mono fun _ h ↦ h.limsup_eq ▸ h

/-- The `limsup` of a density process of `μ` with respect to `ν` is finite `ν`-almost
everywhere. The filtration need not generate the σ-algebra. -/
theorem ae_limsup_lt_top_of_forall_setLIntegral_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ∀ᵐ ω ∂ν, limsup (fun n ↦ X n ω) atTop < ∞ := by
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  have hν : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  set c := (μ + ν)[fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal | ⨆ n, ℱ n] with hc
  -- The conditional density `c` of `ν` given `⨆ n, ℱ n` is positive `ν`-almost everywhere.
  have hS : MeasurableSet[⨆ n, ℱ n] {ω | c ω ≤ 0} :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have h0 : ν {ω | c ω ≤ 0} = 0 := by
    have hint := setIntegral_condExp hle (integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv ν (μ + ν)).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne) hS
    rw [← hc, Measure.setIntegral_toReal_rnDeriv hν] at hint
    have hnonpos : ∫ ω in {ω | c ω ≤ 0}, c ω ∂(μ + ν) ≤ 0 :=
      setIntegral_nonpos (hle _ hS) fun _ h ↦ h
    rw [hint] at hnonpos
    exact (measureReal_eq_zero_iff).1 (le_antisymm hnonpos measureReal_nonneg)
  filter_upwards [hν.ae_le (ae_tendsto_inv_ofReal_condExp_sub_one hXm hX),
    measure_eq_zero_iff_ae_notMem.1 h0] with ω h hpos
  rw [h.limsup_eq]
  exact tsub_le_self.trans_lt (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (not_le.1 hpos)))

/-- The set where the `limsup` of a density process of `μ` with respect to `ν` is infinite is
`ν`-null. -/
private lemma measure_limsup_eq_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ν {ω | limsup (fun n ↦ X n ω) atTop = ∞} = 0 :=
  measure_eq_zero_iff_ae_notMem.2 <|
    (ae_limsup_lt_top_of_forall_setLIntegral_eq hXm hX).mono fun _ h ↦ h.ne

/-- **Lebesgue decomposition along a density process.** If the `ℱ n` generate the σ-algebra and
`X n` is a density of `μ` with respect to `ν` on `ℱ n`, then `X = limsup X n` satisfies
`μ = ν.withDensity X + μ.restrict {X = ∞}`; the second summand is singular with respect to `ν`
by `TauCeti.MeasureTheory.ae_limsup_lt_top_of_forall_setLIntegral_eq`. -/
theorem eq_withDensity_limsup_add_restrict [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ = ν.withDensity (fun ω ↦ limsup (fun n ↦ X n ω) atTop) +
      μ.restrict {ω | limsup (fun n ↦ X n ω) atTop = ∞} := by
  set L := fun ω ↦ limsup (fun n ↦ X n ω) atTop
  have hL : Measurable L := Measurable.limsup fun n ↦ (hXm n).mono (ℱ.le n) le_rfl
  have hG := Measure.measurable_rnDeriv ν (μ + ν)
  have hμ : μ ≪ μ + ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hν : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hsum : ∀ᵐ ω ∂(μ + ν), μ.rnDeriv (μ + ν) ω + ν.rnDeriv (μ + ν) ω = 1 := by
    filter_upwards [Measure.rnDeriv_add' μ ν (μ + ν), Measure.rnDeriv_self (μ + ν)]
      with ω h1 h2
    rw [← Pi.add_apply, ← h1, h2]
  calc μ = (μ + ν).withDensity (μ.rnDeriv (μ + ν)) :=
        (Measure.withDensity_rnDeriv_eq μ _ hμ).symm
    _ = (μ + ν).withDensity (ν.rnDeriv (μ + ν) * L +
          {ω | L ω = ∞}.indicator (μ.rnDeriv (μ + ν))) := by
      refine withDensity_congr_ae ?_
      filter_upwards [limsup_ae_eq_inv_rnDeriv_sub_one hℱ hXm hX, hsum] with ω hLω hsum
      replace hLω : L ω = (ν.rnDeriv (μ + ν) ω)⁻¹ - 1 := hLω
      rw [Pi.add_apply, Pi.mul_apply, hLω]
      rcases eq_or_ne (ν.rnDeriv (μ + ν) ω) 0 with h0 | h0
      · rw [indicator_of_mem (by simp [hLω, h0])]
        simp [h0]
      · have hG1 : ν.rnDeriv (μ + ν) ω ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
        have hS : ω ∉ {ω | L ω = ∞} := by
          simpa [hLω] using ENNReal.sub_ne_top (b := 1) (ENNReal.inv_ne_top.2 h0)
        rw [indicator_of_notMem hS, add_zero, ENNReal.mul_sub fun _ _ ↦ hG1, mul_one,
          ENNReal.mul_inv_cancel h0 hG1, ← hsum, ENNReal.add_sub_cancel_right hG1]
    _ = ν.withDensity L + μ.restrict {ω | L ω = ∞} := by
      rw [withDensity_add_left (hG.mul hL), withDensity_mul _ hG hL,
        withDensity_indicator (s := {ω | L ω = ∞}) (hL (measurableSet_singleton _)),
        ← restrict_withDensity' {ω | L ω = ∞},
        Measure.withDensity_rnDeriv_eq _ _ hν, Measure.withDensity_rnDeriv_eq _ _ hμ]

/-- The restriction of `μ` to the set where the `limsup` of its density process is infinite is
singular with respect to `ν`. -/
private lemma restrict_limsup_eq_top_mutuallySingular [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ.restrict {ω | limsup (fun n ↦ X n ω) atTop = ∞} ⟂ₘ ν := by
  have hS : MeasurableSet {ω | limsup (fun n ↦ X n ω) atTop = ∞} :=
    Measurable.limsup (fun n ↦ (hXm n).mono (ℱ.le n) le_rfl) (measurableSet_singleton _)
  exact ⟨_, hS.compl, by simp [Measure.restrict_apply hS.compl],
    by simpa using measure_limsup_eq_top hXm hX⟩

/-- If the `ℱ n` generate the σ-algebra, the `limsup` of a density process of `μ` with respect
to `ν` is a version of the Radon–Nikodym derivative `μ.rnDeriv ν`, whether or not `μ ≪ ν`. -/
theorem limsup_ae_eq_rnDeriv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    (fun ω ↦ limsup (fun n ↦ X n ω) atTop) =ᵐ[ν] μ.rnDeriv ν :=
  Measure.eq_rnDeriv (Measurable.limsup fun n ↦ (hXm n).mono (ℱ.le n) le_rfl)
    (restrict_limsup_eq_top_mutuallySingular hXm hX)
    ((eq_withDensity_limsup_add_restrict hℱ hXm hX).trans (add_comm _ _))

/-- If the `ℱ n` generate the σ-algebra, the singular part of `μ` with respect to `ν` is the
restriction of `μ` to the set where the `limsup` of its density process is infinite. -/
theorem singularPart_eq_restrict_limsup_eq_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ.singularPart ν = μ.restrict {ω | limsup (fun n ↦ X n ω) atTop = ∞} :=
  (Measure.eq_singularPart (Measurable.limsup fun n ↦ (hXm n).mono (ℱ.le n) le_rfl)
    (restrict_limsup_eq_top_mutuallySingular hXm hX)
    ((eq_withDensity_limsup_add_restrict hℱ hXm hX).trans (add_comm _ _))).symm

/-- `μ ≪ ν` exactly when the set where the `limsup` of the density process is infinite is
`μ`-null. -/
private lemma absolutelyContinuous_iff_measure_limsup_eq_top [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ≪ ν ↔ μ {ω | limsup (fun n ↦ X n ω) atTop = ∞} = 0 := by
  refine ⟨fun h ↦ h (measure_limsup_eq_top hXm hX), fun h ↦ ?_⟩
  rw [eq_withDensity_limsup_add_restrict hℱ hXm hX, Measure.restrict_eq_zero.2 h, add_zero]
  exact withDensity_absolutelyContinuous _ _

/-- `μ ⟂ₘ ν` exactly when the absolutely continuous part `ν.withDensity (limsup X n)` vanishes. -/
private lemma mutuallySingular_iff_withDensity_limsup_eq_zero [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ⟂ₘ ν ↔ ν.withDensity (fun ω ↦ limsup (fun n ↦ X n ω) atTop) = 0 := by
  have hdec := eq_withDensity_limsup_add_restrict hℱ hXm hX
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
      (withDensity_absolutelyContinuous _ _)
      (h.mono (le_of_le_of_eq (Measure.le_add_right le_rfl) hdec.symm) le_rfl)
  · rw [hdec, h, zero_add]
    exact restrict_limsup_eq_top_mutuallySingular hXm hX

/-- **Absolute continuity from a density process.** If the `ℱ n` generate the σ-algebra and
`X n` is a density of `μ` with respect to `ν` on `ℱ n`, then `μ ≪ ν` if and only if
`limsup X n < ∞` `μ`-almost everywhere. -/
theorem absolutelyContinuous_iff_ae_limsup_lt_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ≪ ν ↔ ∀ᵐ ω ∂μ, limsup (fun n ↦ X n ω) atTop < ∞ := by
  rw [absolutelyContinuous_iff_measure_limsup_eq_top hℱ hXm hX, ae_iff]
  simp only [not_lt, top_le_iff]

/-- **Absolute continuity from a density process.** If the `ℱ n` generate the σ-algebra and
`X n` is a density of `μ` with respect to `ν` on `ℱ n`, then `μ ≪ ν` if and only if
`∫⁻ limsup X n ∂ν = μ univ`. -/
theorem absolutelyContinuous_iff_lintegral_limsup_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ≪ ν ↔ ∫⁻ ω, limsup (fun n ↦ X n ω) atTop ∂ν = μ univ := by
  have huniv := congrArg (· univ) (eq_withDensity_limsup_add_restrict hℱ hXm hX)
  simp only [add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at huniv
  have hfin : ∫⁻ ω, limsup (fun n ↦ X n ω) atTop ∂ν ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ univ) (huniv ▸ le_self_add)
  rw [absolutelyContinuous_iff_measure_limsup_eq_top hℱ hXm hX, huniv]
  refine ⟨fun h ↦ by rw [h, add_zero], fun h ↦ (ENNReal.add_right_inj hfin).1 ?_⟩
  rw [add_zero]
  exact h.symm

/-- **Singularity from a density process.** If the `ℱ n` generate the σ-algebra and `X n` is a
density of `μ` with respect to `ν` on `ℱ n`, then `μ ⟂ₘ ν` if and only if `limsup X n = ∞`
`μ`-almost everywhere. -/
theorem mutuallySingular_iff_ae_limsup_eq_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ⟂ₘ ν ↔ ∀ᵐ ω ∂μ, limsup (fun n ↦ X n ω) atTop = ∞ := by
  have hS : MeasurableSet {ω | limsup (fun n ↦ X n ω) atTop = ∞} :=
    Measurable.limsup (fun n ↦ (hXm n).mono (ℱ.le n) le_rfl) (measurableSet_singleton _)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, hS.compl, ae_iff.1 h, by
    simpa using measure_limsup_eq_top hXm hX⟩⟩
  have hμ := eq_withDensity_limsup_add_restrict hℱ hXm hX
  rw [(mutuallySingular_iff_withDensity_limsup_eq_zero hℱ hXm hX).1 h, zero_add] at hμ
  rw [hμ]
  exact ae_restrict_mem hS

/-- **Singularity from a density process.** If the `ℱ n` generate the σ-algebra and `X n` is a
density of `μ` with respect to `ν` on `ℱ n`, then `μ ⟂ₘ ν` if and only if
`∫⁻ limsup X n ∂ν = 0`. -/
theorem mutuallySingular_iff_lintegral_limsup_eq_zero [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ⟂ₘ ν ↔ ∫⁻ ω, limsup (fun n ↦ X n ω) atTop ∂ν = 0 := by
  have hL : Measurable fun ω ↦ limsup (fun n ↦ X n ω) atTop :=
    Measurable.limsup fun n ↦ (hXm n).mono (ℱ.le n) le_rfl
  rw [mutuallySingular_iff_withDensity_limsup_eq_zero hℱ hXm hX, lintegral_eq_zero_iff hL,
    withDensity_eq_zero_iff hL.aemeasurable]

end TauCeti.MeasureTheory
