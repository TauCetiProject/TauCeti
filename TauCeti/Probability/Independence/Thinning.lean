/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Thinning by an independent uniform variable

Let `ν` be the law of `Y` on an event `E` and let `q ≤ 1` be measurable. On the part of `E` where
an independent uniform variable is less than `q (Y)`, the law of `Y` has density `q` relative to `ν`
(`TauCeti.Probability.map_restrict_inter_setOf_lt_toReal`). If `q = dρ/dν` with `ρ ≤ ν`, it is `ρ`
(`TauCeti.Probability.map_restrict_inter_setOf_lt_rnDeriv`), as in rejection sampling.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace S] {μ : Measure Ω} {Y : Ω → S}
  {V : Ω → ℝ} {E : Set Ω}

/-- **Thinning by an independent uniform variable.** Let the event `E` and the variable `Y` be known
to `m`, let `V` be uniform on `[0, 1]` and independent of `m`, and let `q` be measurable and at most
`1` almost everywhere for the law `ν` of `Y` on `E`. On the outcomes of `E` with `V < q (Y)`, the
law of `Y` is the measure with density `q` relative to `ν`. -/
theorem map_restrict_inter_setOf_lt_toReal (hm : m ≤ mΩ) (hY : Measurable[m] Y) (hV : Measurable V)
    (hlaw : HasLaw V (uniformMeasure 0 1) μ)
    (hind : Indep m (MeasurableSpace.comap V inferInstance) μ) (hE : MeasurableSet[m] E)
    {q : S → ℝ≥0∞} (hq : Measurable q) (hq1 : ∀ᵐ y ∂(μ.restrict E).map Y, q y ≤ 1) :
    (μ.restrict (E ∩ {ω | V ω < (q (Y ω)).toReal})).map Y =
      ((μ.restrict E).map Y).withDensity q := by
  have : IsProbabilityMeasure μ := hlaw.isProbabilityMeasure_iff.2 inferInstance
  have hY' : Measurable Y := hY.mono hm le_rfl
  ext B hB
  let A : Set (S × ℝ) := Prod.fst ⁻¹' B ∩ {p | p.2 < (q p.1).toReal}
  have hA : MeasurableSet A := (measurable_fst hB).inter
    (measurableSet_lt measurable_snd (hq.ennreal_toReal.comp measurable_fst))
  -- The section of `A` at `y ∈ B` has uniform probability `q y ≤ 1`.
  have hU : ∀ᵐ y ∂(μ.restrict E).map Y, uniformMeasure 0 1 (Prod.mk y ⁻¹' A) = B.indicator q y := by
    filter_upwards [hq1] with y hy
    by_cases hyB : y ∈ B
    · have hpre : Prod.mk y ⁻¹' A = Iio (q y).toReal := by ext v; simp [A, hyB]
      simp [hpre, uniformMeasure_Iio zero_le_one (ENNReal.toReal_mono ENNReal.one_ne_top hy), hyB,
        ne_top_of_le_ne_top ENNReal.one_ne_top hy]
    · simp [A, hyB, preimage_preimage]
  have hset : Y ⁻¹' B ∩ (E ∩ {ω | V ω < (q (Y ω)).toReal}) = (fun ω ↦ (Y ω, V ω)) ⁻¹' A ∩ E := by
    ext; simp [A, and_assoc, and_comm (a := _ ∈ E)]
  calc _ = (μ.restrict E).map (fun ω ↦ (Y ω, V ω)) A := by
        rw [Measure.map_apply hY' hB, Measure.restrict_apply (hY' hB), hset,
          Measure.map_apply (hY'.prodMk hV) hA, Measure.restrict_apply (hY'.prodMk hV hA)]
    _ = ((μ.restrict E).map Y).prod (uniformMeasure 0 1) A := by
        rw [map_restrict_prodMk_eq_prod_of_indep hm hY hV hind.symm hE, hlaw.map_eq]
    _ = ∫⁻ y, uniformMeasure 0 1 (Prod.mk y ⁻¹' A) ∂(μ.restrict E).map Y := Measure.prod_apply hA
    _ = _ := by rw [lintegral_congr_ae hU, lintegral_indicator hB, withDensity_apply _ hB]

/-- **Thinning to a given law.** Let the event `E` and the variable `Y` be known to `m`, let `V` be
uniform on `[0, 1]` and independent of `m`, and let `ρ` be at most the law `ν` of `Y` on `E`. On the
outcomes of `E` with `V < (dρ/dν)(Y)`, the law of `Y` is `ρ`. -/
theorem map_restrict_inter_setOf_lt_rnDeriv (hm : m ≤ mΩ) (hY : Measurable[m] Y) (hV : Measurable V)
    (hlaw : HasLaw V (uniformMeasure 0 1) μ)
    (hind : Indep m (MeasurableSpace.comap V inferInstance) μ) (hE : MeasurableSet[m] E)
    {ρ : Measure S} (hρ : ρ ≤ (μ.restrict E).map Y) :
    (μ.restrict (E ∩ {ω | V ω < (ρ.rnDeriv ((μ.restrict E).map Y) (Y ω)).toReal})).map Y = ρ := by
  have : IsProbabilityMeasure μ := hlaw.isProbabilityMeasure_iff.2 inferInstance
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hρ
  rw [map_restrict_inter_setOf_lt_toReal hm hY hV hlaw hind hE (ρ.measurable_rnDeriv _)
    (Measure.rnDeriv_le_one_of_le hρ), Measure.withDensity_rnDeriv_eq _ _ hρ.absolutelyContinuous]

end TauCeti.Probability
