/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Joint tails of finite families

For finitely many measurable functions on an arbitrary measure space, finiteness of the
integral of the largest distribution function gives a σ-finite carrier for their extended
norms. Minkowski's inequality on that carrier bounds the spatial `L^q` norm of a tail integral
under any probability on the finite index set by the joint tail integral. This permits
function-coefficient estimates without a σ-finiteness assumption on the spatial measure.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The superlevel measure of a countable measurable family is jointly measurable in the level
and the spatial parameter, for an s-finite measure on the index type. -/
theorem measurable_measure_setOf_lt {ι Ω ε : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] [MeasurableSpace ε] [TopologicalSpace ε]
    [ContinuousENorm ε] [OpensMeasurableSpace ε] (ρ : Measure ι) [SFinite ρ]
    {g : ι → Ω → ε} (hg : ∀ i, Measurable (g i)) :
    Measurable fun p : ℝ × Ω ↦ ρ {i | ENNReal.ofReal p.1 < ‖g i p.2‖ₑ} := by
  have hset : MeasurableSet {p : (ℝ × Ω) × ι |
      ENNReal.ofReal p.1.1 < ‖g p.2 p.1.2‖ₑ} :=
    measurableSet_lt ((ENNReal.measurable_ofReal.comp measurable_fst).comp measurable_fst)
      (measurable_from_prod_countable_left fun i ↦ (hg i).eNorm.comp measurable_snd)
  exact measurable_measure_prodMk_left hset

end MeasureTheory.Measure

namespace TauCeti

variable {ι Ω ε : Type*} [MeasurableSpace Ω] [MeasurableSpace ε] [TopologicalSpace ε]
  [ContinuousENorm ε] [OpensMeasurableSpace ε] {μ : Measure Ω} {q : ℝ}

/-- Finiteness of the joint tail integral gives a σ-finite carrier for the extended norms of the
coefficients. -/
theorem sigmaFinite_restrict_iSup_eNorm_pos [Finite ι] (hq : 0 < q)
    {g : ι → Ω → ε} (hg : ∀ i, Measurable (g i))
    (hJ : ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) ≠ ∞) :
    SigmaFinite (μ.restrict {w | 0 < ⨆ i, ‖g i w‖ₑ}) := by
  let u : Ω → ℝ≥0∞ := fun w ↦ ⨆ i, ‖g i w‖ₑ
  -- Every superlevel set of positive height has finite measure, since `t ↦ maxᵢ μ {|gᵢ| > t}`
  -- decreases and its power has finite integral.
  have hfin (t : ℝ) (ht : 0 < t) : (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ≠ ∞ := by
    intro htop
    refine hJ (eq_top_iff.2 ((le_of_eq ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0))))
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ∞) fun s hs ↦ ?_, setLIntegral_const]
    · simp [ht]
    have : (⨆ i, μ {w | ENNReal.ofReal s < ‖g i w‖ₑ}) = ∞ := eq_top_iff.2 (htop ▸ iSup_mono
      fun i ↦ measure_mono fun w hw ↦ (ENNReal.ofReal_le_ofReal hs.2).trans_lt hw)
    simp [this, hq]
  refine sigmaFinite_restrict_pos_of_measure_lt_ne_top
    (Measurable.iSup fun i ↦ (hg i).eNorm).aemeasurable fun n ↦ ?_
  have hc : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  have hlevel : {w | ((n : ℝ≥0∞) + 1)⁻¹ < u w} =
      ⋃ i ∈ (univ : Set ι), {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g i w‖ₑ} := by
    simp only [hc, u, lt_iSup_iff, ofPred_exists, biUnion_univ]
  rw [hlevel]
  exact measure_biUnion_ne_top finite_univ fun i _ ↦
    ne_top_of_le_ne_top (hfin ((n : ℝ) + 1)⁻¹ (by positivity))
      (le_iSup (fun j ↦ μ {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g j w‖ₑ}) i)

end TauCeti

namespace MeasureTheory.Measure

variable {ι Ω ε : Type*} [MeasurableSpace Ω] [MeasurableSpace ε] [TopologicalSpace ε]
  [ContinuousENorm ε] [OpensMeasurableSpace ε] {μ : Measure Ω} {q : ℝ}

/-- **Minkowski's inequality in the level variable**, for an arbitrary spatial measure.
For a probability `ρ` on the index set and measurable coefficient functions `gᵢ`,
the `L^q` norm of
`w ↦ ∫₀^∞ ρ {i | |gᵢ(w)| > t} ^ (1 / q) dt` is at most `∫₀^∞ maxᵢ μ {|gᵢ| > t} ^ (1 / q) dt`. -/
theorem eLpNorm_setLIntegral_measure_le [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (ρ : Measure ι) [IsProbabilityMeasure ρ]
    (hq : 1 ≤ q) {g : ι → Ω → ε} (hg : ∀ i, Measurable (g i)) :
    eLpNorm (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q))
        (.ofReal q) μ ≤
      ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) := by
  classical
  by_cases hJ : ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) = ∞
  · rw [hJ]; exact le_top
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let u : Ω → ℝ≥0∞ := fun w ↦ ⨆ i, ‖g i w‖ₑ
  have := TauCeti.sigmaFinite_restrict_iSup_eNorm_pos hq0 hg hJ
  let F : ℝ × Ω → ℝ≥0∞ := fun p ↦ ρ {i | ENNReal.ofReal p.1 < ‖g i p.2‖ₑ} ^ (1 / q)
  have hF : Measurable F := (ρ.measurable_measure_setOf_lt hg).pow_const _
  have hlevm : Measurable fun t ↦ eLpNorm (fun w ↦ F (t, w)) (.ofReal q) μ := by
    refine Antitone.measurable fun t s hts ↦
      eLpNorm_mono_eNorm (hF.of_uncurry_left (f := fun t w ↦ F (t, w))).aestronglyMeasurable
        fun w ↦ ?_
    exact ENNReal.rpow_le_rpow (measure_mono fun i hi ↦
      (ENNReal.ofReal_le_ofReal hts).trans_lt hi) (by positivity)
  have hsupp : Function.support F ⊆ univ ×ˢ {w | 0 < u w} := by
    refine fun ⟨t, w⟩ hw ↦ ⟨mem_univ _, ?_⟩
    by_contra h0
    have hzero (i : ι) : ‖g i w‖ₑ = 0 :=
      le_antisymm ((le_iSup (fun j ↦ ‖g j w‖ₑ) i).trans (not_lt.1 h0)) zero_le
    simp [F, hzero, hq0] at hw
  have hswap := TauCeti.eLpNorm_eLpNorm_swap_le_of_support_subset
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ) (p := 1) (q := .ofReal q)
    hF.stronglyMeasurable hsupp (by simpa using ENNReal.ofReal_le_ofReal hq)
    ENNReal.ofReal_ne_top
  rw [eLpNorm_one_eq_lintegral_eNorm hlevm.aestronglyMeasurable] at hswap
  refine (le_of_eq ?_).trans (hswap.trans (lintegral_mono fun t ↦ ?_))
  · congr 1
    funext w
    rw [eLpNorm_one_eq_lintegral_eNorm
      (hF.of_uncurry_right (f := fun t w ↦ F (t, w))).aestronglyMeasurable]
    simp [F]
  -- At each level, `ρ` averages the distribution functions of the `gᵢ`.
  rw [eNorm_eq_self]
  have hInd (i : ι) : Measurable
      ({w | ENNReal.ofReal t < ‖g i w‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_lt measurable_const (hg i).eNorm)
  have h := eLpNorm_eLpNorm_le_iSup (μ := μ) ρ hq0 (fun i ↦ (hInd i).aestronglyMeasurable)
  have heq (w : Ω) : (fun i ↦
      {w | ENNReal.ofReal t < ‖g i w‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) w) =
      {i | ENNReal.ofReal t < ‖g i w‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext i
    simp only [Set.indicator_apply, mem_ofPred_eq]
  simp_rw [heq, eLpNorm_indicator_const (μ := ρ)
    (s := {i | ENNReal.ofReal t < ‖g i _‖ₑ}) (Set.toFinite _).measurableSet.nullMeasurableSet
    (by positivity : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top] at h
  simp_rw [eLpNorm_indicator_const
    (measurableSet_lt measurable_const (hg _).eNorm).nullMeasurableSet
    (by positivity : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top] at h
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]
  simpa only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hq0.le, F] using h

end MeasureTheory.Measure
