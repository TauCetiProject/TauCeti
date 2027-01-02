/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CountableFamily
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalEstimates
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Joint tails of countable families

For a countable family `g` of functions on an arbitrary measure space, finiteness of the joint
tail integral `∫₀^∞ (supᵢ μ{‖gᵢ‖ₑ > t})^(1/q) dt` gives a σ-finite carrier for their extended
norms, with no measurability assumption (`TauCeti.sigmaFinite_restrict_iSup_eNorm_pos`). For
families with a.e. measurable extended norms, Minkowski's inequality on that carrier bounds the
spatial `L^q` norm of a tail integral under any probability on the countable index set by the
joint tail integral. This permits function-coefficient estimates without a σ-finiteness
assumption on the spatial measure.

The joint integral dominates every individual spatial norm, with constant one
(`TauCeti.iSup_eLpNorm_le_setLIntegral_iSup_measure`).
Indicators of sets of measure at most `b` with a common value `a` have joint tail integral at most
`‖a‖ₑ * b ^ (1 / q)` (`TauCeti.setLIntegral_iSup_measure_indicator_le`).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The superlevel measure of a countable family with measurable extended norms is jointly
measurable in the level and the spatial parameter, for any measure on the index type. -/
theorem measurable_measure_setOf_lt {ι Ω ε : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] [ENorm ε] (ρ : Measure ι)
    {g : ι → Ω → ε} (hg : ∀ i, Measurable (fun w ↦ ‖g i w‖ₑ)) :
    Measurable fun p : ℝ × Ω ↦ ρ {i | ENNReal.ofReal p.1 < ‖g i p.2‖ₑ} := by
  have hset : MeasurableSet {p : (ℝ × Ω) × ι |
      ENNReal.ofReal p.1.1 < ‖g p.2 p.1.2‖ₑ} :=
    measurableSet_lt ((ENNReal.measurable_ofReal.comp measurable_fst).comp measurable_fst)
      (measurable_from_prod_countable_left fun i ↦ (hg i).comp measurable_snd)
  exact measurable_measure_prodMk_left hset

end MeasureTheory.Measure

namespace TauCeti

variable {ι Ω ε : Type*} [MeasurableSpace Ω] [ENorm ε] {μ : Measure Ω} {q : ℝ}

/-- Finiteness of the joint tail integral of a countable family gives a σ-finite carrier for
the extended norms of the coefficients, without a measurability assumption. -/
theorem sigmaFinite_restrict_iSup_eNorm_pos [Countable ι] (hq : 0 < q)
    {g : ι → Ω → ε}
    (hJ : ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) ≠ ∞) :
    SigmaFinite (μ.restrict {w | 0 < ⨆ i, ‖g i w‖ₑ}) := by
  -- Every superlevel set of positive height has finite measure, since `t ↦ supᵢ μ {|gᵢ| > t}`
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
  have hc (n : ℕ) : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  have hσ (i : ι) : SigmaFinite (μ.restrict {w | 0 < ‖g i w‖ₑ}) := by
    refine sigmaFinite_restrict_pos_of_measure_lt_ne_top fun n ↦ ?_
    rw [hc]
    exact ((le_iSup (fun i ↦ μ {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g i w‖ₑ}) i).trans_lt
      (hfin ((n : ℝ) + 1)⁻¹ (by positivity)).lt_top).ne
  have hlevel : {w | 0 < ⨆ i, ‖g i w‖ₑ} = ⋃ i, {w | 0 < ‖g i w‖ₑ} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, lt_iSup_iff]
  rw [hlevel]
  infer_instance

/-- Indicators of sets of measure at most `b` with a common value `a` have joint tail integral at
most `‖a‖ₑ * b ^ (1 / q)`. The family may be indexed by any type. -/
theorem setLIntegral_iSup_measure_indicator_le {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] (hq : 0 < q)
    {b : ℝ≥0∞} {s : ι → Set Ω} (hs : ∀ i, μ (s i) ≤ b) (a : F) :
    ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖(s i).indicator (fun _ ↦ a) w‖ₑ}) ^
      (1 / q) ≤ ‖a‖ₑ * b ^ (1 / q) := by
  have hpt (t : ℝ) :
      (⨆ i, μ {w | ENNReal.ofReal t < ‖(s i).indicator (fun _ ↦ a) w‖ₑ}) ^ (1 / q) ≤
        ({t : ℝ | ENNReal.ofReal t < ‖a‖ₑ}).indicator (fun _ ↦ b ^ (1 / q)) t := by
    by_cases hta : ENNReal.ofReal t < ‖a‖ₑ
    · rw [indicator_of_mem hta]
      refine ENNReal.rpow_le_rpow (iSup_le fun i ↦ (measure_mono fun w hw ↦ ?_).trans (hs i))
        (by positivity)
      by_contra hwi
      simp [indicator_of_notMem hwi] at hw
    · rw [indicator_of_notMem hta]
      have hzero (i : ι) : μ {w | ENNReal.ofReal t < ‖(s i).indicator (fun _ ↦ a) w‖ₑ} = 0 := by
        refine measure_mono_null (fun w hw ↦ hta ?_) measure_empty
        by_cases hwi : w ∈ s i
        · simpa only [mem_ofPred_eq, indicator_of_mem hwi] using hw
        · simp [indicator_of_notMem hwi] at hw
      simp [hzero, hq]
  calc ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t <
        ‖(s i).indicator (fun _ ↦ a) w‖ₑ}) ^ (1 / q)
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ({t : ℝ | ENNReal.ofReal t < ‖a‖ₑ}).indicator (fun _ ↦ b ^ (1 / q)) t :=
        setLIntegral_mono' measurableSet_Ioi (fun t _ ↦ hpt t)
    _ = ‖a‖ₑ * b ^ (1 / q) := by
        have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < ‖a‖ₑ} :=
          measurableSet_lt ENNReal.measurable_ofReal measurable_const
        rw [lintegral_indicator_const hm, ENNReal.volume_restrict_Ioi_setOf_ofReal_lt, mul_comm]

end TauCeti

namespace MeasureTheory.Measure

variable {ι Ω ε : Type*} [MeasurableSpace Ω] [ENorm ε] {μ : Measure Ω} {q : ℝ}

/-- **Minkowski's inequality in the level variable**, for an arbitrary spatial measure.
For a probability `ρ` on the index set and coefficient functions `gᵢ` with a.e. measurable
extended norms, the `L^q` norm of
`w ↦ ∫₀^∞ ρ {i | |gᵢ(w)| > t} ^ (1 / q) dt` is at most `∫₀^∞ supᵢ μ {|gᵢ| > t} ^ (1 / q) dt`
for a countable family. -/
theorem eLpNorm_setLIntegral_measure_le [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (ρ : Measure ι) [IsProbabilityMeasure ρ]
    (hq : 1 ≤ q) {g : ι → Ω → ε} (hg : ∀ i, AEMeasurable (fun w ↦ ‖g i w‖ₑ) μ) :
    eLpNorm (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q))
        (.ofReal q) μ ≤
      ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) := by
  classical
  -- All expressions depend only on the extended norms; choose measurable representatives here.
  let v : ι → Ω → ℝ≥0∞ := fun i ↦ (hg i).mk (fun w ↦ ‖g i w‖ₑ)
  have hv (i : ι) : Measurable (v i) := (hg i).measurable_mk
  have hgv : ∀ᵐ w ∂μ, ∀ i, ‖g i w‖ₑ = v i w := ae_all_iff.2 fun i ↦ (hg i).ae_eq_mk
  have htail (t : ℝ) (i : ι) :
      μ {w | ENNReal.ofReal t < ‖g i w‖ₑ} = μ {w | ENNReal.ofReal t < v i w} :=
    measure_congr (hgv.mono fun w hw ↦ (congrArg (fun a ↦ ENNReal.ofReal t < a) (hw i)).to_iff)
  have hnorm : (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q)) =ᵐ[μ]
      fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < v i w} ^ (1 / q) :=
    hgv.mono fun w hw ↦ by simp only [hw]
  rw [eLpNorm_congr_ae hnorm]
  simp only [htail]
  by_cases hJ : ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < v i w}) ^ (1 / q) = ∞
  · rw [hJ]; exact le_top
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let u : Ω → ℝ≥0∞ := fun w ↦ ⨆ i, v i w
  have := TauCeti.sigmaFinite_restrict_iSup_eNorm_pos (μ := μ) (g := v) hq0
    (by simpa only [eNorm_eq_self] using hJ)
  let F : ℝ × Ω → ℝ≥0∞ := fun p ↦ ρ {i | ENNReal.ofReal p.1 < v i p.2} ^ (1 / q)
  have hF : Measurable F :=
    (ρ.measurable_measure_setOf_lt (fun i ↦ (hv i).eNorm)).pow_const (1 / q)
  have hlevm : Measurable fun t ↦ eLpNorm (fun w ↦ F (t, w)) (.ofReal q) μ := by
    refine Antitone.measurable fun t s hts ↦
      eLpNorm_mono_eNorm (hF.of_uncurry_left (f := fun t w ↦ F (t, w))).aestronglyMeasurable
        fun w ↦ ?_
    exact ENNReal.rpow_le_rpow (measure_mono fun i hi ↦
      (ENNReal.ofReal_le_ofReal hts).trans_lt hi) (by positivity)
  have hsupp : Function.support F ⊆ univ ×ˢ {w | 0 < u w} := by
    refine fun ⟨t, w⟩ hw ↦ ⟨mem_univ _, ?_⟩
    by_contra h0
    have hzero (i : ι) : v i w = 0 :=
      le_antisymm ((le_iSup (fun j ↦ v j w) i).trans (not_lt.1 h0)) zero_le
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
  · rw [eNorm_eq_self]
    simpa only [F, Set.mem_ofPred_eq] using eLpNorm_measure_setOf_mem_rpow_le_iSup (μ := μ) ρ hq0
      (s := fun i ↦ {w | ENNReal.ofReal t < v i w})
      (fun i ↦ (measurableSet_lt measurable_const (hv i)).nullMeasurableSet)

end MeasureTheory.Measure

namespace TauCeti

/-- The joint tail integral dominates each individual `L^q` norm, with constant one.
The coefficient family and the spatial measure are arbitrary. -/
theorem iSup_eLpNorm_le_setLIntegral_iSup_measure {ι Ω ε : Type*} [MeasurableSpace Ω]
    [TopologicalSpace ε] [ContinuousENorm ε] {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q)
    {g : ι → Ω → ε} (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    ⨆ i, eLpNorm (g i) (.ofReal q) μ ≤
      ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) := by
  refine iSup_le fun i ↦ ?_
  have hq0 := zero_lt_one.trans_le hq
  -- Apply the joint tail inequality to one coordinate with unit mass.
  have h := Measure.eLpNorm_setLIntegral_measure_le (μ := μ) (Measure.dirac ()) hq
    (g := fun _ ↦ g i) (fun _ ↦ (hg i).eNorm)
  have heq (w : Ω) : ∫⁻ t in Ioi (0 : ℝ),
      Measure.dirac () {_j : Unit | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q) = ‖g i w‖ₑ := by
    have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < ‖g i w‖ₑ} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    refine Eq.trans ?_ (ENNReal.volume_restrict_Ioi_setOf_ofReal_lt ‖g i w‖ₑ)
    rw [← lintegral_indicator_one hm]
    apply lintegral_congr
    intro t
    by_cases ht : ENNReal.ofReal t < ‖g i w‖ₑ
    · simp [ht]
    · simp [ht, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq0)]
  simp only [heq, eLpNorm_eNorm _ (hg i), iSup_const] at h
  exact h.trans (lintegral_mono fun t ↦ ENNReal.rpow_le_rpow
    (le_iSup (fun j ↦ μ {w | ENNReal.ofReal t < ‖g j w‖ₑ}) i) (by positivity))

end TauCeti
