/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.ContinuousMap
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Schwartz–Bruhat functions in `Lᵖ`

Compactly supported locally constant functions have a canonical realization in `Lᵖ` for
measures finite on compact sets. This map is injective when nonempty open sets have positive
measure. On a Hausdorff space with a basis of compact open sets, its range is dense for finite
`p`, provided the measure is inner regular on sets of finite measure. In particular these
results apply to additive Haar measure on finite-dimensional nonarchimedean vector spaces.

The approximation uses compact open sets between compact sets and their open neighbourhoods,
then Mathlib's `MeasureTheory.MemLp.induction_dense`. This is the test-function inclusion used
to compare smooth representations on Schwartz–Bruhat functions with their `L²` realizations.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, for the Schwartz–Bruhat
  and Hilbert realizations of the Schrödinger model.
-/

public noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal

namespace LocallyConstant.compactlySupported

variable {X E 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [OpensMeasurableSpace X] (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- The canonical `Lᵖ` class of a Schwartz–Bruhat function. -/
def toLp : compactlySupported 𝕜 X E →ₗ[𝕜] Lp E p μ :=
  (CompactlySupportedContinuousMap.toLp p μ 𝕜).comp toCompactlySupportedContinuousMap

/-- The canonical class is represented almost everywhere by the original test function. -/
theorem coeFn_toLp (f : compactlySupported 𝕜 X E) :
    toLp p μ f =ᵐ[μ] (f : LocallyConstant X E) := by
  simpa only [toLp, LinearMap.comp_apply, coe_toCompactlySupportedContinuousMap] using
    CompactlySupportedContinuousMap.coeFn_toLp (p := p) (μ := μ) 𝕜
      (toCompactlySupportedContinuousMap f)

/-- Positive measure on nonempty open sets makes the test-function realization injective. -/
theorem toLp_injective [μ.IsOpenPosMeasure] :
    Function.Injective (toLp (𝕜 := 𝕜) (E := E) p μ) := by
  intro f g h
  exact compactlySupported.coeFn_injective <| Measure.eq_of_ae_eq
    ((coeFn_toLp p μ f).symm.trans ((Lp.ext_iff.mp h).trans (coeFn_toLp p μ g)))
    (f : LocallyConstant X E).continuous (g : LocallyConstant X E).continuous

end LocallyConstant.compactlySupported

namespace MeasureTheory

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [PrespectralSpace X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞}

/-- Approximate an indicator of finite measure by an indicator of a compact open set. -/
theorem exists_compactOpen_eLpNorm_sub_indicator_le (hp : p ≠ ∞) (c : E) {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s < ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : CompactOpens X,
      eLpNorm ((K : Set X).indicator (fun _ ↦ c) - s.indicator (fun _ ↦ c)) p μ ≤ ε := by
  obtain ⟨η, hη0, hη⟩ := exists_eLpNorm_indicator_le (μ := μ) hp c hε
  have hhalf : (η : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.half_pos (by exact_mod_cast hη0.ne')).ne'
  obtain ⟨L, hLs, hLc, hLcl, hL⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs.ne hhalf
  obtain ⟨U, hLU, hUo, hU⟩ := hLc.exists_isOpen_lt_add (μ := μ) hhalf
  obtain ⟨K, hKc, hKo, hLK, hKU⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hLc hUo hLU
  have hUK : μ (U \ L) < η / 2 := measure_sdiff_lt_of_lt_add hLcl.nullMeasurableSet hLU
    (ne_top_of_le_ne_top hμs.ne (measure_mono hLs)) hU
  let K' : CompactOpens X := { carrier := K, isOpen' := hKo, isCompact' := hKc }
  refine ⟨K', (eLpNorm_mono
    ((aestronglyMeasurable_const.indicator hKo.measurableSet).sub
      (aestronglyMeasurable_const.indicator hs)) fun x ↦ ?_).trans
        (hη ((U \ L) ∪ (s \ L)) ?_
          (((hUo.measurableSet.diff hLcl.measurableSet).union
            (hs.diff hLcl.measurableSet)).nullMeasurableSet))⟩
  · by_cases hxL : x ∈ L
    · simp [Set.indicator_of_mem, hLK hxL, hLs hxL]
    · by_cases hxK : x ∈ K
      · have hxU := hKU hxK
        by_cases hxs : x ∈ s <;> simp [hxK, hxs, hxL, hxU]
      · by_cases hxs : x ∈ s <;> simp [hxK, hxs, hxL]
  · exact (measure_union_le _ _).trans <| by
      simpa only [ENNReal.add_halves] using add_le_add hUK.le hL.le

/-- Schwartz–Bruhat functions approximate every `ℒp` function for finite `p` on a Hausdorff
space with a compact open basis and a measure inner regular on sets of finite measure. -/
theorem MemLp.exists_isLocallyConstant_hasCompactSupport_eLpNorm_sub_le (hp : p ≠ ∞)
    {f : X → E} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → E, eLpNorm (f - g) p μ ≤ ε ∧ IsLocallyConstant g ∧ HasCompactSupport g := by
  refine hf.induction_dense hp (fun g ↦ IsLocallyConstant g ∧ HasCompactSupport g) ?_ ?_ hε
  · intro c s hs hμs δ hδ
    obtain ⟨K, hK⟩ := exists_compactOpen_eLpNorm_sub_indicator_le hp c hs hμs hδ
    refine ⟨(K : Set X).indicator (fun _ ↦ c), hK, ?_, ?_⟩
    · exact ((LocallyConstant.const X c).indicator K.toClopens.isClopen).isLocallyConstant
    · exact HasCompactSupport.intro' K.isCompact K.isCompact.isClosed fun x hx ↦
        Set.indicator_of_notMem hx _
  · intro f g hf hg
    exact ⟨hf.1.comp₂ hg.1 (· + ·), hf.2.add hg.2⟩

end MeasureTheory

namespace LocallyConstant.compactlySupported

variable {X E 𝕜 : Type*} [TopologicalSpace X] [T2Space X] [PrespectralSpace X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop]

/-- Schwartz–Bruhat functions have dense image in `Lᵖ` for `1 ≤ p < ∞`. -/
theorem denseRange_toLp (hp : p ≠ ∞) :
    DenseRange (toLp (𝕜 := 𝕜) (E := E) p μ) := by
  refine Metric.denseRange_iff.mpr fun u r hr ↦ ?_
  obtain ⟨f, hf, hfc, hfs⟩ := (Lp.memLp u)
    |>.exists_isLocallyConstant_hasCompactSupport_eLpNorm_sub_le hp
      (ENNReal.ofReal_pos.mpr (half_pos hr)).ne'
  let φ : compactlySupported 𝕜 X E := ⟨⟨f, hfc⟩, mem_compactlySupported.mpr hfs⟩
  refine ⟨φ, ?_⟩
  rw [Lp.dist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub (coeFn_toLp p μ φ))]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hf).trans_lt (half_lt_self hr)

end LocallyConstant.compactlySupported
