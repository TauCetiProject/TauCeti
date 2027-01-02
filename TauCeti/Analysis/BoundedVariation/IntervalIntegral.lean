/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Bounded variation and interval integrals

A function of bounded variation on `[a, b]` with values in a normed group is interval integrable
(`BoundedVariationOn.intervalIntegrable`, in `Mathlib.Analysis.BoundedVariation`). Here we bound
the distance between such a function and its mean on `[a, b]` by its variation there, and record
that a function of locally bounded variation on an open set is locally integrable there.
On a linear order, a function of bounded variation on `[a, b]` is integrable there for any measure
giving `[a, b]` finite mass. We also prove local integrability along a set of full measure
(`LocallyBoundedVariationOn.locallyIntegrable_of_ae_mem`).

## Main results

* `BoundedVariationOn.norm_sub_inv_smul_integral_le`: for `f : ℝ → E` with `E` a real Banach
  space, `a < b` and `y ∈ [a, b]`, `‖f y - (b - a)⁻¹ • ∫_a^b f‖ ≤ eVariationOn f [a, b]`.
* `BoundedVariationOn.intervalIntegrable_comp_of_antitoneOn`: if `f` has bounded variation on `s`
  and `φ` is antitone from `[a, b]` to `s`, then `f ∘ φ` is integrable on `[a, b]`.
* `LocallyBoundedVariationOn.locallyIntegrableOn`: a function of locally bounded variation on an
  open set `s` is locally integrable on `s`.
* `BoundedVariationOn.integrableOn_Icc`: a function of bounded variation on `[a, b]` is integrable
  on `[a, b]` for a measure giving it finite mass.
-/

public section

open Set

/-- On an interval `[a, b]`, a function of bounded variation with values in a real Banach space
differs from its mean by at most its variation. -/
theorem BoundedVariationOn.norm_sub_inv_smul_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b y : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hab : a < b) (hy : y ∈ Icc a b) :
    ‖f y - (b - a)⁻¹ • ∫ t in a..b, f t‖ ≤ (eVariationOn f (Icc a b)).toReal :=
  -- Every value `f t - f y` with `t ∈ (a, b]` is bounded by the variation on `[a, b]`.
  TauCeti.intervalIntegral.norm_sub_inv_smul_integral_le hab
    (hf.intervalIntegrable (by rw [uIcc_of_le hab.le])) fun t ht ↦ by
      rw [← dist_eq_norm, dist_edist]
      exact ENNReal.toReal_mono hf (eVariationOn.edist_le f (Ioc_subset_Icc_self ht) hy)

/-- If `f` with values in a normed group has bounded variation on `s`, and `φ` is antitone on
`uIcc a b` and maps it into `s`, then `f ∘ φ` is integrable there for a locally finite measure. -/
theorem BoundedVariationOn.intervalIntegrable_comp_of_antitoneOn {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {f : α → E} {φ : ℝ → α} {s : Set α} {a b : ℝ}
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ]
    (hf : BoundedVariationOn f s) (hφ : AntitoneOn φ (uIcc a b)) (hmap : MapsTo φ (uIcc a b) s) :
    IntervalIntegrable (f ∘ φ) μ a b :=
  BoundedVariationOn.intervalIntegrable
    (ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_antitoneOn f φ hφ hmap)) subset_rfl

/-- A function of locally bounded variation on an open set `s`, with values in a normed group, is
locally integrable on `s` for a locally finite measure. -/
theorem LocallyBoundedVariationOn.locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {s : Set ℝ} {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ]
    (hf : LocallyBoundedVariationOn f s) (hs : IsOpen s) :
    MeasureTheory.LocallyIntegrableOn f s μ := fun x hx ↦ by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  rw [Real.closedBall_eq_Icc] at hsub
  have hle : x - ε ≤ x + ε := by linarith
  exact ⟨Ioc (x - ε) (x + ε),
    mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds (by linarith) (by linarith)),
    ((hf _ _ (hsub (left_mem_Icc.mpr hle)) (hsub (right_mem_Icc.mpr hle))).intervalIntegrable
      (by simpa only [uIcc_of_le hle] using subset_inter hsub subset_rfl)).1⟩

open MeasureTheory
open scoped ENNReal

/-- A function of bounded variation on `[a, b]` is integrable on `[a, b]` for every measure which
gives `[a, b]` finite mass. No regularity of the function outside `[a, b]` is required. -/
theorem BoundedVariationOn.integrableOn_Icc {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    [SecondCountableTopologyEither α E] {f : α → E} {a b : α} {μ : Measure α}
    (hf : BoundedVariationOn f (Icc a b)) (hμ : μ (Icc a b) ≠ ∞) : IntegrableOn f (Icc a b) μ := by
  rcases le_or_gt a b with hab | hba
  swap
  · simp [Icc_eq_empty_of_lt hba]
  have : IsFiniteMeasure (μ.restrict (Icc a b)) := isFiniteMeasure_restrict.2 hμ
  have hf' : BoundedVariationOn (IccExtend hab (f ∘ Subtype.val)) univ :=
    (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  -- Integrate the extension against the trace of the measure on the Borel σ-algebra.
  have hint : Integrable (IccExtend hab (f ∘ Subtype.val)) (μ.restrict (Icc a b)) := by
    have hle : borel α ≤ ‹MeasurableSpace α› := OpensMeasurableSpace.borel_le
    refine integrable_of_integrable_trim hle ?_
    let : MeasurableSpace α := borel α
    have : BorelSpace α := ⟨rfl⟩
    exact hf'.integrable
  exact hint.congr
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ IccExtend_of_mem hab _ hx)

namespace LocallyBoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E]

/-- A function on the line of locally bounded variation along a set `S` of full measure is locally
integrable. -/
theorem locallyIntegrable_of_ae_mem {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {H : ℝ → E} {S : Set ℝ} (hH : LocallyBoundedVariationOn H S)
    (hS : ∀ᵐ x ∂μ, x ∈ S) : LocallyIntegrable H μ := by
  obtain ⟨x₀, hx₀⟩ := (Measure.dense_of_ae hS).nonempty
  -- `H` is continuous along `S` outside a countable set `N`, as its variation function is.
  set N := {x ∈ S | ¬ContinuousWithinAt H S x}
  have hN : N.Countable := by
    have h := (variationOnFromTo.monotoneOn hH hx₀).countable_not_continuousWithinAt
    refine h.mono ?_
    rintro x ⟨hxS, hx⟩
    exact ⟨hxS, fun h' ↦
      hx ((hH.continuousWithinAt_variationOnFromTo_iff hx₀ hxS).1 h')⟩
  have hc : ContinuousOn H (S \ N) := fun x hx ↦
    (not_not.1 fun h ↦ hx.2 ⟨hx.1, h⟩ : ContinuousWithinAt H S x).mono sdiff_subset
  have hm : AEStronglyMeasurable H μ := by
    rw [← Measure.restrict_univ (μ := μ), ← union_compl_self N, aestronglyMeasurable_union_iff]
    constructor
    · have := hN.to_subtype
      rw [aestronglyMeasurable_restrict_iff_comap_subtypeVal hN.measurableSet]
      exact .of_discrete
    · exact hc.comp_aestronglyMeasurable aestronglyMeasurable_id
        ((ae_restrict_of_ae hS).and (ae_restrict_mem hN.measurableSet.compl))
  intro x
  obtain ⟨a, ha, hax⟩ := (Measure.dense_of_ae hS).exists_lt x
  obtain ⟨b, hb, hxb⟩ := (Measure.dense_of_ae hS).exists_gt x
  refine ⟨Icc a b, Icc_mem_nhds hax hxb, Measure.integrableOn_of_bounded
    isCompact_Icc.measure_lt_top.ne hm (M := ‖H a‖ + (eVariationOn H (S ∩ Icc a b)).toReal) ?_⟩
  filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem measurableSet_Icc] with y hy hy'
  refine (norm_le_norm_add_norm_sub' (H y) (H a)).trans ?_
  rw [← dist_eq_norm]
  exact add_le_add_right ((hH a b ha hb).dist_le ⟨hy, hy'⟩
    ⟨ha, left_mem_Icc.2 (hax.trans hxb).le⟩) _

end LocallyBoundedVariationOn
