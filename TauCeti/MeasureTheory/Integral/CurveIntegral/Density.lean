/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CurveIntegral.ArcLength
public import TauCeti.MeasureTheory.Function.AreaFormula.Curve
public import TauCeti.Topology.MetricSpace.Arclength.Multiplicity
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Function.MetricDerivative.Arclength
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# Integrating densities along a rectifiable curve

The arclength integral counts each traversal of an arc, independently of orientation and
of pauses. On a continuous curve of finite length over a compact interval, it integrates the
density along the natural parametrization against Lebesgue measure. On an arbitrary interval,
`TauCeti.arclengthLIntegral` takes the supremum over compact subintervals, charging infinity
for any subarc of infinite length.
This convention lets a nonrectifiable compact path satisfy every lower bound in a modulus
problem, even for the zero density.

For absolutely continuous curves the density in the original parameter is weighted by the
metric derivative. In Euclidean spaces the area formula for curves gives a second expression,
the Hausdorff integral weighted by fibre cardinality. The Bochner version
`TauCeti.arclengthIntegral` uses the same natural parametrization on compact intervals.

The key to additivity is that the length interval of a subarc is a translate of the
corresponding interval in the cumulative arclength of the entire curve.

## References

* P. Hajłasz, *Sobolev spaces on metric-measure spaces* (2003), Definition 3.11 and
  Theorem 3.12.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace TauCeti

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {J K : Set ℝ} {a b c d : ℝ} {ρ σ : X → ℝ≥0∞}

/-- Extended integral of a nonnegative density with respect to arclength on an interval `J`.
A compact subarc of infinite length contributes infinity for every density. -/
def arclengthLIntegral (γ : ℝ → X) (J : Set ℝ) (ρ : X → ℝ≥0∞) : ℝ≥0∞ :=
  open scoped Classical in
  ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ b) (_ : Icc a b ⊆ J),
    if BoundedVariationOn γ (Icc a b) then
      ∫⁻ u in Icc 0 (eVariationOn γ (Icc a b)).toReal, ρ (naturalParameterization γ (Icc a b) a u)
    else ∞

theorem arclengthLIntegral_def (γ : ℝ → X) (J : Set ℝ) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ J ρ =
      open scoped Classical in
      ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ b) (_ : Icc a b ⊆ J),
        if BoundedVariationOn γ (Icc a b) then
          ∫⁻ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
            ρ (naturalParameterization γ (Icc a b) a u)
        else ∞ := (rfl)

/-- On a locally rectifiable curve only the integrals along compact subarcs enter the supremum. -/
theorem _root_.LocallyBoundedVariationOn.arclengthLIntegral_eq_iSup
    (hγ : LocallyBoundedVariationOn γ J) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ J ρ =
      ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ b) (_ : Icc a b ⊆ J),
        ∫⁻ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
          ρ (naturalParameterization γ (Icc a b) a u) := by
  rw [arclengthLIntegral_def]
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun hab ↦ iSup_congr fun hsub ↦ ?_
  have h := hγ a b (hsub (left_mem_Icc.2 hab)) (hsub (right_mem_Icc.2 hab))
  rw [inter_eq_right.2 hsub] at h
  rw [ite_eq_left h]

/-- Enlarging the parameter interval can only increase the arclength integral. -/
theorem arclengthLIntegral_mono_set (h : J ⊆ K) :
    arclengthLIntegral γ J ρ ≤ arclengthLIntegral γ K ρ := by
  simp only [arclengthLIntegral_def]
  exact iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    iSup_mono' fun hsub ↦ ⟨hsub.trans h, le_rfl⟩

@[simp]
theorem arclengthLIntegral_empty (γ : ℝ → X) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ ∅ ρ = 0 := by
  rw [arclengthLIntegral_def]
  exact le_bot_iff.mp (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hab ↦ iSup_le fun h ↦
    (notMem_empty _ (h (left_mem_Icc.2 hab))).elim)

@[simp]
theorem arclengthLIntegral_const_path (x : X) (J : Set ℝ) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral (fun _ ↦ x) J ρ = 0 := by
  simp [arclengthLIntegral_def, BoundedVariationOn]

/-- The zero density integrates to zero on any locally rectifiable curve. -/
@[simp]
theorem _root_.LocallyBoundedVariationOn.arclengthLIntegral_zero
    (hγ : LocallyBoundedVariationOn γ J) : arclengthLIntegral γ J 0 = 0 := by
  simp [hγ.arclengthLIntegral_eq_iSup]

/-- A path of infinite length on a compact interval has infinite extended integral. -/
@[simp]
theorem arclengthLIntegral_Icc_of_not_boundedVariationOn (hγ : ¬ BoundedVariationOn γ (Icc a b)) :
    arclengthLIntegral γ (Icc a b) ρ = ∞ := by
  have hab : a ≤ b := le_of_not_gt fun h ↦ hγ (by simp [BoundedVariationOn, Icc_eq_empty_of_lt h])
  rw [arclengthLIntegral_def, ← top_le_iff]
  exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab <|
    le_iSup_of_le (Subset.rfl : Icc a b ⊆ Icc a b) (by rw [ite_eq_right hγ])

/-- Comparing densities only requires an inequality on the trace of a continuous curve. -/
theorem arclengthLIntegral_mono (hc : ContinuousOn γ J) (h : ∀ x ∈ γ '' J, ρ x ≤ σ x) :
    arclengthLIntegral γ J ρ ≤ arclengthLIntegral γ J σ := by
  simp only [arclengthLIntegral_def]
  refine iSup_mono fun a ↦ iSup_mono fun b ↦ iSup_mono fun hab ↦ iSup_mono fun hsub ↦ ?_
  split_ifs with hbv
  · refine setLIntegral_mono' measurableSet_Icc fun u hu ↦ h _ (image_mono hsub ?_)
    rw [← hbv.image_naturalParameterization_Icc (hc.mono hsub) hab]
    exact mem_image_of_mem _ hu
  · exact le_rfl

private theorem subarc_eq_setLIntegral (hbv : BoundedVariationOn γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (ρ : X → ℝ≥0∞) :
    (∫⁻ u in Icc 0 (eVariationOn γ (Icc c d)).toReal,
      ρ (naturalParameterization γ (Icc c d) c u)) =
    ∫⁻ u in Icc (variationOnFromTo γ (Icc a b) a c) (variationOnFromTo γ (Icc a b) a d),
      ρ (naturalParameterization γ (Icc a b) a u) := by
  let s := variationOnFromTo γ (Icc a b) a
  have hloc := hbv.locallyBoundedVariationOn
  have hca := hsub (left_mem_Icc.2 hcd)
  have ha := left_mem_Icc.2 (hca.1.trans hca.2)
  have hd : s d = s c + (eVariationOn γ (Icc c d)).toReal :=
    hloc.variationOnFromTo_eq_add_toReal_eVariationOn_Icc ha hsub hcd
  have heq := hbv.eqOn_naturalParameterization_Icc hc hcd hsub
  let f := fun u ↦ ρ (naturalParameterization γ (Icc a b) a u)
  refine (setLIntegral_congr_fun measurableSet_Icc (fun u hu ↦ congrArg ρ (heq hu).symm)).trans ?_
  have hshift := setLIntegral_Icc_comp_sub_right (μ := volume) f
    (a := 0) (b := (eVariationOn γ (Icc c d)).toReal) (d := -s c)
  simpa only [sub_neg_eq_add, add_zero, add_comm _ (s c), ← hd] using hshift

/-- On a compact interval of finite length the supremum is attained by the full arc. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_Icc (hbv : BoundedVariationOn γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ (Icc a b) ρ =
      ∫⁻ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a u) := by
  rw [hbv.locallyBoundedVariationOn.arclengthLIntegral_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun c ↦ iSup_le fun d ↦ iSup_le fun hcd ↦ iSup_le fun hsub ↦ ?_
    rw [subarc_eq_setLIntegral hbv hc hcd hsub]
    exact lintegral_mono_set (Icc_subset_Icc
      (variationOnFromTo.mem_Icc hbv (hsub (left_mem_Icc.2 hcd))).1
      (variationOnFromTo.mem_Icc hbv (hsub (right_mem_Icc.2 hcd))).2)
  · rcases le_or_gt a b with hab | hba
    · exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab <| le_iSup_of_le
        (Subset.rfl : Icc a b ⊆ Icc a b) le_rfl
    · simp [Icc_eq_empty_of_lt hba]

/-- The integral of the constant density one is the length, including infinite length. -/
@[simp]
theorem arclengthLIntegral_one (γ : ℝ → X) (a b : ℝ) :
    arclengthLIntegral γ (Icc a b) 1 = eVariationOn γ (Icc a b) := by
  by_cases h : BoundedVariationOn γ (Icc a b)
  · rw [h.locallyBoundedVariationOn.arclengthLIntegral_eq_iSup]
    have he (c d : ℝ) (hsub : Icc c d ⊆ Icc a b) :
        (∫⁻ _ in Icc 0 (eVariationOn γ (Icc c d)).toReal, (1 : ℝ≥0∞)) =
          eVariationOn γ (Icc c d) := by
      simp [Real.volume_Icc, ENNReal.ofReal_toReal (h.mono hsub)]
    apply le_antisymm
    · exact iSup_le fun c ↦ iSup_le fun d ↦ iSup_le fun _ ↦ iSup_le fun hs ↦
        (he c d hs).trans_le (eVariationOn.mono γ hs)
    · rcases le_or_gt a b with hab | hba
      · exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab <|
          le_iSup_of_le (Subset.rfl : Icc a b ⊆ Icc a b) (he a b Subset.rfl).symm.le
      · simp [Icc_eq_empty_of_lt hba]
  · rw [arclengthLIntegral_Icc_of_not_boundedVariationOn h, not_ne_iff.mp h]

/-- Arclength is additive on adjacent intervals, even when one subarc has infinite length. -/
theorem arclengthLIntegral_Icc_add_Icc (hc : ContinuousOn γ (Icc a c)) (hab : a ≤ b)
    (hbc : b ≤ c) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ (Icc a b) ρ + arclengthLIntegral γ (Icc b c) ρ =
      arclengthLIntegral γ (Icc a c) ρ := by
  have hl : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hr : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  by_cases hbv : BoundedVariationOn γ (Icc a c)
  · rw [(hbv.mono hl).arclengthLIntegral_Icc (hc.mono hl),
      (hbv.mono hr).arclengthLIntegral_Icc (hc.mono hr), hbv.arclengthLIntegral_Icc hc,
      subarc_eq_setLIntegral hbv hc hab hl, subarc_eq_setLIntegral hbv hc hbc hr,
      variationOnFromTo.self, variationOnFromTo.eq_toReal_eVariationOn_Icc]
    have ht := variationOnFromTo.mem_Icc hbv (show b ∈ Icc a c from ⟨hab, hbc⟩)
    exact setLIntegral_Icc_add_setLIntegral_Icc ht.1 ht.2 (measure_singleton _)
  · rw [arclengthLIntegral_Icc_of_not_boundedVariationOn hbv]
    have h : arcLength γ a c = ∞ := not_ne_iff.mp hbv
    rw [← arcLength_add_arcLength γ hab hbc, ENNReal.add_eq_top] at h
    rcases h with h | h
    · rw [arclengthLIntegral_Icc_of_not_boundedVariationOn (γ := γ) (a := a) (b := b)
        (fun hfin ↦ hfin h), top_add]
    · rw [arclengthLIntegral_Icc_of_not_boundedVariationOn (γ := γ) (a := b) (b := c)
        (fun hfin ↦ hfin h), add_top]

private theorem arclengthLIntegral_comp_of_length_eq {φ : ℝ → ℝ}
    (hc : ContinuousOn γ (Icc a b)) (hφ : ContinuousOn φ (Icc c d))
    (hi : φ '' Icc c d = Icc a b) (hv : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b))
    (h : BoundedVariationOn γ (Icc a b) →
      (∫⁻ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization (γ ∘ φ) (Icc c d) c u)) =
      ∫⁻ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a u)) :
    arclengthLIntegral (γ ∘ φ) (Icc c d) ρ = arclengthLIntegral γ (Icc a b) ρ := by
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  · have h' : BoundedVariationOn (γ ∘ φ) (Icc c d) := by rwa [BoundedVariationOn, hv]
    rw [h'.arclengthLIntegral_Icc (hc.comp hφ (mapsTo_iff_image_subset.2 hi.subset)),
      hbv.arclengthLIntegral_Icc hc, hv]
    exact h hbv
  · have h' : ¬ BoundedVariationOn (γ ∘ φ) (Icc c d) := by rwa [BoundedVariationOn, hv]
    rw [arclengthLIntegral_Icc_of_not_boundedVariationOn h',
      arclengthLIntegral_Icc_of_not_boundedVariationOn hbv]

/-- A continuous increasing change of parameter preserves arclength integrals, even with pauses. -/
theorem arclengthLIntegral_comp_of_monotoneOn {φ : ℝ → ℝ} (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) (hm : MonotoneOn φ (Icc c d))
    (hc' : φ c = a) (hd' : φ d = b) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral (γ ∘ φ) (Icc c d) ρ = arclengthLIntegral γ (Icc a b) ρ := by
  have hi : φ '' Icc c d = Icc a b := by rw [hφ.image_Icc_of_monotoneOn hcd hm, hc', hd']
  have hv : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hm, hi]
  refine arclengthLIntegral_comp_of_length_eq hc hφ hi hv fun h ↦ ?_
  exact setLIntegral_congr_fun measurableSet_Icc fun _ hu ↦ congrArg ρ
    (h.eqOn_naturalParameterization_comp_of_monotoneOn hc hcd hφ hm hc' hd' hu)

/-- A continuous decreasing change of parameter preserves arclength integrals. -/
theorem arclengthLIntegral_comp_of_antitoneOn {φ : ℝ → ℝ} (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) (hm : AntitoneOn φ (Icc c d))
    (hc' : φ c = b) (hd' : φ d = a) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral (γ ∘ φ) (Icc c d) ρ = arclengthLIntegral γ (Icc a b) ρ := by
  have hi : φ '' Icc c d = Icc a b := by rw [hφ.image_Icc_of_antitoneOn hcd hm, hc', hd']
  have hv : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_antitoneOn γ φ hm, hi]
  refine arclengthLIntegral_comp_of_length_eq hc hφ hi hv fun h ↦ ?_
  have he := h.eqOn_naturalParameterization_comp_of_antitoneOn hc hcd hφ hm hc' hd'
  refine (setLIntegral_congr_fun measurableSet_Icc (fun _ hu ↦ congrArg ρ (he hu))).trans ?_
  rw [setLIntegral_Icc_comp_sub_left (fun u ↦ ρ (naturalParameterization γ (Icc a b) a u)),
    sub_self, sub_zero]

/-- Cumulative arclength sends any measure giving each initial interval `(a,t]` its length
to Lebesgue measure on the length interval. The last point of each level set accommodates
pauses of the curve. -/
theorem _root_.BoundedVariationOn.map_variationOnFromTo_restrict_Ioc
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) {μ : Measure ℝ}
    (hμ : ∀ t ∈ Icc a b, μ (Ioc a t) = eVariationOn γ (Icc a t)) :
    (μ.restrict (Ioc a b)).map (variationOnFromTo γ (Icc a b) a) =
      volume.restrict (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [Ioc_eq_empty_of_le hba.le, Icc_eq_empty_of_lt hba]
  let s := variationOnFromTo γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  have ha := left_mem_Icc.2 hab
  have hs : ContinuousOn s (Icc a b) :=
    hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc ha subset_rfl hc
  have hm : MonotoneOn s (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ha
  symm
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply_of_aemeasurable ((hs.mono Ioc_subset_Icc_self).aemeasurable
    measurableSet_Ioc) measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioc,
    ← restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 0 with hy | hy
  · have he : s ⁻¹' Iic y ∩ Ioc a b = ∅ := eq_empty_of_forall_notMem fun t ht ↦
      hy.not_ge ((variationOnFromTo.mem_Icc hbv (Ioc_subset_Icc_self ht.2)).1.trans ht.1)
    rw [he, Iic_inter_Ioc_of_le (hy.le.trans ENNReal.toReal_nonneg), Ioc_eq_empty_of_le hy.le,
      measure_empty, measure_empty]
  have hi : s '' Icc a b = Icc 0 L := hbv.image_variationOnFromTo_Icc hc hab
  obtain ⟨u, hu, hu'⟩ : min y L ∈ s '' Icc a b := by
    rw [hi]
    exact ⟨le_min hy ENNReal.toReal_nonneg, min_le_right _ _⟩
  obtain ⟨t, ⟨⟨ht, hty⟩, hmax⟩⟩ :=
    (hs.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc y).exists_isGreatest
      ⟨u, hu, hu'.trans_le (min_le_left _ _)⟩
  have hst : s t = min y L := le_antisymm (le_min hty (variationOnFromTo.mem_Icc hbv ht).2)
    (hu'.symm.trans_le (hm hu ht (hmax ⟨hu, hu'.trans_le (min_le_left _ _)⟩)))
  have he : s ⁻¹' Iic y ∩ Ioc a b = Ioc a t := by
    exact Set.ext fun x ↦ ⟨fun h ↦ ⟨h.2.1, hmax ⟨Ioc_subset_Icc_self h.2, h.1⟩⟩,
      fun h ↦ ⟨(hm ⟨h.1.le, h.2.trans ht.2⟩ ht h.2).trans hty, h.1, h.2.trans ht.2⟩⟩
  have he' : Iic y ∩ Ioc 0 L = Ioc 0 (min y L) := by ext; simp; tauto
  rw [he, he', Real.volume_Ioc, sub_zero, ← hst, hμ t ht]
  simp only [s, variationOnFromTo.eq_of_le γ _ ht.1, inter_eq_right.2 (Icc_subset_Icc_right ht.2),
    ENNReal.ofReal_toReal (hbv.mono (Icc_subset_Icc_right ht.2))]

section Measurable

variable [MeasurableSpace X] [BorelSpace X]

/-- Integration against a measure of increments of cumulative length computes the
arclength integral without changing the original parameter. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_eq_setLIntegral
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) {μ : Measure ℝ}
    (hμ : ∀ t ∈ Icc a b, μ (Ioc a t) = eVariationOn γ (Icc a t)) (hρ : Measurable ρ) :
    arclengthLIntegral γ (Icc a b) ρ = ∫⁻ t in Ioc a b, ρ (γ t) ∂μ := by
  rw [hbv.arclengthLIntegral_Icc hc, ← hbv.map_variationOnFromTo_restrict_Ioc hc hμ]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Ioc_eq_empty_of_le hba.le]
  have ha := left_mem_Icc.2 hab
  have hs := hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc ha subset_rfl hc
  rw [lintegral_map' _ ((hs.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)]
  · exact setLIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ congrArg ρ
      (hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha
        (Ioc_subset_Icc_self ht))
  · rw [hbv.map_variationOnFromTo_restrict_Ioc hc hμ]
    exact hρ.comp_aemeasurable (hc.continuousOn_naturalParameterization.aemeasurable
      measurableSet_Icc)

/-- On the unit interval the extended integral agrees with the Stieltjes line integral used
for the modulus of path families, including paths of infinite length. -/
theorem arclengthLIntegral_eq_lineIntegral (hc : ContinuousOn γ (Icc 0 1)) (hρ : Measurable ρ) :
    arclengthLIntegral γ (Icc 0 1) ρ = lineIntegral γ ρ := by
  by_cases hbv : BoundedVariationOn γ (Icc 0 1)
  · have h : arcLength γ 0 1 ≠ ∞ := hbv
    have he : Ioc (0 : ℝ) 1 =ᵐ[arcLengthMeasure γ] Icc 0 1 :=
      ae_eq_of_subset_of_measure_ge Ioc_subset_Icc_self
        (by rw [arcLengthMeasure_Icc h, arcLengthMeasure_Ioc h hc le_rfl le_rfl])
        measurableSet_Ioc.nullMeasurableSet (by rw [arcLengthMeasure_Icc h]; exact h)
    rw [lineIntegral_of_arcLength_ne_top h, ← Measure.restrict_congr_set he]
    exact hbv.arclengthLIntegral_eq_setLIntegral hc
      (fun _ ht ↦ arcLengthMeasure_Ioc h hc le_rfl ht.2) hρ
  · rw [arclengthLIntegral_Icc_of_not_boundedVariationOn hbv,
      lineIntegral_of_arcLength_eq_top (not_ne_iff.mp hbv)]

/-- The speed formula for an absolutely continuous metric curve. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthLIntegral_eq_lintegral_metricDerivative
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hρ : Measurable ρ) :
    arclengthLIntegral γ (Icc a b) ρ = ∫⁻ t in Icc a b, ρ (γ t) * metricDerivative γ t := by
  have hbv : BoundedVariationOn γ (Icc a b) := hγ.boundedVariationOn'.mono Icc_subset_uIcc
  have hc : ContinuousOn γ (Icc a b) := hγ.continuousOn'.mono Icc_subset_uIcc
  have hμ (t : ℝ) (ht : t ∈ Icc a b) :
      volume.withDensity (metricDerivative γ) (Ioc a t) = eVariationOn γ (Icc a t) := by
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
    have h := (hγ.mono hsub).eVariationOn_eq_lintegral_metricDerivative
    rw [uIcc_of_le ht.1, uIoc_of_le ht.1] at h
    rw [withDensity_apply _ measurableSet_Ioc, h]
  rw [hbv.arclengthLIntegral_eq_setLIntegral hc hμ hρ, restrict_withDensity measurableSet_Ioc,
    restrict_Ioc_eq_restrict_Icc]
  have hm : AEMeasurable (metricDerivative γ) (volume.restrict (Icc a b)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hγ.aemeasurable_metricDerivative.mono_measure
      (Measure.restrict_mono Ioc_subset_uIoc le_rfl)
  rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun t ↦ ρ (γ t)) hm
    (hρ.comp_aemeasurable (hc.aemeasurable measurableSet_Icc))]
  exact lintegral_congr fun t ↦ mul_comm _ _

end Measurable

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → V} {f : V → ℝ≥0∞}

/-- In finite dimensions the density with respect to parameter time is the norm of the
ordinary derivative, including on the set where the speed vanishes. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthLIntegral_eq_lintegral_enorm_deriv
    (hη : AbsolutelyContinuousOnInterval η a b) (hf : Measurable f) :
    arclengthLIntegral η (Icc a b) f = ∫⁻ t in Icc a b, f (η t) * ‖deriv η t‖ₑ := by
  rw [hη.arclengthLIntegral_eq_lintegral_metricDerivative hf]
  apply setLIntegral_congr_fun_ae measurableSet_Icc
  filter_upwards [hη.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv] with t ht hmem
  rw [ht (Icc_subset_uIcc hmem)]

/-- On the graph of a real `C¹` function the arclength element is `√(1 + h'(t)²) dt`. -/
theorem _root_.ContDiffOn.arclengthLIntegral_graph {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc a b)) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hρ : Measurable ρ) :
    arclengthLIntegral (fun t ↦ WithLp.toLp 2 ![t, h t]) (Icc a b) ρ =
      ∫⁻ t in Icc a b, ρ (WithLp.toLp 2 ![t, h t]) *
        ENNReal.ofReal (Real.sqrt (1 + deriv h t ^ 2)) := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
  have hg : ContDiffOn ℝ 1 (fun t ↦ ![t, h t]) (uIcc a b) := by
    rw [uIcc_of_le hab, contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_id
    · exact hh
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ WithLp.toLp 2 ![t, h t]) a b :=
    (e.contDiff.comp_contDiffOn hg).absolutelyContinuousOnInterval
  rw [hac.arclengthLIntegral_eq_lintegral_enorm_deriv hρ]
  apply setLIntegral_congr_fun_ae measurableSet_Icc
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with t ha hb ht
  have hdt := (hh.differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds (ht.1.lt_of_ne ha.symm) (ht.2.lt_of_ne hb))
  have hd : HasDerivAt (fun x ↦ ![x, h x]) ![1, deriv h t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id' t
    · exact hdt.hasDerivAt
  have hd' : HasDerivAt (fun x ↦ WithLp.toLp 2 ![x, h x]) (WithLp.toLp 2 ![1, deriv h t]) t :=
    e.hasFDerivAt.comp_hasDerivAt t hd
  rw [hd'.deriv, ← ofReal_norm]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs]

end Normed

section Multiplicity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → V} {f : V → ℝ≥0∞}

/-- Integrating a density along a unit-speed curve counts every traversal, with an infinite
fibre counted by infinity. -/
theorem _root_.HasUnitSpeedOn.setLIntegral_eq_lintegral_encard_mul
    (hη : HasUnitSpeedOn η (Icc a b)) (hf : Measurable f) :
    (∫⁻ t in Icc a b, f (η t)) =
      ∫⁻ y, ((Icc a b ∩ η ⁻¹' {y}).encard : ℝ≥0∞) * f y ∂μHE[1] := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  obtain ⟨g, hg, heq⟩ := hη.lipschitzOnWith.extend_finite_dimension
  have hu : HasUnitSpeedOn η (uIcc a b) := by rwa [uIcc_of_le hab]
  have hae := HasConstantSpeedOnWith.ae_norm_deriv_eq hu
  rw [uIcc_of_le hab] at hae
  refine Eq.trans ?_ ((hη.lipschitzOnWith.lintegral_enorm_deriv_mul_eq_lintegral_tsum
    (hf.comp hg.continuous.measurable)).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht hmem
    simp [Function.comp_apply, ← heq hmem, ← ofReal_norm, ht.2]
  · apply lintegral_congr
    intro y
    rw [← ENNReal.tsum_set_const]
    refine tsum_congr fun t ↦ congrArg f ?_
    exact (heq t.property.1).symm.trans t.property.2

/-- **Multiplicity formula for rectifiable curves.** The density is integrated against
one-dimensional Hausdorff measure with multiplicity in the original parameter interval. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_eq_lintegral_encard_mul
    (hbv : BoundedVariationOn η (Icc a b)) (hc : ContinuousOn η (Icc a b)) (hf : Measurable f) :
    arclengthLIntegral η (Icc a b) f =
      ∫⁻ y, ((Icc a b ∩ η ⁻¹' {y}).encard : ℝ≥0∞) * f y ∂μHE[1] := by
  rw [hbv.arclengthLIntegral_Icc hc]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  rw [(hbv.hasUnitSpeedOn_naturalParameterization hc hab).setLIntegral_eq_lintegral_encard_mul hf]
  have := Measure.nullSingletonClass_hausdorff V zero_lt_one
  have he := (hbv.countable_setOf_encard_ne_naturalParameterization hc).measure_zero μH[1]
  rw [Measure.euclideanHausdorffMeasure_one]
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with y hy
  simp only [not_not] at hy
  rw [hy]

end Multiplicity

section Bochner

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Bochner integral along a rectifiable curve with respect to arclength. It is intended
for curves of finite length and densities with finite integral of the norm. -/
def arclengthIntegral (γ : ℝ → X) (a b : ℝ) (f : X → F) : F :=
  ∫ u in Icc 0 (eVariationOn γ (Icc a b)).toReal, f (naturalParameterization γ (Icc a b) a u)

theorem arclengthIntegral_def (γ : ℝ → X) (a b : ℝ) (f : X → F) :
    arclengthIntegral γ a b f =
      ∫ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
        f (naturalParameterization γ (Icc a b) a u) := (rfl)

@[simp]
theorem arclengthIntegral_zero (γ : ℝ → X) (a b : ℝ) :
    arclengthIntegral γ a b (0 : X → F) = 0 := by
  simp [arclengthIntegral_def]

@[simp]
theorem arclengthIntegral_const_path (x : X) (a b : ℝ) (f : X → F) :
    arclengthIntegral (fun _ ↦ x) a b f = 0 := by
  simp [arclengthIntegral_def]

/-- A constant vector integrates to the length times that vector on a rectifiable arc. -/
@[simp]
theorem arclengthIntegral_const [CompleteSpace F] (γ : ℝ → X) (a b : ℝ) (v : F) :
    arclengthIntegral γ a b (fun _ ↦ v) = (eVariationOn γ (Icc a b)).toReal • v := by
  simp [arclengthIntegral_def, Real.volume_real_Icc_of_le ENNReal.toReal_nonneg]

/-- Interval integral form of the Bochner arclength integral. -/
theorem arclengthIntegral_eq_intervalIntegral (γ : ℝ → X) (a b : ℝ) (f : X → F) :
    arclengthIntegral γ a b f =
      ∫ u in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
        f (naturalParameterization γ (Icc a b) a u) := by
  rw [arclengthIntegral_def, intervalIntegral.integral_of_le ENNReal.toReal_nonneg,
    integral_Icc_eq_integral_Ioc]

/-- A continuous increasing change of parameter preserves Bochner arclength integrals. -/
theorem _root_.BoundedVariationOn.arclengthIntegral_comp_of_monotoneOn {φ : ℝ → ℝ}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) (hm : MonotoneOn φ (Icc c d))
    (hc' : φ c = a) (hd' : φ d = b) (f : X → F) :
    arclengthIntegral (γ ∘ φ) c d f = arclengthIntegral γ a b f := by
  rw [arclengthIntegral_def, arclengthIntegral_def, eVariationOn.comp_eq_of_monotoneOn γ φ hm,
    hφ.image_Icc_of_monotoneOn hcd hm, hc', hd']
  exact setIntegral_congr_fun measurableSet_Icc fun _ hu ↦ congrArg f
    (hbv.eqOn_naturalParameterization_comp_of_monotoneOn hc hcd hφ hm hc' hd' hu)

/-- Reversing orientation preserves the Bochner integral against arclength. -/
theorem _root_.BoundedVariationOn.arclengthIntegral_comp_of_antitoneOn {φ : ℝ → ℝ}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) (hm : AntitoneOn φ (Icc c d))
    (hc' : φ c = b) (hd' : φ d = a) (f : X → F) :
    arclengthIntegral (γ ∘ φ) c d f = arclengthIntegral γ a b f := by
  rw [arclengthIntegral_eq_intervalIntegral, arclengthIntegral_eq_intervalIntegral,
    eVariationOn.comp_eq_of_antitoneOn γ φ hm, hφ.image_Icc_of_antitoneOn hcd hm, hc', hd']
  have he := hbv.eqOn_naturalParameterization_comp_of_antitoneOn hc hcd hφ hm hc' hd'
  rw [← uIcc_of_le ENNReal.toReal_nonneg] at he
  refine (intervalIntegral.integral_congr (fun _ hu ↦ congrArg f (he hu))).trans ?_
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ f (naturalParameterization γ (Icc a b) a u)),
    sub_self, sub_zero]

private theorem arclengthIntegral_subarc (hbv : BoundedVariationOn γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (f : X → F) :
    arclengthIntegral γ c d f =
      ∫ u in variationOnFromTo γ (Icc a b) a c..variationOnFromTo γ (Icc a b) a d,
        f (naturalParameterization γ (Icc a b) a u) := by
  have hca := hsub (left_mem_Icc.2 hcd)
  have ha := left_mem_Icc.2 (hca.1.trans hca.2)
  have he := hbv.eqOn_naturalParameterization_Icc hc hcd hsub
  rw [← uIcc_of_le ENNReal.toReal_nonneg] at he
  rw [arclengthIntegral_eq_intervalIntegral]
  refine (intervalIntegral.integral_congr (fun _ hu ↦ congrArg f (he hu).symm)).trans ?_
  rw [intervalIntegral.integral_comp_add_left (fun u ↦ f (naturalParameterization γ (Icc a b) a u)),
    add_zero, ← hbv.locallyBoundedVariationOn.variationOnFromTo_eq_add_toReal_eVariationOn_Icc
      ha hsub hcd]

/-- Bochner arclength integrals of an integrable density add on adjacent subarcs. -/
theorem _root_.BoundedVariationOn.arclengthIntegral_add (hbv : BoundedVariationOn γ (Icc a c))
    (hc : ContinuousOn γ (Icc a c)) (hab : a ≤ b) (hbc : b ≤ c) {f : X → F}
    (hf : IntegrableOn (f ∘ naturalParameterization γ (Icc a c) a)
      (Icc 0 (eVariationOn γ (Icc a c)).toReal)) :
    arclengthIntegral γ a b f + arclengthIntegral γ b c f = arclengthIntegral γ a c f := by
  have ht := Icc_subset_uIcc (variationOnFromTo.mem_Icc hbv (show b ∈ Icc a c from ⟨hab, hbc⟩))
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ENNReal.toReal_nonneg).2 hf
  rw [arclengthIntegral_subarc hbv hc hab (Icc_subset_Icc_right hbc),
    arclengthIntegral_subarc hbv hc hbc (Icc_subset_Icc_left hab), variationOnFromTo.self,
    variationOnFromTo.eq_toReal_eVariationOn_Icc, arclengthIntegral_eq_intervalIntegral]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc ht))
    (hi.mono_set (uIcc_subset_uIcc ht right_mem_uIcc))

omit [NormedSpace ℝ F] in
/-- Absolute integrability of a density along the curve is exactly integrability of its
pullback to the length interval. -/
theorem _root_.BoundedVariationOn.integrableOn_comp_naturalParameterization_iff
    [MeasurableSpace X] [BorelSpace X] (hbv : BoundedVariationOn γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) {f : X → F} (hf : StronglyMeasurable f) :
    IntegrableOn (f ∘ naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) ↔
      arclengthLIntegral γ (Icc a b) (fun x ↦ ‖f x‖ₑ) < ∞ := by
  rw [hbv.arclengthLIntegral_Icc hc, IntegrableOn, Integrable, hasFiniteIntegral_def]
  exact and_iff_right (hf.aestronglyMeasurable.comp_aemeasurable
    (hc.continuousOn_naturalParameterization.aemeasurable measurableSet_Icc))

/-- The Bochner speed formula for a curve in a finite-dimensional normed space. The
integrability hypothesis is on the density with respect to arclength. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthIntegral_eq_integral_norm_deriv_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {η : ℝ → V} {f : V → F}
    (hη : AbsolutelyContinuousOnInterval η a b) (hf : StronglyMeasurable f)
    (hfin : arclengthLIntegral η (Icc a b) (fun x ↦ ‖f x‖ₑ) < ∞) :
    arclengthIntegral η a b f = ∫ t in Icc a b, ‖deriv η t‖ • f (η t) := by
  have hbv := hη.boundedVariationOn.mono Icc_subset_uIcc
  have hc := hη.continuousOn.mono Icc_subset_uIcc
  have hint := (hbv.integrableOn_comp_naturalParameterization_iff hc hf).2 hfin
  rcases le_or_gt a b with hab | hba
  case inr => simp [arclengthIntegral_def, Icc_eq_empty_of_lt hba]
  obtain ⟨hs0, hsL, hs, hm, he⟩ := hη.arclength_factorization hab
  rw [uIcc_of_le hab] at hm he
  have hi : IntervalIntegrable (f ∘ naturalParameterization η (Icc a b) a) volume
      (variationOnFromTo η (Icc a b) a a) (variationOnFromTo η (Icc a b) a b) := by
    rw [hs0, hsL, intervalIntegrable_iff_integrableOn_Icc_of_le ENNReal.toReal_nonneg]
    exact hint
  have h := hs.integral_deriv_smul_comp_of_monotoneOn hab hm hi
  rw [hs0, hsL, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le ENNReal.toReal_nonneg,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  rw [arclengthIntegral_def]
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hη.ae_deriv_variationOnFromTo_eq_norm_deriv] with t ht hdt
  rw [hdt ht, he ht, Function.comp_apply, Function.comp_apply]

end Bochner

section Injective

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → V}

/-- For a simple arc or simple closed curve the arclength integral is just the Hausdorff
integral over the trace. No measurability of the density is required. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_eq_setLIntegral_image
    (hbv : BoundedVariationOn η (Icc a b)) (hc : ContinuousOn η (Icc a b))
    (hinj : InjOn η (Ioo a b)) (f : V → ℝ≥0∞) :
    arclengthLIntegral η (Icc a b) f = ∫⁻ y in η '' Icc a b, f y ∂μHE[1] := by
  rw [hbv.arclengthLIntegral_Icc hc]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  rw [← hbv.image_naturalParameterization_Icc hc hab]
  exact (HasUnitSpeedOn.setLIntegral_euclideanHausdorffMeasure_image_eq
    (hbv.hasUnitSpeedOn_naturalParameterization hc hab)
    (hbv.injOn_naturalParameterization_Ioo hc hinj) f).symm

/-- Bochner integration with respect to arclength on a simple curve agrees with integration
over its trace against one-dimensional Hausdorff measure. -/
theorem _root_.BoundedVariationOn.arclengthIntegral_eq_setIntegral_image
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hbv : BoundedVariationOn η (Icc a b)) (hc : ContinuousOn η (Icc a b))
    (hinj : InjOn η (Ioo a b)) (f : V → F) :
    arclengthIntegral η a b f = ∫ y in η '' Icc a b, f y ∂μHE[1] := by
  rw [arclengthIntegral_def]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  rw [← hbv.image_naturalParameterization_Icc hc hab]
  exact (HasUnitSpeedOn.setIntegral_euclideanHausdorffMeasure_image_eq
    (hbv.hasUnitSpeedOn_naturalParameterization hc hab)
    (hbv.injOn_naturalParameterization_Ioo hc hinj) f).symm

end Injective

end TauCeti
