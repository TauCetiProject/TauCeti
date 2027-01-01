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
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected
import TauCeti.MeasureTheory.Measure.Subtype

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
metric derivative. The nonnegative speed and multiplicity formulas hold for arbitrary
densities. In extended metric spaces the area formula for curves gives the Hausdorff integral
weighted by fibre cardinality. For absolutely continuous curves in metric spaces these
formulas identify the pushforward of the speed-weighted parameter measure with Hausdorff
measure weighted by multiplicity. In finite-dimensional real normed spaces the speed can
be written as the norm of the ordinary derivative.

The Bochner version `TauCeti.arclengthIntegral` uses the same
natural parametrization on compact intervals. Its speed formula also holds for arbitrary
densities because cumulative length is injective off a set of zero arclength measure.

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

variable {X : Type*} {γ γ' : ℝ → X} {J K : Set ℝ} {a b c d : ℝ} {ρ σ : X → ℝ≥0∞}

section Elementary

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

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

/-- An upper bound on every compact subarc is an upper bound on the entire integral. -/
theorem arclengthLIntegral_le_iff {r : ℝ≥0∞} :
    arclengthLIntegral γ J ρ ≤ r ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → arclengthLIntegral γ (Icc a b) ρ ≤ r := by
  refine ⟨fun h _ _ _ hs ↦ (arclengthLIntegral_mono_set hs).trans h, fun h ↦ ?_⟩
  rw [arclengthLIntegral_def]
  refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ iSup_le fun hs ↦ ?_
  refine le_trans ?_ (h a b hab hs)
  rw [arclengthLIntegral_def]
  exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab <|
    le_iSup_of_le (Subset.rfl : Icc a b ⊆ Icc a b) le_rfl

@[simp]
theorem arclengthLIntegral_singleton (γ : ℝ → X) (a : ℝ) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ {a} ρ = 0 := by
  rw [arclengthLIntegral_def]
  refine le_bot_iff.mp (iSup_le fun c ↦ iSup_le fun d ↦ iSup_le fun _ ↦ iSup_le fun hs ↦ ?_)
  simp [BoundedVariationOn, eVariationOn.subsingleton γ (subsingleton_of_subset_singleton hs)]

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

/-- A finite nonzero factor pulls out on any parameter set. The nonzero condition
preserves the infinite contribution of a nonrectifiable compact subarc. -/
theorem arclengthLIntegral_const_mul {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr : r ≠ ∞) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ J (fun x ↦ r * ρ x) = r * arclengthLIntegral γ J ρ := by
  simp only [arclengthLIntegral_def, ENNReal.mul_iSup]
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  split_ifs
  · exact lintegral_const_mul' r _ hr
  · exact (ENNReal.mul_top hr₀).symm

/-- A path of infinite length on a compact interval has infinite extended integral. -/
@[simp]
theorem arclengthLIntegral_Icc_of_not_boundedVariationOn (hγ : ¬ BoundedVariationOn γ (Icc a b)) :
    arclengthLIntegral γ (Icc a b) ρ = ∞ := by
  have hab : a ≤ b := le_of_not_gt fun h ↦ hγ (by simp [BoundedVariationOn, Icc_eq_empty_of_lt h])
  rw [arclengthLIntegral_def, ← top_le_iff]
  exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab <|
    le_iSup_of_le (Subset.rfl : Icc a b ⊆ Icc a b) (by rw [ite_eq_right hγ])

/-- The integral of the constant density one on any interval is its length, including
infinite length. -/
@[simp]
theorem arclengthLIntegral_one (γ : ℝ → X) (J : Set ℝ) [hJ : OrdConnected J] :
    arclengthLIntegral γ J 1 = eVariationOn γ J := by
  have h (r : ℝ≥0∞) : (if r ≠ ∞ then ENNReal.ofReal r.toReal else ∞) = r := by
    split_ifs with hr
    · exact ENNReal.ofReal_toReal hr
    · exact (not_ne_iff.mp hr).symm
  simp only [arclengthLIntegral_def, Pi.one_apply, setLIntegral_one, Real.volume_Icc, sub_zero,
    BoundedVariationOn, h]
  apply le_antisymm
  · exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hs ↦
      eVariationOn.mono γ hs
  · rw [eVariationOn.eq_biSup_inter_Icc (s := J)]
    refine iSup₂_le fun p hp ↦ ?_
    have hs := hJ.out hp.1 hp.2.1
    rw [inter_eq_right.2 hs]
    exact le_iSup_of_le p.1 <| le_iSup_of_le p.2 <| le_iSup_of_le hp.2.2 <|
      le_iSup_of_le hs le_rfl

end Elementary

section PseudoEMetric

variable [PseudoEMetricSpace X]

/-- Comparing densities only requires an inequality on the trace of a continuous curve. -/
theorem _root_.ContinuousOn.arclengthLIntegral_mono
    (hc : ContinuousOn γ J) (h : ∀ x ∈ γ '' J, ρ x ≤ σ x) :
    arclengthLIntegral γ J ρ ≤ arclengthLIntegral γ J σ := by
  simp only [arclengthLIntegral_def]
  refine iSup_mono fun a ↦ iSup_mono fun b ↦ iSup_mono fun hab ↦ iSup_mono fun hsub ↦ ?_
  split_ifs with hbv
  · exact setLIntegral_mono' measurableSet_Icc fun _ hu ↦ h _
      (image_mono hsub (hbv.mapsTo_naturalParameterization_Icc (hc.mono hsub) hab hu))
  · exact le_rfl

/-- Only the values of the density on the trace contribute to the integral. -/
theorem _root_.ContinuousOn.arclengthLIntegral_congr (hc : ContinuousOn γ J)
    (h : EqOn ρ σ (γ '' J)) : arclengthLIntegral γ J ρ = arclengthLIntegral γ J σ :=
  le_antisymm (hc.arclengthLIntegral_mono fun _ hx ↦ (h hx).le)
    (hc.arclengthLIntegral_mono fun _ hx ↦ (h hx).ge)

/-- The extended integral is independent of the extension of the curve outside its domain. -/
theorem _root_.ContinuousOn.arclengthLIntegral_congr_path (hc : ContinuousOn γ J)
    (h : EqOn γ γ' J) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ J ρ = arclengthLIntegral γ' J ρ := by
  simp only [arclengthLIntegral_def]
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun hab ↦ iSup_congr fun hs ↦ ?_
  have he := h.mono hs
  have hv : BoundedVariationOn γ (Icc a b) ↔ BoundedVariationOn γ' (Icc a b) := by
    rw [BoundedVariationOn, BoundedVariationOn, eVariationOn.eq_of_eqOn he]
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  · rw [ite_eq_left hbv, ite_eq_left (hv.mp hbv), ← eVariationOn.eq_of_eqOn he]
    exact setLIntegral_congr_fun measurableSet_Icc fun _ hu ↦ congrArg ρ
      (hbv.eqOn_naturalParameterization_of_eqOn (hc.mono hs) hab he hu)
  · rw [ite_eq_right hbv, ite_eq_right (mt hv.mpr hbv)]

end PseudoEMetric

section EMetric

variable [EMetricSpace X]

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
  have heq := hbv.eqOn_naturalParameterization_Icc (hc.mono hsub) hcd hsub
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

/-- Absolute integrability of a density along the curve is exactly integrability of its
pullback to the length interval. -/
theorem _root_.BoundedVariationOn.integrableOn_comp_naturalParameterization_iff
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    (hbv : BoundedVariationOn γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) {f : X → F}
    (hf : AEStronglyMeasurable (f ∘ naturalParameterization γ (Icc a b) a)
      (volume.restrict (Icc 0 (eVariationOn γ (Icc a b)).toReal))) :
    IntegrableOn (f ∘ naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) ↔
      arclengthLIntegral γ (Icc a b) (fun x ↦ ‖f x‖ₑ) < ∞ := by
  rw [hbv.arclengthLIntegral_Icc hc, IntegrableOn, Integrable, hasFiniteIntegral_def]
  exact and_iff_right hf

/-- The integral distributes over addition when the first density is a.e. measurable
along the natural parametrization. -/
theorem _root_.ContinuousOn.arclengthLIntegral_add (hc : ContinuousOn γ (Icc a b))
    (hρ : AEMeasurable (ρ ∘ naturalParameterization γ (Icc a b) a)
      (volume.restrict (Icc 0 (eVariationOn γ (Icc a b)).toReal))) (σ : X → ℝ≥0∞) :
    arclengthLIntegral γ (Icc a b) (ρ + σ) =
      arclengthLIntegral γ (Icc a b) ρ + arclengthLIntegral γ (Icc a b) σ := by
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  · simp only [hbv.arclengthLIntegral_Icc hc, Pi.add_apply]
    exact lintegral_add_left' hρ _
  · simp [arclengthLIntegral_Icc_of_not_boundedVariationOn hbv]

/-- A constant factor pulls out of the integral on a rectifiable arc, even for an
infinite factor if the density is a.e. measurable along the natural parametrization. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_const_mul
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) (r : ℝ≥0∞)
    (hρ : r = ∞ → AEMeasurable (ρ ∘ naturalParameterization γ (Icc a b) a)
      (volume.restrict (Icc 0 (eVariationOn γ (Icc a b)).toReal))) :
    arclengthLIntegral γ (Icc a b) (fun x ↦ r * ρ x) = r * arclengthLIntegral γ (Icc a b) ρ := by
  simp only [hbv.arclengthLIntegral_Icc hc]
  by_cases hr : r = ∞
  · exact lintegral_const_mul'' r (hρ hr)
  · exact lintegral_const_mul' r _ hr

/-- Arclength is additive on adjacent intervals, even when one subarc has infinite length. -/
theorem _root_.ContinuousOn.arclengthLIntegral_Icc_add_Icc
    (hc : ContinuousOn γ (Icc a c)) (hab : a ≤ b)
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
theorem _root_.ContinuousOn.arclengthLIntegral_comp_of_monotoneOn {φ : ℝ → ℝ}
    (hc : ContinuousOn γ (Icc a b))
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
theorem _root_.ContinuousOn.arclengthLIntegral_comp_of_antitoneOn {φ : ℝ → ℝ}
    (hc : ContinuousOn γ (Icc a b))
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

/-- Integration against a measure of increments of cumulative length computes the
arclength integral without changing the original parameter. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_eq_setLIntegral
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) {μ : Measure ℝ}
    (hμ : ∀ t ∈ Icc a b, μ (Ioc a t) = eVariationOn γ (Icc a t))
    (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ (Icc a b) ρ = ∫⁻ t in Ioc a b, ρ (γ t) ∂μ := by
  rw [hbv.arclengthLIntegral_Icc hc]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Ioc_eq_empty_of_le hba.le, Icc_eq_empty_of_lt hba]
  have ha := left_mem_Icc.2 hab
  have hs := hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc ha subset_rfl hc
  have hm := (hs.mono Ioc_subset_Icc_self).aemeasurable (μ := μ) measurableSet_Ioc
  rw [← hm.lintegral_comp_of_standardBorel (hbv.map_variationOnFromTo_restrict_Ioc hc hμ)
    (fun u ↦ ρ (naturalParameterization γ (Icc a b) a u))]
  exact setLIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ congrArg ρ
    (hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha
      (Ioc_subset_Icc_self ht))

/-- On the unit interval the extended integral agrees with the Stieltjes line integral used
for the modulus of path families, including paths of infinite length. -/
theorem _root_.ContinuousOn.arclengthLIntegral_eq_lineIntegral
    (hc : ContinuousOn γ (Icc 0 1)) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ (Icc 0 1) ρ = lineIntegral γ ρ := by
  by_cases hbv : BoundedVariationOn γ (Icc 0 1)
  · have h : arcLength γ 0 1 ≠ ∞ := hbv
    have he : Ioc (0 : ℝ) 1 =ᵐ[arcLengthMeasure γ] Icc 0 1 :=
      ae_eq_of_subset_of_measure_ge Ioc_subset_Icc_self
        (by rw [arcLengthMeasure_Icc h, arcLengthMeasure_Ioc h hc le_rfl le_rfl])
        measurableSet_Ioc.nullMeasurableSet (by rw [arcLengthMeasure_Icc h]; exact h)
    rw [lineIntegral_of_arcLength_ne_top h, ← Measure.restrict_congr_set he]
    exact hbv.arclengthLIntegral_eq_setLIntegral hc
      (fun _ ht ↦ arcLengthMeasure_Ioc h hc le_rfl ht.2) ρ
  · rw [arclengthLIntegral_Icc_of_not_boundedVariationOn hbv,
      lineIntegral_of_arcLength_eq_top (not_ne_iff.mp hbv)]

end EMetric

section Metric

variable [MetricSpace X]

/-- The speed formula for an absolutely continuous metric curve. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthLIntegral_eq_lintegral_metricDerivative
    (hγ : AbsolutelyContinuousOnInterval γ a b) (ρ : X → ℝ≥0∞) :
    arclengthLIntegral γ (Icc a b) ρ = ∫⁻ t in Icc a b, ρ (γ t) * metricDerivative γ t := by
  have hbv : BoundedVariationOn γ (Icc a b) := hγ.boundedVariationOn'.mono Icc_subset_uIcc
  have hc : ContinuousOn γ (Icc a b) := hγ.continuousOn'.mono Icc_subset_uIcc
  have hμ := hγ.withDensity_metricDerivative_Ioc
  have hm := hγ.aemeasurable_metricDerivative
  have hfin := ae_lt_top' hm hγ.lintegral_metricDerivative_lt_top.ne
  have hle : volume.restrict (Ioc a b) ≤ volume.restrict (uIoc a b) :=
    Measure.restrict_mono Ioc_subset_uIoc le_rfl
  rw [hbv.arclengthLIntegral_eq_setLIntegral hc hμ ρ, ← restrict_Ioc_eq_restrict_Icc,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ (hm.mono_measure hle)
      _ measurableSet_Ioc (ae_mono hle hfin)]
  exact lintegral_congr fun t ↦ mul_comm _ _

end Metric

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {η : ℝ → V}

/-- In finite dimensions the density with respect to parameter time is the norm of the
ordinary derivative, including on the set where the speed vanishes. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthLIntegral_eq_lintegral_enorm_deriv
    (hη : AbsolutelyContinuousOnInterval η a b) (f : V → ℝ≥0∞) :
    arclengthLIntegral η (Icc a b) f = ∫⁻ t in Icc a b, f (η t) * ‖deriv η t‖ₑ := by
  rw [hη.arclengthLIntegral_eq_lintegral_metricDerivative f]
  apply setLIntegral_congr_fun_ae measurableSet_Icc
  filter_upwards [hη.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv] with t ht hmem
  rw [ht (Icc_subset_uIcc hmem)]

/-- On an absolutely continuous real graph the arclength element is `√(1 + h'(t)²) dt`. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthLIntegral_graph {h : ℝ → ℝ}
    (hh : AbsolutelyContinuousOnInterval h a b) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    arclengthLIntegral (fun t ↦ WithLp.toLp 2 ![t, h t]) (Icc a b) ρ =
      ∫⁻ t in Icc a b, ρ (WithLp.toLp 2 ![t, h t]) *
        ENNReal.ofReal (Real.sqrt (1 + deriv h t ^ 2)) := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
  have he (p : ℝ × ℝ) : e p = WithLp.toLp 2 ![p.1, p.2] := by
    simp only [e, ContinuousLinearEquiv.trans_apply, PiLp.coe_symm_continuousLinearEquiv,
      ContinuousLinearEquiv.finTwoArrow_symm_apply]
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ WithLp.toLp 2 ![t, h t]) a b := by
    simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, he, id_eq] using
      e.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval
        (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk hh)
  rw [hac.arclengthLIntegral_eq_lintegral_enorm_deriv ρ]
  apply setLIntegral_congr_fun_ae measurableSet_Icc
  filter_upwards [hh.ae_differentiableAt] with t ht hmem
  have hd := (hasDerivAt_id' t).prodMk (ht (Icc_subset_uIcc hmem)).hasDerivAt
  have hd' : HasDerivAt (fun x ↦ WithLp.toLp 2 ![x, h x]) (WithLp.toLp 2 ![1, deriv h t]) t := by
    simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, he] using
      e.hasFDerivAt.comp_hasDerivAt t hd
  rw [hd'.deriv, ← ofReal_norm]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs]

end Normed

section Multiplicity

variable {V : Type*} [EMetricSpace V] [MeasurableSpace V] [BorelSpace V] {η : ℝ → V}

/-- **Multiplicity formula for rectifiable curves.** The density is integrated against
one-dimensional Hausdorff measure with multiplicity in the original parameter interval. -/
theorem _root_.BoundedVariationOn.arclengthLIntegral_eq_lintegral_encard_mul
    (hbv : BoundedVariationOn η (Icc a b)) (hc : ContinuousOn η (Icc a b)) (f : V → ℝ≥0∞) :
    arclengthLIntegral η (Icc a b) f =
      ∫⁻ y, ((Icc a b ∩ η ⁻¹' {y}).encard : ℝ≥0∞) * f y ∂μHE[1] := by
  rw [hbv.arclengthLIntegral_Icc hc]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  rw [(hbv.hasUnitSpeedOn_naturalParameterization hc hab).setLIntegral_eq_lintegral_encard_mul f]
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

section Elementary

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- The Bochner integral along a rectifiable curve with respect to arclength. It is intended
for curves of finite length and densities with finite integral of the norm. -/
def arclengthIntegral (γ : ℝ → X) (a b : ℝ) (f : X → F) : F :=
  ∫ u in Icc 0 (eVariationOn γ (Icc a b)).toReal, f (naturalParameterization γ (Icc a b) a u)

theorem arclengthIntegral_def (γ : ℝ → X) (a b : ℝ) (f : X → F) :
    arclengthIntegral γ a b f =
      ∫ u in Icc 0 (eVariationOn γ (Icc a b)).toReal,
        f (naturalParameterization γ (Icc a b) a u) := (rfl)

@[simp]
theorem arclengthIntegral_self (γ : ℝ → X) (a : ℝ) (f : X → F) :
    arclengthIntegral γ a a f = 0 := by
  simp [arclengthIntegral_def]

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

/-- The Bochner arclength integral distributes over sums of integrable densities. -/
theorem _root_.MeasureTheory.IntegrableOn.arclengthIntegral_add {f g : X → F}
    (hf : IntegrableOn (f ∘ naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal))
    (hg : IntegrableOn (g ∘ naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal)) :
    arclengthIntegral γ a b (f + g) = arclengthIntegral γ a b f + arclengthIntegral γ a b g := by
  simp only [arclengthIntegral_def, Pi.add_apply]
  exact integral_add hf hg

/-- Scalar multiplication commutes with Bochner arclength integration. -/
@[simp]
theorem arclengthIntegral_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (γ : ℝ → X) (a b : ℝ) (r : 𝕜) (f : X → F) :
    arclengthIntegral γ a b (r • f) = r • arclengthIntegral γ a b f := by
  simp only [arclengthIntegral_def, Pi.smul_apply, integral_smul]

end Elementary

section PseudoEMetric

variable [PseudoEMetricSpace X]

/-- Only the values of the Bochner density on the trace contribute to the integral. -/
theorem _root_.ContinuousOn.arclengthIntegral_congr (hc : ContinuousOn γ (Icc a b))
    {f g : X → F} (h : EqOn f g (γ '' Icc a b)) :
    arclengthIntegral γ a b f = arclengthIntegral γ a b g := by
  simp only [arclengthIntegral_def]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  · exact setIntegral_congr_fun measurableSet_Icc fun _ hu ↦
      h (hbv.mapsTo_naturalParameterization_Icc hc hab hu)
  · simp [not_ne_iff.mp hbv]

/-- The Bochner integral is independent of the extension of the curve outside the interval. -/
theorem _root_.ContinuousOn.arclengthIntegral_congr_path (hc : ContinuousOn γ (Icc a b))
    (h : EqOn γ γ' (Icc a b)) (f : X → F) :
    arclengthIntegral γ a b f = arclengthIntegral γ' a b f := by
  simp only [arclengthIntegral_def, ← eVariationOn.eq_of_eqOn h]
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  · exact setIntegral_congr_fun measurableSet_Icc fun _ hu ↦ congrArg f
      (hbv.eqOn_naturalParameterization_of_eqOn hc hab h hu)
  · simp [not_ne_iff.mp hbv]

end PseudoEMetric

section EMetric

variable [EMetricSpace X]

/-- A continuous increasing change of parameter preserves Bochner arclength integrals. -/
theorem _root_.ContinuousOn.arclengthIntegral_comp_of_monotoneOn {φ : ℝ → ℝ}
    (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) (hm : MonotoneOn φ (Icc c d))
    (hc' : φ c = a) (hd' : φ d = b) (f : X → F) :
    arclengthIntegral (γ ∘ φ) c d f = arclengthIntegral γ a b f := by
  rw [arclengthIntegral_def, arclengthIntegral_def, eVariationOn.comp_eq_of_monotoneOn γ φ hm,
    hφ.image_Icc_of_monotoneOn hcd hm, hc', hd']
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  case neg => simp [not_ne_iff.mp hbv]
  exact setIntegral_congr_fun measurableSet_Icc fun _ hu ↦ congrArg f
    (hbv.eqOn_naturalParameterization_comp_of_monotoneOn hc hcd hφ hm hc' hd' hu)

/-- Reversing orientation preserves the Bochner integral against arclength. -/
theorem _root_.ContinuousOn.arclengthIntegral_comp_of_antitoneOn {φ : ℝ → ℝ}
    (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) (hm : AntitoneOn φ (Icc c d))
    (hc' : φ c = b) (hd' : φ d = a) (f : X → F) :
    arclengthIntegral (γ ∘ φ) c d f = arclengthIntegral γ a b f := by
  rw [arclengthIntegral_eq_intervalIntegral, arclengthIntegral_eq_intervalIntegral,
    eVariationOn.comp_eq_of_antitoneOn γ φ hm, hφ.image_Icc_of_antitoneOn hcd hm, hc', hd']
  by_cases hbv : BoundedVariationOn γ (Icc a b)
  case neg => simp [not_ne_iff.mp hbv]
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
  have he := hbv.eqOn_naturalParameterization_Icc (hc.mono hsub) hcd hsub
  rw [← uIcc_of_le ENNReal.toReal_nonneg] at he
  rw [arclengthIntegral_eq_intervalIntegral]
  refine (intervalIntegral.integral_congr (fun _ hu ↦ congrArg f (he hu).symm)).trans ?_
  rw [intervalIntegral.integral_comp_add_left (fun u ↦ f (naturalParameterization γ (Icc a b) a u)),
    add_zero, ← hbv.locallyBoundedVariationOn.variationOnFromTo_eq_add_toReal_eVariationOn_Icc
      ha hsub hcd]

/-- Bochner arclength integrals of an integrable density add on adjacent subarcs. -/
theorem _root_.BoundedVariationOn.arclengthIntegral_add_adjacent_intervals
    (hbv : BoundedVariationOn γ (Icc a c))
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

/-- Integration against a measure of increments of cumulative length computes the Bochner
arclength integral. Repeated levels have zero measure, so the density can be arbitrary. -/
theorem _root_.BoundedVariationOn.arclengthIntegral_eq_setIntegral
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) {μ : Measure ℝ}
    (hμ : ∀ t ∈ Icc a b, μ (Ioc a t) = eVariationOn γ (Icc a t)) (f : X → F) :
    arclengthIntegral γ a b f = ∫ t in Ioc a b, f (γ t) ∂μ := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [arclengthIntegral_def, Ioc_eq_empty_of_le hba.le, Icc_eq_empty_of_lt hba]
  let s := variationOnFromTo γ (Icc a b) a
  have ha := left_mem_Icc.2 hab
  have hs : ContinuousOn s (Icc a b) :=
    hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc ha subset_rfl hc
  have hm : MonotoneOn s (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ha
  let C := {y | ∃ t ∈ Icc a b, ∃ u ∈ Icc a b, t < u ∧ s t = s u ∧ s t = y}
  have hC : C.Countable := hm.countable_setOf_eq_comp (g := id) (γ := s) (fun _ _ ↦ rfl)
  have hmap := hbv.map_variationOnFromTo_restrict_Ioc hc hμ
  have hnull : ∀ᵐ y ∂(μ.restrict (Ioc a b)).map s, y ∉ C := by
    rw [hmap]
    exact measure_eq_zero_iff_ae_notMem.mp (hC.measure_zero _)
  have hfull : ∀ᵐ t ∂μ.restrict (Ioc a b), t ∈ Icc a b \ s ⁻¹' C :=
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht).and
      (ae_of_ae_map ((hs.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc) hnull)
  obtain ⟨T, hT, hTm, hsub⟩ := Filter.IsMeasurablyGenerated.exists_measurable_subset
    (Filter.eventually_mem_set.mp hfull)
  have ht : T ⊆ Icc a b := fun _ hx ↦ (hsub hx).1
  have hinj : InjOn s T := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact ((hsub hx).2 ⟨x, ht hx, y, ht hy, h, he, rfl⟩).elim
    · exact h
    · exact ((hsub hy).2 ⟨y, ht hy, x, ht hx, h, he.symm, rfl⟩).elim
  have he := ContinuousOn.measurableEmbedding hTm (hs.mono ht) hinj
  have hr := Measure.restrict_eq_self_of_ae_mem (Filter.eventually_mem_set.mpr hT)
  rw [arclengthIntegral_def, ← hmap, ← hr]
  rw [← Measure.map_domRestrict_comap_subtypeVal _ hTm ((hs.mono ht).aemeasurable hTm),
    he.integral_map,
    ← integral_subtype_comap hTm (fun t ↦ f (γ t))]
  exact integral_congr_ae (.of_forall fun t ↦ congrArg f
    (hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha (ht t.property)))

end EMetric

variable [MetricSpace X]

/-- The Bochner speed formula for an absolutely continuous metric curve. No finiteness
assumption on the integral of the norm is needed, since change of measure preserves
integrability and both Bochner integrals vanish in the nonintegrable case. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthIntegral_eq_integral_metricDerivative_smul
    (hγ : AbsolutelyContinuousOnInterval γ a b) (f : X → F) :
    arclengthIntegral γ a b f =
      ∫ t in Icc a b, (metricDerivative γ t).toReal • f (γ t) := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [arclengthIntegral_def, Icc_eq_empty_of_lt hba]
  have hbv : BoundedVariationOn γ (Icc a b) := hγ.boundedVariationOn'.mono Icc_subset_uIcc
  have hc : ContinuousOn γ (Icc a b) := hγ.continuousOn'.mono Icc_subset_uIcc
  have hm := hγ.aemeasurable_metricDerivative
  have hfin := ae_lt_top' hm hγ.lintegral_metricDerivative_lt_top.ne
  rw [uIoc_of_le hab] at hm hfin
  rw [hbv.arclengthIntegral_eq_setIntegral hc hγ.withDensity_metricDerivative_Ioc,
    ← restrict_Ioc_eq_restrict_Icc, ← integral_withDensity_eq_integral_toReal_smul₀ hm hfin,
    ← restrict_withDensity measurableSet_Ioc]

/-- In finite dimensions the Bochner speed formula uses the norm of the derivative. -/
theorem _root_.AbsolutelyContinuousOnInterval.arclengthIntegral_eq_integral_norm_deriv_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {η : ℝ → V} (hη : AbsolutelyContinuousOnInterval η a b) (f : V → F) :
    arclengthIntegral η a b f = ∫ t in Icc a b, ‖deriv η t‖ • f (η t) := by
  rw [hη.arclengthIntegral_eq_integral_metricDerivative_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hη.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv] with t ht he
  rw [he (Icc_subset_uIcc ht), toReal_eNorm]

end Bochner

section Injective

variable {V : Type*} [EMetricSpace V] [MeasurableSpace V] [BorelSpace V] {η : ℝ → V}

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

namespace AbsolutelyContinuousOnInterval

variable {a b : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {γ : ℝ → X}

/-- An absolutely continuous metric curve pushes the speed-weighted interval measure forward
to one-dimensional Hausdorff measure weighted by the number of visits to each point. -/
theorem map_withDensity_metricDerivative_eq_withDensity_encard
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ((volume.restrict (Icc a b)).withDensity (TauCeti.metricDerivative γ)).map γ =
      μHE[1].withDensity fun y ↦ ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) := by
  have hc := hγ.continuousOn'.mono Icc_subset_uIcc
  have hbv := hγ.boundedVariationOn'.mono Icc_subset_uIcc
  rw [← restrict_Ioc_eq_restrict_Icc, ← restrict_withDensity measurableSet_Ioc]
  refine Measure.ext fun S hS ↦ ?_
  let w := S.indicator (1 : X → ℝ≥0∞)
  have hw : Measurable w := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS,
    lintegral_map' hw.aemeasurable ((hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)]
  rw [← hbv.arclengthLIntegral_eq_setLIntegral hc hγ.withDensity_metricDerivative_Ioc w,
    hbv.arclengthLIntegral_eq_lintegral_encard_mul hc]
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S <;> simp [w, hy]

/-- For an absolutely continuous metric curve injective on the open interval, the speed-weighted
measure pushes forward to one-dimensional Hausdorff measure on the trace. -/
theorem map_withDensity_metricDerivative_eq_euclideanHausdorffMeasure_restrict
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hinj : InjOn γ (Ioo a b)) :
    ((volume.restrict (Icc a b)).withDensity (TauCeti.metricDerivative γ)).map γ =
      μHE[1].restrict (γ '' Icc a b) := by
  have hc := hγ.continuousOn'.mono Icc_subset_uIcc
  have := Measure.nullSingletonClass_hausdorff X zero_lt_one
  rw [hγ.map_withDensity_metricDerivative_eq_withDensity_encard,
    Measure.euclideanHausdorffMeasure_one, withDensity_congr_ae hinj.ae_encard_fiber_eq_indicator,
    withDensity_indicator_one (isCompact_Icc.image_of_continuousOn hc).measurableSet]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → V}

/-- In finite dimensions an absolutely continuous curve pushes the interval measure weighted
by the norm of the derivative forward to Hausdorff measure with multiplicity. -/
theorem map_withDensity_enorm_deriv_eq_withDensity_encard
    (hη : AbsolutelyContinuousOnInterval η a b) :
    ((volume.restrict (Icc a b)).withDensity fun t ↦ ‖deriv η t‖ₑ).map η =
      μHE[1].withDensity fun y ↦ ((Icc a b ∩ η ⁻¹' {y}).encard : ℝ≥0∞) := by
  rw [← hη.map_withDensity_metricDerivative_eq_withDensity_encard,
    withDensity_congr_ae (ae_restrict_of_ae_restrict_of_subset Icc_subset_uIcc
      ((ae_restrict_iff' measurableSet_uIcc).2
        hη.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv))]

/-- In finite dimensions, if an absolutely continuous curve is injective on the open interval,
weighting by the norm of the derivative gives Hausdorff measure on the trace. -/
theorem map_withDensity_enorm_deriv_eq_euclideanHausdorffMeasure_restrict
    (hη : AbsolutelyContinuousOnInterval η a b) (hinj : InjOn η (Ioo a b)) :
    ((volume.restrict (Icc a b)).withDensity fun t ↦ ‖deriv η t‖ₑ).map η =
      μHE[1].restrict (η '' Icc a b) := by
  rw [← hη.map_withDensity_metricDerivative_eq_euclideanHausdorffMeasure_restrict hinj,
    withDensity_congr_ae (ae_restrict_of_ae_restrict_of_subset Icc_subset_uIcc
      ((ae_restrict_iff' measurableSet_uIcc).2
        hη.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv))]

end AbsolutelyContinuousOnInterval
