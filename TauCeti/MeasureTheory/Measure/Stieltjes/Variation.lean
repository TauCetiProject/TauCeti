/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Stieltjes measures and variation

Throughout, the order topology of the linear order is second-countable, its closed intervals are
compact and it carries its Borel σ-algebra. The order may have gaps.

Let `f` be a right-continuous function of locally bounded variation on this order, with values in a
pseudo-extended-metric space. Its cumulative variation
`|f| = variationOnFromTo f univ x₀` from a base point `x₀` is monotone and right-continuous, so it
has a Stieltjes measure `d|f| = stieltjesMeasureOfMono |f|`. This file computes the mass of
`(a, b]` for this measure, and shows that for `a ≤ b` it is at least the distance between `f a`
and `f b`.

For a monotone right-continuous real function `f`, the total mass of the Stieltjes measure
`stieltjesMeasureOfMono f` is the total variation of `f`. Consequently, integrating a function
bounded by `1` against this measure gives a function of `t`, the integral over `(a, t]`, whose total
variation is at most that of `f`.

## Main statements

* `Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn`: the total mass of the Stieltjes measure of
  a monotone right-continuous function is its total variation, finite or not.
* `Monotone.eVariationOn_integral_Ioc_stieltjesMeasureOfMono_le`: the total variation of
  `t ↦ ∫ s in Ioc a t, g s ∂df` is at most that of `f`, if `‖g‖ ≤ 1` almost everywhere.
* `LocallyBoundedVariationOn.stieltjesMeasureOfMono_variationOnFromTo_Ioc`: the mass of `(a, b]`
  is `ENNReal.ofReal (|f| b - |f| a)`, that is `|f| b - |f| a` if `a ≤ b` and `0` otherwise.
* `LocallyBoundedVariationOn.edist_le_stieltjesMeasureOfMono_variationOnFromTo`: for `a ≤ b`,
  the distance between `f a` and `f b` is at most the mass of `(a, b]`.
-/

public section

open MeasureTheory Set TauCeti

/-- On a linear order whose order topology is second-countable and whose closed intervals are
compact, the total mass of the Stieltjes measure of a monotone right-continuous function `f` is the
total variation of `f`. Both may be infinite. -/
theorem Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn {R : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] [CompactIccSpace R] {f : R → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f univ = eVariationOn f univ := by
  have h_Ioc (a b : R) : stieltjesMeasureOfMono f (Ioc a b) = eVariationOn f (univ ∩ Icc a b) := by
    rw [hf.stieltjesMeasureOfMono_Ioc hf_rc,
      (hf.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)]
  apply le_antisymm
  · cases isEmpty_or_nonempty R
    · simp [univ_eq_empty_iff.2 ‹IsEmpty R›]
    -- Up to the bottom element, which has mass `0`, `R` is an increasing union of intervals.
    obtain ⟨u, v, h_mono, h_union⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
    rw [← measure_of_measure_compl_eq_zero (s := botSetᶜ) (by simp), ← h_union,
      h_mono.measure_iUnion]
    exact iSup_le fun n ↦ (h_Ioc _ _).trans_le (eVariationOn.mono f inter_subset_left)
  · rw [eVariationOn.eq_biSup_inter_Icc]
    exact iSup₂_le fun p _ ↦ (h_Ioc _ _).symm.trans_le (measure_mono (subset_univ _))

/-- Integrating a function bounded by `1` against the Stieltjes measure of a monotone
right-continuous function `f` does not increase the total variation: that of
`t ↦ ∫ s in Ioc a t, g s ∂df` is at most that of `f`. Both may be infinite. -/
theorem Monotone.eVariationOn_integral_Ioc_stieltjesMeasureOfMono_le {R E : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] [CompactIccSpace R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R → ℝ} (hf : Monotone f) (hf_rc : IsRightContinuous f) {g : R → E}
    (hg : AEStronglyMeasurable g (stieltjesMeasureOfMono f))
    (hg_le : ∀ᵐ s ∂stieltjesMeasureOfMono f, ‖g s‖ ≤ 1) (a : R) :
    eVariationOn (fun t ↦ ∫ s in Ioc a t, g s ∂stieltjesMeasureOfMono f) univ
      ≤ eVariationOn f univ := by
  refine (eVariationOn_integral_Ioc_le_lintegral fun _ ↦ hg.restrict).trans ?_
  rw [← hf.stieltjesMeasureOfMono_univ_eq_eVariationOn hf_rc, ← lintegral_one]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae (hg_le.mono fun s hs ↦ ?_))
  rwa [← ofReal_norm, ENNReal.ofReal_le_one]

namespace LocallyBoundedVariationOn

variable {R E : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [CompactIccSpace R]
  [PseudoEMetricSpace E] {f : R → E}

/-- The Stieltjes measure of the cumulative variation `|f|` of a right-continuous function `f` of
locally bounded variation gives mass `ENNReal.ofReal (|f| b - |f| a)` to `(a, b]`. This is
`|f| b - |f| a` if `a ≤ b`, and `0` if `b ≤ a`, when the interval is empty. -/
theorem stieltjesMeasureOfMono_variationOnFromTo_Ioc (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (x₀ a b : R) :
    stieltjesMeasureOfMono (variationOnFromTo f univ x₀) (Ioc a b) =
      ENNReal.ofReal (variationOnFromTo f univ x₀ b - variationOnFromTo f univ x₀ a) :=
  (monotoneOn_univ.1 (variationOnFromTo.monotoneOn hf (mem_univ _))).stieltjesMeasureOfMono_Ioc
    (hf.isRightContinuous_variationOnFromTo hf_rc x₀) a b

/-- The Stieltjes measure of the cumulative variation of a right-continuous function `f` of locally
bounded variation dominates the increments of `f`: for `a ≤ b`, the distance between `f a` and `f b`
is at most the mass of `(a, b]`. -/
theorem edist_le_stieltjesMeasureOfMono_variationOnFromTo
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) (x₀ : R) {a b : R}
    (hab : a ≤ b) :
    edist (f a) (f b) ≤ stieltjesMeasureOfMono (variationOnFromTo f univ x₀) (Ioc a b) := by
  rw [hf.stieltjesMeasureOfMono_variationOnFromTo_Ioc hf_rc]
  exact hf.edist_le_ofReal_variationOnFromTo_sub (mem_univ _) (mem_univ _) (mem_univ _) hab

end LocallyBoundedVariationOn
