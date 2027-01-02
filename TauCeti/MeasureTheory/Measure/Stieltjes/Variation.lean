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

Throughout, the order topology of the linear order is second-countable and the order carries its
Borel σ-algebra. The order may have gaps. Closed intervals are assumed compact, except in the upper
bounds by the total variation in the namespace `TauCeti` below.

Let `f` be a right-continuous function of locally bounded variation on this order, with values in a
pseudo-extended-metric space. Its cumulative variation
`|f| = variationOnFromTo f univ x₀` from a base point `x₀` is monotone and right-continuous, so it
has a Stieltjes measure `d|f| = stieltjesMeasureOfMono |f|`. This file computes the mass of
`(a, b]` for this measure, and shows that for `a ≤ b` it is at least the distance between `f a`
and `f b`.

For every real function `f`, the total mass of the Stieltjes measure `stieltjesMeasureOfMono f` is
at most the total variation of `f`, with equality if `f` is monotone and right-continuous and closed
intervals are compact. Consequently, if a function `g` is a.e. strongly measurable and bounded by
a constant `C` almost everywhere on `(a, ∞)` for this measure, then the total variation of the
integral of `g` over `(a, t]`, as a function of `t`, is at most `C` times that of `f`.

The measure `stieltjesMeasureOfMono f` is `0` unless `f` is monotone and right-continuous, so these
bounds have content only for such `f`: the integrals are not signed Stieltjes integrals against a
general function of bounded variation.

## Main statements

* `TauCeti.stieltjesMeasureOfMono_univ_le_eVariationOn`: the total mass of the Stieltjes measure of
  a real function is at most its total variation.
* `Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn`: the total mass of the Stieltjes measure of
  a monotone right-continuous function is its total variation, finite or not.
* `TauCeti.setLIntegral_enorm_stieltjesMeasureOfMono_le`: the integral of `‖g‖` over a set is at
  most `C` times the total variation of `f`, if `‖g‖ ≤ C` almost everywhere on the set.
* `TauCeti.eVariationOn_integral_Ioc_stieltjesMeasureOfMono_le`: the total variation of
  `t ↦ ∫ s in Ioc a t, g s ∂df` is at most `C` times that of `f`, if `g` is a.e. strongly measurable
  and `‖g‖ ≤ C` almost everywhere after `a`.
* `LocallyBoundedVariationOn.stieltjesMeasureOfMono_variationOnFromTo_Ioc`: the mass of `(a, b]`
  is `ENNReal.ofReal (|f| b - |f| a)`, that is `|f| b - |f| a` if `a ≤ b` and `0` otherwise.
* `LocallyBoundedVariationOn.edist_le_stieltjesMeasureOfMono_variationOnFromTo`: for `a ≤ b`,
  the distance between `f a` and `f b` is at most the mass of `(a, b]`.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace TauCeti

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [MeasurableSpace R]
  [BorelSpace R] [SecondCountableTopology R]

/-- The total mass of the Stieltjes measure of a function `f` is at most the total variation of `f`.
This upper bound holds for every `f` and without compactness of closed intervals; see
`Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn` for the equality. -/
theorem stieltjesMeasureOfMono_univ_le_eVariationOn (f : R → ℝ) :
    stieltjesMeasureOfMono f univ ≤ eVariationOn f univ := by
  cases isEmpty_or_nonempty R
  · simp [univ_eq_empty_iff.2 ‹IsEmpty R›]
  -- Up to the bottom element, which has mass `0`, `R` is an increasing union of intervals.
  obtain ⟨u, v, h_mono, h_union⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
  rw [← measure_of_measure_compl_eq_zero (s := botSetᶜ) (by simp), ← h_union, h_mono.measure_iUnion]
  refine iSup_le fun n ↦ (stieltjesMeasureOfMono_Ioc_le f _ _).trans ?_
  refine le_trans ?_ (eVariationOn.edist_le f (mem_univ (v n)) (mem_univ (u n)))
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- If a function `g` is bounded by `C` almost everywhere on a set `s` for the Stieltjes measure of
a function `f`, then the integral of `‖g‖` over `s` is at most `C` times the total variation
of `f`. -/
theorem setLIntegral_enorm_stieltjesMeasureOfMono_le {E : Type*} [SeminormedAddGroup E] (f : R → ℝ)
    {g : R → E} {s : Set R} {C : ℝ≥0}
    (hg_le : ∀ᵐ x ∂(stieltjesMeasureOfMono f).restrict s, ‖g x‖ ≤ C) :
    ∫⁻ x in s, ‖g x‖ₑ ∂stieltjesMeasureOfMono f ≤ C * eVariationOn f univ := by
  refine (lintegral_mono_ae (g := fun _ ↦ (C : ℝ≥0∞))
    (hg_le.mono fun x hx ↦ eNorm_le_coe.2 (mod_cast hx))).trans ?_
  rw [setLIntegral_const]
  exact mul_le_mul' le_rfl
    ((measure_mono (subset_univ s)).trans (stieltjesMeasureOfMono_univ_le_eVariationOn f))

/-- Integrating a function bounded by `C` almost everywhere against the Stieltjes measure of a
function `f` multiplies the total variation by at most `C`: that of `t ↦ ∫ s in Ioc a t, g s ∂df` is
at most `C` times that of `f`, if `g` is a.e. strongly measurable. Both may be infinite. Only the
values of `g` after `a` matter: the two assumptions on `g` are made for the restriction of `df` to
`(a, ∞)`. This holds for every `f`, since the Stieltjes measure is `0` unless `f` is monotone and
right-continuous. -/
theorem eVariationOn_integral_Ioc_stieltjesMeasureOfMono_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : R → ℝ) {g : R → E} (a : R) {C : ℝ≥0}
    (hg : AEStronglyMeasurable g ((stieltjesMeasureOfMono f).restrict (Ioi a)))
    (hg_le : ∀ᵐ s ∂(stieltjesMeasureOfMono f).restrict (Ioi a), ‖g s‖ ≤ C) :
    eVariationOn (fun t ↦ ∫ s in Ioc a t, g s ∂stieltjesMeasureOfMono f) univ
      ≤ C * eVariationOn f univ :=
  (eVariationOn_integral_Ioc_le_lintegral fun _ ↦ hg.mono_set Ioc_subset_Ioi_self).trans
    (setLIntegral_enorm_stieltjesMeasureOfMono_le f hg_le)

end TauCeti

/-- On a linear order whose order topology is second-countable and whose closed intervals are
compact, the total mass of the Stieltjes measure of a monotone right-continuous function `f` is the
total variation of `f`. Both may be infinite. -/
theorem Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn {R : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] [CompactIccSpace R] {f : R → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f univ = eVariationOn f univ := by
  refine le_antisymm (stieltjesMeasureOfMono_univ_le_eVariationOn f) ?_
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p _ ↦ le_trans ?_ (measure_mono (subset_univ (Ioc p.1 p.2)))
  rw [hf.stieltjesMeasureOfMono_Ioc hf_rc,
    (hf.monotoneOn univ).eVariationOn_eq (mem_univ p.1) (mem_univ p.2)]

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
