/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Ioc
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Stieltjes measures and variation

Throughout, the order topology of the linear order is second-countable, its closed intervals are
compact and it carries its Borel σ-algebra. The order may have gaps.

Let `f` be a right-continuous function of locally bounded variation on this order, with values in a
pseudo-extended-metric space. Its cumulative variation `|f| = variationOnFromTo f univ x₀` from a
base point `x₀` is monotone and right-continuous, so it has a Stieltjes measure
`d|f| = stieltjesMeasureOfMono |f|`. This file computes the mass of `(a, b]` for this measure, and
shows that for `a ≤ b` it is at least the distance between `f a` and `f b`.

Suppose moreover that `f` has values in a normed space and has a density `g` for `d|f|`, that is
`f t - f s = ∫ u in (s, t], g u d|f|` for all `s ≤ t`, integrable on the intervals `(s, t]`. Then
`‖g‖ = 1` almost everywhere for `d|f|`. If the bound `‖g‖ ≤ 1` is known, the conclusion does not
need compact closed intervals.

For a monotone right-continuous real function `f`, the total mass of the Stieltjes measure
`stieltjesMeasureOfMono f` is the total variation of `f`.

## Main statements

* `Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn`: the total mass of the Stieltjes measure of
  a monotone right-continuous function is its total variation, finite or not.
* `LocallyBoundedVariationOn.stieltjesMeasureOfMono_variationOnFromTo_Ioc`: the mass of `(a, b]`
  is `ENNReal.ofReal (|f| b - |f| a)`, that is `|f| b - |f| a` if `a ≤ b` and `0` otherwise.
* `LocallyBoundedVariationOn.edist_le_stieltjesMeasureOfMono_variationOnFromTo`: for `a ≤ b`,
  the distance between `f a` and `f b` is at most the mass of `(a, b]`.
* `LocallyBoundedVariationOn.ae_norm_eq_one_of_setIntegral_Ioc_variationOnFromTo`: a density of `f`
  for `d|f|` has norm one almost everywhere.
* `LocallyBoundedVariationOn.ae_norm_eq_one_of_ae_norm_le_one_of_setIntegral_Ioc_variationOnFromTo`:
  the same for a density bounded by one, when closed intervals need not be compact.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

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

omit [CompactIccSpace R] in
/-- **A density bounded by one of a function for its variation has norm one.** Let `g` be a density
of a function `f` of locally bounded variation for its cumulative variation from a base point `a`,
with `‖g‖ ≤ 1` almost everywhere. Then `‖g‖ = 1` almost everywhere. Closed intervals need not be
compact. If they are, the bound on `g` can be replaced by integrability, see
`LocallyBoundedVariationOn.ae_norm_eq_one_of_setIntegral_Ioc_variationOnFromTo`. -/
theorem ae_norm_eq_one_of_ae_norm_le_one_of_setIntegral_Ioc_variationOnFromTo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : R → F} {a : R}
    (hf : LocallyBoundedVariationOn f univ)
    (hgm : AEStronglyMeasurable g (stieltjesMeasureOfMono (variationOnFromTo f univ a)))
    (hg : ∀ᵐ t ∂stieltjesMeasureOfMono (variationOnFromTo f univ a), ‖g t‖ ≤ 1)
    (hint : ∀ s t, s ≤ t →
      ∫ u in Ioc s t, g u ∂stieltjesMeasureOfMono (variationOnFromTo f univ a) = f t - f s) :
    ∀ᵐ t ∂stieltjesMeasureOfMono (variationOnFromTo f univ a), ‖g t‖ = 1 := by
  set V := variationOnFromTo f univ a
  set μ := stieltjesMeasureOfMono V
  have hV : Monotone V := monotoneOn_univ.1 (variationOnFromTo.monotoneOn hf (mem_univ _))
  have key (s b : R) : ∀ᵐ t ∂μ, t ∈ Ioc s b → ‖g t‖ = 1 := by
    rcases le_total b s with hbs | hsb
    · simp [Ioc_eq_empty_of_le hbs]
    have hfin : μ (Ioc s b) ≠ ∞ := stieltjesMeasureOfMono_Ioc_ne_top _ _ _
    have hgi : IntegrableOn g (Ioc s b) μ :=
      .of_bound hfin.lt_top hgm.restrict 1 (ae_restrict_of_ae hg)
    -- The variation of `f` on `[s, b]` is at most the integral of `‖g‖`.
    have hle : V b - V s ≤ ∫ t in Ioc s b, ‖g t‖ ∂μ := by
      refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 ?_
      rw [hf.ofReal_variationOnFromTo_sub (mem_univ _) (mem_univ _) (mem_univ _), univ_inter]
      refine (eVariationOn.le_of_edist_le fun x hx y hy _ ↦ ?_).trans
        ((eVariationOn.mono _ Icc_subset_Iic_self).trans hgi.eVariationOn_integral_Ioc_le)
      rw [hint _ _ hx.1, hint _ _ hy.1, edist_sub_right]
    have hone : ∫ t in Ioc s b, ‖g t‖ ∂μ = ∫ _ in Ioc s b, (1 : ℝ) ∂μ := by
      refine le_antisymm (integral_mono_ae hgi.norm (integrableOn_const hfin)
        (ae_restrict_of_ae hg)) ?_
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact (ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (hV hsb))
        (stieltjesMeasureOfMono_Ioc_le V s b)).trans hle
    exact (ae_restrict_iff' measurableSet_Ioc).1 <| (integral_eq_iff_of_ae_le hgi.norm
      (integrableOn_const hfin) (ae_restrict_of_ae hg)).1 hone
  have : Nonempty R := ⟨a⟩
  obtain ⟨x, y, -, hxy⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
  filter_upwards [ae_all_iff.2 fun n ↦ key (x n) (y n),
    measure_eq_zero_iff_ae_notMem.1 (stieltjesMeasureOfMono_botSet V)] with t ht hbot
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hxy.ge hbot)
  exact ht n hn

/-- **The density of a function for its variation has norm one.** On a linear order with compact
closed intervals, let `g` be a density of a function `f` of locally bounded variation for its
cumulative variation from a base point `a`, integrable on the intervals `(s, t]`. Then `‖g‖ = 1`
almost everywhere. The order need not have a least element. The function `f` need not be
right-continuous, but if its cumulative variation is not, the statement is void: the measure is
zero. -/
theorem ae_norm_eq_one_of_setIntegral_Ioc_variationOnFromTo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : R → F} {a : R} (hf : LocallyBoundedVariationOn f univ)
    (hgi : ∀ s t, IntegrableOn g (Ioc s t) (stieltjesMeasureOfMono (variationOnFromTo f univ a)))
    (hint : ∀ s t, s ≤ t →
      ∫ u in Ioc s t, g u ∂stieltjesMeasureOfMono (variationOnFromTo f univ a) = f t - f s) :
    ∀ᵐ t ∂stieltjesMeasureOfMono (variationOnFromTo f univ a), ‖g t‖ = 1 := by
  set V := variationOnFromTo f univ a
  have hV : Monotone V := monotoneOn_univ.1 (variationOnFromTo.monotoneOn hf (mem_univ _))
  by_cases hV_rc : IsRightContinuous V
  swap
  · simp [stieltjesMeasureOfMono_of_not fun h ↦ hV_rc h.2]
  by_cases hF : CompleteSpace F
  swap
  · -- All the integrals are zero, so zero is a density, and the measure is zero.
    have h0 := hf.ae_norm_eq_one_of_ae_norm_le_one_of_setIntegral_Ioc_variationOnFromTo (a := a)
      (g := 0) aestronglyMeasurable_zero (by simp) fun s t hst ↦ by
        rw [← hint s t hst, integral_of_not_completeSpace hF, integral_of_not_completeSpace hF]
    exact h0.mono fun t ht ↦ by simp at ht
  have hgm : AEStronglyMeasurable g (stieltjesMeasureOfMono V) := by
    have : Nonempty R := ⟨a⟩
    obtain ⟨x, y, -, hxy⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
    rw [← Measure.restrict_eq_self_of_ae_mem (s := botSetᶜ) (μ := stieltjesMeasureOfMono V)
      (measure_eq_zero_iff_ae_notMem.1 (stieltjesMeasureOfMono_botSet V)), ← hxy]
    exact aestronglyMeasurable_iUnion_iff.2 fun n ↦ (hgi _ _).aestronglyMeasurable
  refine hf.ae_norm_eq_one_of_ae_norm_le_one_of_setIntegral_Ioc_variationOnFromTo hgm ?_ hint
  refine ae_norm_le_of_forall_norm_setIntegral_Ioc_le (C := 1) (stieltjesMeasureOfMono_botSet V)
    (stieltjesMeasureOfMono_Ioc_ne_top V) hgi fun s t hst ↦ ?_
  have h := hf.edist_le_ofReal_variationOnFromTo_sub (mem_univ a) (mem_univ s) (mem_univ t) hst
  rw [edist_comm, edist_dist, dist_eq_norm,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hV hst))] at h
  rwa [hint s t hst, NNReal.coe_one, one_mul,
    hV.measureReal_stieltjesMeasureOfMono_Ioc hV_rc hst]

end LocallyBoundedVariationOn
