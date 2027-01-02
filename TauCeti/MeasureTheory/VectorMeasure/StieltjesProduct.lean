/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Prod

/-!
# Integration by parts on a finite horizon

Bounded-variation paths `f` and `g` on a closed horizon satisfy the Stieltjes product rule with
both endpoint terms, over a subinterval `(c, d]`, when `g` is right-continuous, `f` is
right-continuous at `c` and `d`, and `f` does not jump from the left on `(c, d]`. The time order may
have gaps, as in `ℕ`; not jumping from the left then includes `f x = f y` whenever `x ⋖ y`.
In particular the rule holds for right-continuous paths without jumps. The integrals use
`BoundedVariationOn.vectorMeasureIcc`, so they exclude an initial atom and require no assumptions
on either path outside the horizon.
The formula holds on every subinterval of that same horizon, without reconstructing the
integrator's measure at each observation time. It applies to general continuous bilinear
pairings, including multiplication, scalar multiplication and inner products.

This supplies the finite-variation product rule used in change-of-variables and
integrating-factor arguments. It does not identify a pathwise integral with a stochastic
integral, and an integrand `f` which jumps from the left has to be replaced by its left limits.

## Provenance

As in Mathlib's `BoundedVariationOn.setIntegral_Icc_rightLim_sub_leftLim_eq`, in
`Mathlib/MeasureTheory/VectorMeasure/IntegrationByParts.lean` (Copyright (c) 2026 Sébastien Gouëzel,
author Sébastien Gouëzel, Apache 2.0), the formula follows from Fubini's theorem applied to the
indicator of a triangle. Mathlib's statements assume a dense order; here the masses of the intervals
are those of `BoundedVariationOn.vectorMeasureIcc`, which does not need density.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition,
  Chapter I, finite-variation integration.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace BoundedVariationOn

variable {α E F G : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [CompactIccSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {f : α → E} {g : α → F} {a b c d : α}

omit [CompactIccSpace α] in
/-- A path of bounded variation on `[a, b]` is integrable on every subinterval `(c, d]` of the
horizon against a vector measure of finite variation. -/
private theorem integrableOn_Ioc_of_boundedVariationOn_Icc {H V : Type*} [NormedAddCommGroup H]
    [NormedAddCommGroup V] {h : α → H} (hh : BoundedVariationOn h (Icc a b))
    (μ : VectorMeasure α V) [IsFiniteMeasure μ.variation] (hc : a ≤ c) (hd : d ≤ b) :
    μ.IntegrableOn h (Ioc c d) := by
  change Integrable h (μ.restrict (Ioc c d)).variation
  rw [VectorMeasure.variation_restrict measurableSet_Ioc]
  rcases le_or_gt d c with hdc | hcd
  · simp [Ioc_eq_empty_of_le hdc]
  have hab : a ≤ b := hc.trans (hcd.le.trans hd)
  have hh' : BoundedVariationOn (IccExtend hab (h ∘ Subtype.val)) univ :=
    (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hh
  exact hh'.integrable.restrict.congr ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
    IccExtend_of_mem hab _ ⟨hc.trans hx.1.le, hx.2.trans hd⟩)

omit [CompactIccSpace α] in
/-- The product rule for two vector measures of finite variation whose masses on the intervals
`[y, d]` and `(c, x]` are the increments of `f` and `g`. It is Fubini's theorem on the triangle
`{(x, y) | y ≤ x}`. -/
private theorem setIntegral_Ioc_eq_sub_of_apply {μ : VectorMeasure α E} {ν : VectorMeasure α F}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] (B : E →L[ℝ] F →L[ℝ] G)
    (hfi : ν.IntegrableOn f (Ioc c d)) (hgi : μ.IntegrableOn g (Ioc c d))
    (hμ : ∀ y ∈ Ioc c d, μ (Icc y d) = f d - f y)
    (hν : ∀ x ∈ Ioc c d, ν (Ioc c x) = g x - g c)
    (hμd : μ (Ioc c d) = f d - f c) (hνd : ν (Ioc c d) = g d - g c) :
    ∫ᵛ x in Ioc c d, f x ∂[B; ν] =
      B (f d) (g d) - B (f c) (g c) - ∫ᵛ x in Ioc c d, g x ∂[B.flip; μ] := by
  have hswap : ∫ᵛ x in Ioc c d, ∫ᵛ y in Ioc c d, (Iic x).indicator 1 y ∂•ν ∂[B.flip; μ] =
      ∫ᵛ y in Ioc c d, ∫ᵛ x in Ioc c d, (Iic x).indicator 1 y ∂•μ ∂[B; ν] :=
    VectorMeasure.integral_integral_smul_swap <|
      (integrable_const (1 : ℝ)).indicator (measurableSet_le measurable_snd measurable_fst)
  have hl : ∫ᵛ x in Ioc c d, ∫ᵛ y in Ioc c d, (Iic x).indicator 1 y ∂•ν ∂[B.flip; μ] =
      ∫ᵛ x in Ioc c d, g x ∂[B.flip; μ] - B (f d - f c) (g c) := by
    have h : EqOn (fun x ↦ ∫ᵛ y in Ioc c d, (Iic x).indicator 1 y ∂•ν) (fun x ↦ g x - g c)
        (Ioc c d) := fun x hx ↦ by
      beta_reduce
      rw [Pi.one_def, VectorMeasure.integral_indicator_const _ measurableSet_Iic,
        VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Iic,
        Iic_inter_Ioc_of_le hx.2, hν x hx]
      simp
    rw [VectorMeasure.setIntegral_congr_fun h,
      VectorMeasure.integral_fun_sub hgi (integrable_const _), VectorMeasure.integral_const,
      VectorMeasure.restrict_apply _ measurableSet_Ioc MeasurableSet.univ, univ_inter, hμd,
      B.flip_apply]
  have hr : ∫ᵛ y in Ioc c d, ∫ᵛ x in Ioc c d, (Iic x).indicator 1 y ∂•μ ∂[B; ν] =
      B (f d) (g d - g c) - ∫ᵛ y in Ioc c d, f y ∂[B; ν] := by
    have h : EqOn (fun y ↦ ∫ᵛ x in Ioc c d, (Iic x).indicator 1 y ∂•μ) (fun y ↦ f d - f y)
        (Ioc c d) := fun y hy ↦ by
      have h_ind : (fun x ↦ (Iic x).indicator (1 : α → ℝ) y) =
          (Ici y).indicator fun _ ↦ (1 : ℝ) := by
        ext x
        simp [indicator_apply]
      have h_inter : Ici y ∩ Ioc c d = Icc y d := by
        ext x
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy.1.trans_le h.1, h.2⟩⟩
      beta_reduce
      rw [h_ind, VectorMeasure.integral_indicator_const _ measurableSet_Ici,
        VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ici, h_inter, hμ y hy]
      simp
    rw [VectorMeasure.setIntegral_congr_fun h,
      VectorMeasure.integral_fun_sub (integrable_const _) hfi, VectorMeasure.integral_const,
      VectorMeasure.restrict_apply _ measurableSet_Ioc MeasurableSet.univ, univ_inter, hνd]
  rw [hl, hr] at hswap
  simp only [map_sub, sub_apply] at hswap
  linear_combination (norm := abel) hswap

omit [NormedSpace ℝ E] in
/-- If `f` does not jump from the left at `y`, then the finite-horizon measure of `[y, d]` is
`f d - f y`. -/
private theorem vectorMeasureIcc_Icc_of_no_left_jump (hf : BoundedVariationOn f (Icc a b))
    (hab : a ≤ b) {y : α} (hay : a < y) (hyd : y ≤ d) (hdb : d ≤ b)
    (hfd : ContinuousWithinAt f (Icc d b) d) (hfl : ContinuousWithinAt f (Iic y) y)
    (hfcov : ∀ x, x ⋖ y → f x = f y) :
    hf.vectorMeasureIcc hab (Icc y d) = f d - f y := by
  have hF := (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  have hFf : EqOn (IccExtend hab (f ∘ Subtype.val)) f (Icc a b) :=
    fun x hx ↦ IccExtend_of_mem hab _ hx
  have hFd : (IccExtend hab (f ∘ Subtype.val)).rightLim d = f d := by
    rw [(TauCeti.continuousWithinAt_IccExtend_Ici hab (fun _ ↦ hfd)).rightLim_eq,
      hFf ⟨hay.le.trans hyd, hdb⟩]
  rw [vectorMeasureIcc_def, VectorMeasure.restrict_eq_self _ measurableSet_Ioc measurableSet_Icc
      fun x hx ↦ ⟨hay.trans_le hx.1, hx.2.trans hdb⟩,
    ← Icc_union_Ioc_eq_Icc le_rfl hyd, Icc_self,
    VectorMeasure.of_union (by simp) (measurableSet_singleton y) measurableSet_Ioc,
    hF.stieltjesMeasure_Ioc hyd, hFd]
  by_cases h : ∃ x, x ⋖ y
  · obtain ⟨x, hx⟩ := h
    rw [hF.stieltjesMeasure_singleton_of_covBy hx, rightLim_eq_of_eq_bot _ hx.nhdsGT,
      hFf ⟨hx.le_of_lt hay, hx.le.trans (hyd.trans hdb)⟩, hfcov x hx]
    abel
  · push Not at h
    have heq : IccExtend hab (f ∘ Subtype.val) =ᶠ[𝓝[≤] y] f := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hay)] with x hxy hax
      exact hFf ⟨hax.le, hxy.trans (hyd.trans hdb)⟩
    rw [hF.stieltjesMeasure_singleton_of_forall_not_covBy h,
      (hfl.congr_of_eventuallyEq heq (hFf ⟨hay.le, hyd.trans hdb⟩)).leftLim_eq,
      hFf ⟨hay.le, hyd.trans hdb⟩]
    abel

/-- Integration by parts for BV paths on a finite horizon, over any subinterval `(c, d]`: the path
`g` is right-continuous on `[c, d]`, and `f` is right-continuous at `c` and `d` and does not jump
from the left on `(c, d]`, that is, `f` is continuous from the left at the points of `(c, d]` and
`f x = f y` whenever `x ⋖ y` with `y ∈ (c, d]`. In particular the formula holds for right-continuous
paths without jumps. The measures are constructed on `[a,b]`, while the two integrals are over
`(c,d]`. No regularity or variation bound outside `[a,b]` is required. -/
theorem setIntegral_Ioc_vectorMeasureIcc_eq_sub
    (hf : BoundedVariationOn f (Icc a b)) (hg : BoundedVariationOn g (Icc a b))
    (hab : a ≤ b) (B : E →L[ℝ] F →L[ℝ] G) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d)
    (hfc : ContinuousWithinAt f (Icc c b) c) (hfd : ContinuousWithinAt f (Icc d b) d)
    (hfl : ∀ y ∈ Ioc c d, ContinuousWithinAt f (Iic y) y)
    (hfcov : ∀ x y, x ⋖ y → y ∈ Ioc c d → f x = f y)
    (hgr : ∀ x ∈ Icc c d, ContinuousWithinAt g (Icc x b) x) :
    ∫ᵛ x in Ioc c d, f x ∂[B; hg.vectorMeasureIcc hab] =
      B (f d) (g d) - B (f c) (g c) -
        ∫ᵛ x in Ioc c d, g x ∂[B.flip; hf.vectorMeasureIcc hab] := by
  have hgc := hgr c (left_mem_Icc.2 hcd)
  refine setIntegral_Ioc_eq_sub_of_apply B
    (integrableOn_Ioc_of_boundedVariationOn_Icc hf _ hc.1 hd.2)
    (integrableOn_Ioc_of_boundedVariationOn_Icc hg _ hc.1 hd.2)
    (fun y hy ↦ hf.vectorMeasureIcc_Icc_of_no_left_jump hab (hc.1.trans_lt hy.1) hy.2 hd.2 hfd
      (hfl y hy) fun x hx ↦ hfcov x y hx hy) (fun x hx ↦ ?_)
    (hf.vectorMeasureIcc_Ioc hab hfc hfd hc hd hcd)
    (hg.vectorMeasureIcc_Ioc hab hgc (hgr d (right_mem_Icc.2 hcd)) hc hd hcd)
  exact hg.vectorMeasureIcc_Ioc hab hgc (hgr x (Ioc_subset_Icc_self hx)) hc
    ⟨hc.1.trans hx.1.le, hx.2.trans hd.2⟩ hx.1.le

end BoundedVariationOn
