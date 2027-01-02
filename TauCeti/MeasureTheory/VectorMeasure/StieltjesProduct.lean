/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# Integration by parts on a finite horizon

Bounded-variation paths `f` and `g` on a closed horizon `[a, b]` satisfy the Stieltjes product rule
with both endpoint terms, over a subinterval `(c, d]`, when `g` is right-continuous at the points of
`[c, d]`, `f` is right-continuous at `c` and `d`, and `f` does not jump from the left on `(c, d]`.
Right continuity is meant within the horizon. The time order may have gaps, as in `ℕ`; not jumping
from the left then includes `f x = f y` whenever `x ⋖ y`. In particular the rule holds for
right-continuous paths without jumps. The integrals use
`BoundedVariationOn.vectorMeasureIcc`, so they exclude an initial atom and require no assumptions
on either path outside the horizon.
The formula holds on every subinterval of that same horizon, without reconstructing the
integrator's measure at each observation time. It applies to general continuous bilinear
pairings, including multiplication, scalar multiplication and inner products.

This supplies the finite-variation product rule used in change-of-variables and
integrating-factor arguments. It does not identify a pathwise integral with a stochastic
integral, and it does not cover integrands `f` which jump from the left on `(c, d]`.

## Provenance

As in Mathlib's `BoundedVariationOn.setIntegral_Icc_rightLim_sub_leftLim_eq`, in
`Mathlib/MeasureTheory/VectorMeasure/IntegrationByParts.lean` (Copyright (c) 2026 Sébastien Gouëzel,
author Sébastien Gouëzel, Apache 2.0), the formula follows from Fubini's theorem applied to the
indicator of a triangle, through `MeasureTheory.VectorMeasure.setIntegral_Ioc_eq_sub_of_apply`.
Mathlib's statements assume a dense order; here the masses of the intervals are those of
`BoundedVariationOn.vectorMeasureIcc`, which does not need density.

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

/-- Integration by parts for BV paths on a finite horizon, over any subinterval `(c, d]`: the path
`g` is right-continuous at the points of `[c, d]`, and `f` is right-continuous at `c` and `d`, both
within the horizon `[a, b]`, and `f` does not jump from the left on `(c, d]`, that is, `f` is
continuous from the left at the points of `(c, d]` and `f x = f y` whenever `x ⋖ y` with
`y ∈ (c, d]`. In particular the formula holds for right-continuous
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
  refine VectorMeasure.setIntegral_Ioc_eq_sub_of_apply _ _ B (measure_ne_top _ _)
    (measure_ne_top _ _) hcd
    (fun y hy ↦ hf.vectorMeasureIcc_Icc hab hfd (hfl y hy) (fun x hx ↦ hfcov x y hx hy)
      (hc.1.trans_lt hy.1) hy.2 hd.2)
    (fun x hx ↦ ?_) (hf.vectorMeasureIcc_Ioc hab hfc hfd hc hd hcd)
  exact hg.vectorMeasureIcc_Ioc hab hgc (hgr x (Ioc_subset_Icc_self hx)) hc
    ⟨hc.1.trans hx.1.le, hx.2.trans hd.2⟩ hx.1.le

end BoundedVariationOn
