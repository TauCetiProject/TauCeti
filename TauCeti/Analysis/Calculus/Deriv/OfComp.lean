/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovering a derivative through an injective linear map

A curve in a Banach space may be known to be differentiable only in a weaker norm.
If the derivative is represented by a curve continuous in the original norm, integrating
that curve recovers differentiability in the original norm, including at the endpoints.
-/

public section

open Set

/-- Suppose the image of a curve under a continuous linear injection has derivative
`L (g t)` throughout a closed interval. If `g` is continuous there, it is the derivative
of the original curve. The inverse on the range of `L` need not be continuous. -/
theorem ContinuousLinearMap.hasDerivWithinAt_of_comp_of_injective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (hL : Function.Injective L)
    {f g : ℝ → X} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ L (f r)) (L (g t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt f (g t) (Icc a b) t := by
  let F := fun r ↦ (∫ x in t..r, g x) + f t
  have hF (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt F (g r) (Icc a b) r :=
    (TauCeti.intervalIntegral.hasDerivWithinAt_integral hg ht hr).add_const _
  have hsub (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun x ↦ L (f x) - L (F x)) 0 (Icc a b) r := by
    simpa only [Function.comp_def, sub_self] using
      (hd r hr).fun_sub (L.hasFDerivAt.comp_hasDerivWithinAt r (hF r hr))
  refine (hF t ht).congr_of_mem (fun r hr ↦ hL ?_) ht
  have h := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hsub hr ht
  simpa [F, sub_eq_zero] using h
