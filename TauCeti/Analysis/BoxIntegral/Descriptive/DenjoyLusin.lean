/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
import TauCeti.Analysis.BoxIntegral.Descriptive.LusinN
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.MeasureTheory.Covering.OneDim
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound

/-!
# The Denjoy–Lusin theorem: VBG* functions are differentiable almost everywhere

A function `F : ℝ → ℝ` which is `VBG*` on an arbitrary set `E` is differentiable at almost every
point of `E`. The derivative is the ordinary one, not only the derivative within `E`: this is the
gain of the restricted variation, which sees `F` between the points of `E`, over the variation
on `E`.

An `ACG*` function `F` on an order-connected set `E` is `VBG*` and has Lusin's property (N).
It follows that if `deriv F x ≥ 0` for almost every `x ∈ E`, then `F` is monotone on `E`.

## Main results

* `TauCeti.IsVBGStarOn.ae_differentiableAt`: a function `VBG*` on `E` is differentiable at almost
  every point of `E`;
* `TauCeti.IsACGStarOn.monotoneOn_of_ae_deriv_nonneg`: a function `ACG*` on an order-connected set,
  with nonnegative derivative almost everywhere there, is monotone.

## Implementation notes

It is enough to treat a set `P` on which the restricted variation of `F` is finite. Let `V x` be the
restricted variation of `F` on `P ∩ (-∞, x]`, a monotone function. For `u < v` in `P` the
oscillation of `F` on `[u, v]` is at most `V v - V u`. Almost every `x ∈ P` is a point of
differentiability of `V` and of `F` restricted to `P`, and a density point of `P`. A point `y` near
such an `x` lies between points `u ≤ y ≤ v` of `P` at distance `o(y - x)` from each other, so that
`|F y - F v| ≤ V v - V u = o(y - x)`, and the derivative within `P` is the full derivative.

## References

* B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  Theorem (44.1), p. 103.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace TauCeti

variable {F : ℝ → ℝ} {E P : Set ℝ}

/-- A function with finite restricted variation on `P` is differentiable at almost every point of
`P`. -/
private theorem ae_differentiableAt_of_eVariationStarOn_ne_top (h : eVariationStarOn F P ≠ ∞) :
    ∀ᵐ x, x ∈ P → DifferentiableAt ℝ F x := by
  have hfin (x : ℝ) : eVariationStarOn F (P ∩ Iic x) ≠ ∞ :=
    ne_top_of_le_ne_top h (eVariationStarOn_mono inter_subset_left)
  let V (x : ℝ) : ℝ := (eVariationStarOn F (P ∩ Iic x)).toReal
  have hV : Monotone V := fun x y hxy ↦
    ENNReal.toReal_mono (hfin y) (eVariationStarOn_mono (by gcongr))
  have hFV : ∀ u ∈ P, ∀ v ∈ P, ∀ t ∈ Icc u v, |F t - F v| ≤ V v - V u := by
    intro u hu v hv t ht
    have huv := ht.1.trans ht.2
    have h₁ : eVariationStarOn F (P ∩ Iic u) + edist (F t) (F v) ≤
        eVariationStarOn F (P ∩ Iic v) := le_trans (by
      gcongr
      exact edist_le_ediam_of_mem (mem_image_of_mem F ht)
        (mem_image_of_mem F (right_mem_Icc.2 huv)))
      (eVariationStarOn_inter_Iic_add_ediam_le hu hv huv)
    have h₂ := ENNReal.toReal_mono (hfin v) h₁
    rw [ENNReal.toReal_add (hfin u) (edist_ne_top _ _), ← dist_edist, Real.dist_eq] at h₂
    exact le_sub_iff_add_le'.2 h₂
  have hBV : BoundedVariationOn F P := ne_top_of_le_ne_top h eVariationOn_le_eVariationStarOn
  filter_upwards [hBV.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem,
    hV.ae_differentiableAt, P.ae_eventually_nonempty_inter_Icc] with x hFx hVx hx hxP
  exact ((hFx hxP).hasDerivWithinAt.hasDerivAt_of_abs_sub_le
    hVx.hasDerivAt.hasDerivWithinAt hFV (hx hxP)).differentiableAt

/-- **The Denjoy–Lusin theorem.** A function which is `VBG*` on an arbitrary set `E` is
differentiable, as a function on the line, at almost every point of `E`. -/
theorem IsVBGStarOn.ae_differentiableAt (h : IsVBGStarOn F E) :
    ∀ᵐ x, x ∈ E → DifferentiableAt ℝ F x := by
  obtain ⟨S, rfl, hS⟩ := h
  filter_upwards [ae_all_iff.2 fun n ↦ ae_differentiableAt_of_eVariationStarOn_ne_top (hS n)]
    with x hx hxS
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxS
  exact hx n hn

/-- **Monotonicity of `ACG*` functions.** A function which is `ACG*` on an order-connected set `E`,
with `deriv F x ≥ 0` for almost every `x ∈ E`, is monotone on `E`. Differentiability is not
assumed: it holds almost everywhere by `TauCeti.IsVBGStarOn.ae_differentiableAt`. -/
theorem IsACGStarOn.monotoneOn_of_ae_deriv_nonneg [hE : E.OrdConnected] (h : IsACGStarOn F E)
    (h0 : ∀ᵐ x, x ∈ E → 0 ≤ deriv F x) : MonotoneOn F E :=
  h.hasLusinN.monotoneOn_of_ae_deriv_nonneg hE h.1
    (h.isVBGStarOn.ae_differentiableAt.mono fun _ hx hxE ↦ hx (interior_subset hxE))
    (h0.mono fun _ hx hxE ↦ hx (interior_subset hxE))

end TauCeti
