/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
import TauCeti.Analysis.BoxIntegral.Descriptive.LusinN
import TauCeti.Analysis.Real.DiniDeriv.DenjoyYoungSaks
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

It is enough to treat a set `P` on which the restricted variation of `F` is finite. Let `W y` be the
supremum of the restricted variations of `F` on `P ∩ (-∞, u]` over `u ∈ P`, `u ≤ y`, a monotone
function of `y ∈ ℝ`. If `x ∈ P` and `y < x` is not to the left of all of `P`, then
`|F y - F x| ≤ W x - W y`. So where `W` is differentiable, the two left Dini derivatives of `F` are
finite, and by the Denjoy–Young–Saks theorem (`TauCeti.Real.ae_differentiableAt_of_dini`) `F` is
differentiable at almost every such point.

## References

* B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  Theorem (44.1), p. 103.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace TauCeti

variable {F : ℝ → ℝ} {E P : Set ℝ}

/-- If `F` has finite restricted variation on `P`, there is a monotone function `w` on the line
such that `|F y - F x| ≤ w x - w y` for `x ∈ P` and `y ≤ x`, unless `y` lies to the left of all
of `P`. -/
private theorem exists_monotone_abs_sub_le (h : eVariationStarOn F P ≠ ∞) :
    ∃ w : ℝ → ℝ, Monotone w ∧
      ∀ u ∈ P, ∀ x ∈ P, ∀ y ∈ Icc u x, |F y - F x| ≤ w x - w y := by
  let W (y : ℝ) : ℝ≥0∞ := ⨆ u ∈ P ∩ Iic y, eVariationStarOn F (P ∩ Iic u)
  have hfin (y : ℝ) : W y ≠ ∞ :=
    ne_top_of_le_ne_top h (iSup₂_le fun _ _ ↦ eVariationStarOn_mono inter_subset_left)
  have hmono : Monotone W := fun y z hyz ↦ biSup_mono fun _ hu ↦ ⟨hu.1, hu.2.trans hyz⟩
  refine ⟨fun y ↦ (W y).toReal, fun y z hyz ↦ ENNReal.toReal_mono (hfin z) (hmono hyz),
    fun u₀ hu₀ x hx y hy ↦ ?_⟩
  have hW : W y + edist (F y) (F x) ≤ W x := by
    rw [ENNReal.biSup_add (show (P ∩ Iic y).Nonempty from ⟨u₀, hu₀, hy.1⟩)]
    refine iSup₂_le fun u hu ↦ ?_
    have hux : u ≤ x := hu.2.trans hy.2
    calc eVariationStarOn F (P ∩ Iic u) + edist (F y) (F x)
        ≤ eVariationStarOn F (P ∩ Iic u) + eVariationStarOn F {u, x} := by
          gcongr
          exact (edist_le_ediam_of_mem (mem_image_of_mem F (mem_Icc.2 ⟨hu.2, hy.2⟩))
            (mem_image_of_mem F (right_mem_Icc.2 hux))).trans
              (ediam_image_Icc_le_eVariationStarOn (by simp) (by simp))
      _ ≤ eVariationStarOn F (P ∩ Iic u ∪ {u, x}) :=
          eVariationStarOn_add_le_union <| by
            rintro a ha b (rfl | rfl)
            exacts [ha.2, ha.2.trans hux]
      _ ≤ eVariationStarOn F (P ∩ Iic x) := eVariationStarOn_mono <| by
          rintro a (ha | rfl | rfl)
          exacts [⟨ha.1, ha.2.trans hux⟩, ⟨hu.1, hux⟩, ⟨hx, le_rfl⟩]
      _ ≤ W x := le_iSup₂_of_le x ⟨hx, le_rfl⟩ le_rfl
  have := ENNReal.toReal_mono (hfin x) hW
  rw [ENNReal.toReal_add (hfin y) (edist_ne_top _ _), ← dist_edist, Real.dist_eq] at this
  exact le_sub_iff_add_le'.2 this

/-- A function with finite restricted variation on `P` is differentiable at almost every point of
`P`. -/
private theorem ae_differentiableAt_of_eVariationStarOn_ne_top (h : eVariationStarOn F P ≠ ∞) :
    ∀ᵐ x, x ∈ P → DifferentiableAt ℝ F x := by
  obtain ⟨w, hw, hFw⟩ := exists_monotone_abs_sub_le h
  have hleast : {x | IsLeast P x}.Subsingleton := fun _ hx _ hy ↦ hx.unique hy
  filter_upwards [hw.ae_differentiableAt, Real.ae_differentiableAt_of_dini F,
    measure_eq_zero_iff_ae_notMem.1 (hleast.measure_zero volume)] with x hwx hdini hx hxP
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ P, u < x := by
    by_contra! hle
    exact hx ⟨hxP, hle⟩
  -- To the left of `x`, the increments of `F` are at most `(deriv w x + c) * (x - y)`.
  have hleft (c : ℝ) (hc : 0 < c) :
      ∀ᶠ y in 𝓝[<] x, |F y - F x| ≤ (deriv w x + c) * (x - y) := by
    filter_upwards [((hasDerivAt_iff_isLittleO.1 hwx.hasDerivAt).def hc).filter_mono
      nhdsWithin_le_nhds, Ioo_mem_nhdsLT hux] with y hy hyx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (sub_neg.2 hyx.2), smul_eq_mul] at hy
    linarith [hFw u hu x hxP y ⟨hyx.1.le, hyx.2.le⟩, (abs_le.1 hy).1]
  refine hdini (.inr (ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-deriv w x)) ?_))
    (.inl (ne_top_of_le_ne_top (EReal.coe_ne_top (deriv w x)) ?_))
  · exact Real.le_lowerLeftDini_of_eventually_sub_le fun c hc ↦ (hleft c hc).mono fun y hy ↦ by
      linarith [(abs_le.1 hy).2]
  · exact Real.upperLeftDini_le_of_eventually_le_sub fun c hc ↦ (hleft c hc).mono fun y hy ↦ by
      linarith [(abs_le.1 hy).1]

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
