/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.MonotoneTwist
public import TauCeti.Dynamics.TwistMap.OpenStrip.InvariantGraph

/-!
# The Lipschitz bound for invariant graphs: checks on the circle

Checks for `TauCeti.IsOpenStripInvariantGraph.lipschitzWith_of_abs_le` on the billiard lift
`(s, δ) ↦ (s + 2Rδ, δ)` of the circle of radius `R`:

* the constant functions with values in `(0, π)` are invariant graphs;
* the slopes `∂_δF₂ / ∂_δF₁` and `∂_δ(F⁻¹)₂ / ∂_δ(F⁻¹)₁` of the images of the verticals are
  `1/(2R)` and `-1/(2R)` everywhere, so that the theorem gives the Lipschitz constant `1/(2R)`,
  which is not sharp for the constant graphs.
-/

public section

noncomputable section

open Set TauCeti ConvexTable Filter Topology
open scoped ContDiff NNReal

namespace TauCeti.Examples.ConvexTableInvariantGraph

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- The billiard lift of the circle, as a homeomorphism of the open strip `ℝ × (0, π)`. -/
def circleLift : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  ((circle R).billiardLiftPartialDiffeomorph (n := ∞) (by simp)).toOpenPartialHomeomorph

theorem isMonotoneTwistMap_circleLift :
    IsMonotoneTwistMap (2 * Real.pi * R) (Ioo 0 Real.pi) (circleLift R) :=
  (circle R).isMonotoneTwistMap_billiardLiftPartialDiffeomorph le_top _

theorem circleLift_apply (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    circleLift R (s, δ) = (s + 2 * R * δ, δ) := by
  rw [circleLift, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  exact (congrFun ((circle R).coe_billiardLiftPartialDiffeomorph _) _).trans
    (billiardLift_circle R s hδ)

theorem circleLift_symm_apply (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (circleLift R).symm (s, δ) = (s - 2 * R * δ, δ) := by
  have hF := isMonotoneTwistMap_circleLift R
  have h : (s - 2 * R * δ, δ) ∈ (circleLift R).source := hF.source_eq ▸ ⟨mem_univ _, hδ⟩
  rw [← (circleLift R).left_inv h, circleLift_apply R _ hδ, sub_add_cancel]

/-- The circles `δ = c` are invariant graphs. -/
theorem isOpenStripInvariantGraph_const {c : ℝ} (hc : c ∈ Ioo 0 Real.pi) :
    IsOpenStripInvariantGraph (2 * Real.pi * R) (Ioo 0 Real.pi) (circleLift R) fun _ ↦ c where
  continuous := continuous_const
  periodic _ := rfl
  mem _ := hc
  snd_apply s := by rw [circleLift_apply R s hc]

/-- The slope of the images of the verticals under a shear `(s, δ) ↦ (s + aδ, δ)`. -/
private theorem verticalImageSlope_of_shear {G : ℝ × ℝ → ℝ × ℝ} {a : ℝ}
    (hG : ∀ s, ∀ δ ∈ Ioo 0 Real.pi, G (s, δ) = (s + a * δ, δ)) (s : ℝ) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) : verticalImageSlope G (s, δ) = 1 / a := by
  have he : G =ᶠ[𝓝 (s, δ)] fun p ↦ (p.1 + a * p.2, p.2) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds (mk_mem_prod (mem_univ s) hδ)] with p hp
    exact hG p.1 p.2 hp.2
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 + a * p.2, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, δ) :=
    (hasFDerivAt_fst.add (hasFDerivAt_snd.const_mul a)).prodMk hasFDerivAt_snd
  rw [verticalImageSlope_def, he.fderiv_eq, hd.fderiv]
  simp

/-- The images of the verticals under the billiard lift of the circle have slope `1/(2R)`. -/
theorem verticalImageSlope_circleLift (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    verticalImageSlope (circleLift R) (s, δ) = 1 / (2 * R) :=
  verticalImageSlope_of_shear (fun s _ hδ ↦ circleLift_apply R s hδ) s hδ

/-- The images of the verticals under the inverse of the billiard lift of the circle have slope
`-1/(2R)`. -/
theorem verticalImageSlope_circleLift_symm (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    verticalImageSlope (circleLift R).symm (s, δ) = -(1 / (2 * R)) := by
  rw [verticalImageSlope_of_shear (a := -(2 * R)) (fun s δ hδ ↦ ?_) s hδ,
    one_div_neg_eq_neg_one_div]
  rw [circleLift_symm_apply R s hδ, neg_mul, sub_eq_add_neg]

/-- Every invariant graph of the billiard lift of the circle is `1/(2R)`-Lipschitz. -/
example {ψ : ℝ → ℝ}
    (h : IsOpenStripInvariantGraph (2 * Real.pi * R) (Ioo 0 Real.pi) (circleLift R) ψ) :
    LipschitzWith (1 / (2 * R)).toNNReal ψ := by
  have hR : 0 < R := pos_of_mul_pos_right (Fact.out : 0 < 2 * Real.pi * R) (by positivity)
  have habs : |1 / (2 * R)| = (1 / (2 * R)).toNNReal := by
    rw [abs_of_nonneg (by positivity), Real.coe_toNNReal _ (by positivity)]
  refine h.lipschitzWith_of_abs_le (isMonotoneTwistMap_circleLift R) (fun x ↦ ?_) fun x ↦ ?_
  · rw [verticalImageSlope_circleLift R x (h.mem x), habs]
  · rw [verticalImageSlope_circleLift_symm R x (h.mem x), abs_neg, habs]

end TauCeti.Examples.ConvexTableInvariantGraph
