/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.RotationNumber
public import TauCeti.Dynamics.TwistMap.OpenStrip.InvariantGraph
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Dynamics.Billiard.TwistLift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Invariant graphs of the billiard map are Lipschitz

Let `χ` be a `C²` strictly convex billiard table with period `L` and next-collision map
`B(s, v) = (t(s, v), w(s, v))` on the strip `ℝ × (-1, 1)`, and let `ψ` be an invariant graph
(`TauCeti.StrictConvexBilliardTable.IsInvariantGraph`). This file proves that `ψ` is Lipschitz,
with Lipschitz constant at most the largest of the ratios `|∂_v w / ∂_v t|` of `B` at the points
`(s, ψ(s))` of the graph and the same ratios at the points `(s, -ψ(s))` of the reversed graph; the
latter are, up to sign, the ratios `∂_w v / ∂_w s` of `B⁻¹` at the points of the graph, since
`B⁻¹ = ι ∘ B ∘ ι` up to a period for the time reversal `ι(s, v) = (s, -v)`
(`TauCeti.StrictConvexBilliardTable.verticalImageSlope_nextCollisionPartialDiffeomorph_symm`). More
precisely, `ψ` is `K`-Lipschitz as soon as all these ratios `∂_v w / ∂_v t`, without absolute
values, are at least `-K`
(`TauCeti.StrictConvexBilliardTable.IsInvariantGraph.lipschitzWith_of_forall_le`). Such a bound
always exists (`TauCeti.StrictConvexBilliardTable.IsInvariantGraph.exists_lipschitzWith`).

The ratio `∂_v w / ∂_v t` at `(s, v)` is the slope `TauCeti.verticalImageSlope` of the image under
`B` of the vertical through `(s, v)`. The inverse `B⁻¹` is a monotone twist map
(`TauCeti.StrictConvexBilliardTable.isMonotoneTwistMap_nextCollisionPartialDiffeomorph_symm`), and
an invariant graph of the billiard map is an invariant graph of `B⁻¹`
(`TauCeti.StrictConvexBilliardTable.IsInvariantGraph.isOpenStripInvariantGraph_symm`). So the
theorems are the case of `B⁻¹` in the Lipschitz theorems for monotone twist maps
(`TauCeti.IsOpenStripInvariantGraph.lipschitzWith_of_forall_le`).

## References

* Michael-R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103–104, 1983, Chapitre I, 2.2 and 5.2.
-/

public section

open Function Set
open scoped ContDiff NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

namespace StrictConvexBilliardTable

variable {o : Orientation ℝ E (Fin 2)} {χ : StrictConvexBilliardTable o} {n : ℕ∞ω}

/-- If `χ` is `C²` at `s` and at the next collision parameter `t(s, v)`, the slope at `B(s, v)` of
the image under the next-collision map `B` of the vertical through `(s, v)` is the ratio
`∂_v w / ∂_v t` of the partial derivatives of the next tangential component `w(s, v)` and the next
collision parameter `t(s, v)`. -/
theorem verticalImageSlope_nextCollision {s v : ℝ} (hs : ContDiffAt ℝ 2 χ s)
    (ht : ContDiffAt ℝ 2 χ (χ.nextParam s v)) (hv : v ∈ Ioo (-1) 1) :
    verticalImageSlope χ.nextCollision (s, v) =
      deriv (χ.nextTangential s) v / deriv (χ.nextParam s) v := by
  have hd := χ.differentiableAt_nextCollision (x := (s, v)) hs ht hv
  rw [verticalImageSlope_eq_deriv_div_deriv hd]
  simp only [nextCollision_apply]

/-- **Time reversal of the slopes.** For a `C²` table, the slope of the image under `B⁻¹` of the
vertical through `(s, v)` is the opposite of the slope of the image under `B` of the vertical
through the reversed state `(s, -v)`. -/
theorem verticalImageSlope_nextCollisionPartialDiffeomorph_symm (hn : 1 ≤ n)
    (hχ : ContDiff ℝ (n + 1) χ) (s : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    verticalImageSlope (χ.nextCollisionPartialDiffeomorph hχ).toOpenPartialHomeomorph.symm (s, v) =
      -verticalImageSlope χ.nextCollision (s, -v) := by
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by simpa [one_add_one_eq_two] using add_le_add_left hn 1)
  have hv' : -v ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hv.2, neg_lt.1 hv.1⟩
  have hd := (χ.isMonotoneTwistMap_nextCollisionPartialDiffeomorph_symm hn hχ).differentiableAt
    (p := (s, v)) ⟨mem_univ s, hv⟩
  rw [verticalImageSlope_nextCollision hχ₂.contDiffAt hχ₂.contDiffAt hv',
    verticalImageSlope_eq_deriv_div_deriv hd]
  simp only [PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
    PartialDiffeomorph.symm_toPartialEquiv, nextCollisionPartialDiffeomorph_symm_apply,
    deriv_sub_const_fun, deriv.fun_neg, deriv_comp_neg, neg_neg, div_neg]

namespace IsInvariantGraph

variable {ψ : ℝ → ℝ} (h : χ.IsInvariantGraph ψ)
include h

/-- An invariant graph of the billiard map of a `C²` table is an invariant graph of the monotone
twist map `B⁻¹` of the open strip. -/
theorem isOpenStripInvariantGraph_symm (hn : 1 ≤ n) (hχ : ContDiff ℝ (n + 1) χ) :
    IsOpenStripInvariantGraph χ.period (Ioo (-1) 1)
      (χ.nextCollisionPartialDiffeomorph hχ).toOpenPartialHomeomorph.symm ψ where
  continuous := h.continuous
  periodic := h.periodic
  mem := h.mem_Ioo
  snd_apply x := by
    have hχ₂ : ContDiff ℝ 2 χ :=
      hχ.of_le (by simpa [one_add_one_eq_two] using add_le_add_left hn 1)
    have h' := (h.neg hχ₂).nextTangential_eq x
    simp only [Pi.neg_apply] at h'
    simp only [PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
      PartialDiffeomorph.symm_toPartialEquiv, nextCollisionPartialDiffeomorph_symm_apply, h',
      neg_neg, h.periodic.sub_eq]

/-- **Invariant graphs are Lipschitz, with explicit constant.** An invariant graph `ψ` of a `C²`
table is `K`-Lipschitz as soon as the slopes `∂_v w / ∂_v t` of the images of the verticals are at
least `-K` at the points `(s, ψ(s))` of the graph and at the points `(s, -ψ(s))` of the reversed
graph. This holds when `K` bounds the absolute values of these slopes, which at the points of the
reversed graph are the corresponding slopes for the inverse map at the points of the graph, up to
sign. -/
theorem lipschitzWith_of_forall_le (hχ : ContDiff ℝ 2 χ) {K : ℝ≥0}
    (hK : ∀ s, -(K : ℝ) ≤ verticalImageSlope χ.nextCollision (s, ψ s))
    (hK' : ∀ s, -(K : ℝ) ≤ verticalImageSlope χ.nextCollision (s, -ψ s)) : LipschitzWith K ψ := by
  have hχ₁ : ContDiff ℝ (1 + 1) χ := by simpa [one_add_one_eq_two] using hχ
  refine (h.isOpenStripInvariantGraph_symm le_rfl hχ₁).lipschitzWith_of_forall_le
    (χ.isMonotoneTwistMap_nextCollisionPartialDiffeomorph_symm le_rfl hχ₁) (fun s ↦ ?_) fun s ↦ ?_
  · rw [verticalImageSlope_nextCollisionPartialDiffeomorph_symm le_rfl hχ₁ s (h.mem_Ioo s)]
    exact neg_le.1 (hK' s)
  · simpa using hK s

/-- **Invariant graphs are Lipschitz.** Every invariant graph of a `C²` table is Lipschitz. -/
theorem exists_lipschitzWith (hχ : ContDiff ℝ 2 χ) : ∃ K, LipschitzWith K ψ := by
  have hχ₁ : ContDiff ℝ (1 + 1) χ := by simpa [one_add_one_eq_two] using hχ
  exact (h.isOpenStripInvariantGraph_symm le_rfl hχ₁).exists_lipschitzWith
    (χ.isMonotoneTwistMap_nextCollisionPartialDiffeomorph_symm le_rfl hχ₁)

end IsInvariantGraph

end StrictConvexBilliardTable

end TauCeti
