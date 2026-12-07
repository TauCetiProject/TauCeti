/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The vertical derivative of a map stationary along a segment

Let `f : E × ℝ → F` be a `C²` map on `s ×ˢ [0, 1]`, for a convex set `s`, which is constant in the
vertical direction over a point `x₀ ∈ s`: `f (x₀, t) = f (x₀, 0)` for `t ∈ [0, 1]`. Its derivative
within `s ×ˢ [0, 1]` then kills the vertical direction `(0, 1)` along `{x₀} × [0, 1]`
(`TauCeti.fderivWithin_comp_inr_eq_zero_of_forall_eq`), and near `x₀` its vertical derivative is
`O(‖y - x₀‖)`, uniformly in `t ∈ [0, 1]`
(`TauCeti.exists_norm_fderivWithin_comp_inr_le_of_forall_eq`). The derivative and its own
derivative are bounded near the compact segment `{x₀} × [0, 1]`, so the derivative is Lipschitz in
`y` there, by the mean value inequality on the convex set `s`.

This is the estimate behind the first jet of the cylinder homotopy operator along a map stationary
in time (`TauCeti.hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq`).
-/

public section

open Set Metric

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The vertical derivative of a map stationary along a segment is `O(‖y - x₀‖)`.** Let
`f : E × ℝ → F` be `C²` on `s ×ˢ [0, 1]`, for a convex set `s` with `s ×ˢ [0, 1]` of unique
derivatives, and constant along `{x₀} × [0, 1]` for some `x₀ ∈ s`. Then near `x₀` the derivative of
`f` within `s ×ˢ [0, 1]` is bounded by some `C`, and its restriction to the vertical factor by
`C ‖y - x₀‖`, uniformly in `t ∈ [0, 1]`. -/
theorem exists_norm_fderivWithin_comp_inr_le_of_forall_eq {f : E × ℝ → F} {s : Set E} {x₀ : E}
    (hf : ContDiffOn ℝ 2 f (s ×ˢ Icc 0 1)) (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ (s ×ˢ Icc (0 : ℝ) 1)) (hx₀ : x₀ ∈ s)
    (hconst : ∀ t ∈ Icc (0 : ℝ) 1, f (x₀, t) = f (x₀, 0)) :
    ∃ C r, 0 ≤ C ∧ 0 < r ∧ ∀ y ∈ s ∩ ball x₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ f (s ×ˢ Icc 0 1) (y, t)‖ ≤ C ∧
        ‖(fderivWithin ℝ f (s ×ˢ Icc 0 1) (y, t)).comp (.inr ℝ E ℝ)‖ ≤ C * ‖y - x₀‖ := by
  set K := s ×ˢ Icc (0 : ℝ) 1
  set D := fderivWithin ℝ f K
  have hD1 : ContDiffOn ℝ 1 D K := hf.fderivWithin hsu (by norm_num)
  -- `D` and its derivative are bounded on a neighbourhood of the compact segment `{x₀} × [0, 1]`.
  obtain ⟨u, hku, hu, hb⟩ := exists_isOpen_isBounded_image_inter_of_isCompact_of_continuousOn
    (isCompact_singleton.prod isCompact_Icc) (prod_mono (singleton_subset_iff.2 hx₀) subset_rfl)
    (hD1.continuousOn.prodMk (hD1.continuousOn_fderivWithin hsu le_rfl))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1
    (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun y t ↦ (y, t) ∈ u)
      fun t ht ↦ hu.mem_nhds (hku ⟨rfl, ht⟩))
  have hbd {y : E} (hy : y ∈ s ∩ ball x₀ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖D (y, t)‖ ≤ C ∧ ‖fderivWithin ℝ D K (y, t)‖ ≤ C := by
    have h := hC _ ⟨(y, t), ⟨hball y hy.2 t ht, hy.1, ht⟩, rfl⟩
    exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩
  have hx₀r : x₀ ∈ s ∩ ball x₀ r := ⟨hx₀, mem_ball_self hr⟩
  refine ⟨C, r, (norm_nonneg _).trans (hbd hx₀r ⟨le_rfl, zero_le_one⟩).1, hr,
    fun y hy t ht ↦ ⟨(hbd hy ht).1, ?_⟩⟩
  -- The vertical derivative vanishes at `x₀`, and `y ↦ D (y, t)` is `C`-Lipschitz on
  -- `s ∩ ball x₀ r`.
  have hD₀ : (D (x₀, t)).comp (.inr ℝ E ℝ) = 0 :=
    fderivWithin_comp_inr_eq_zero_of_forall_eq (uniqueDiffOn_Icc zero_lt_one t ht)
      (fun v hv ↦ ⟨hx₀, hv⟩)
      fun v hv ↦ (hconst v hv).trans (hconst t ht).symm
  have hlip : ‖D (y, t) - D (x₀, t)‖ ≤ C * ‖y - x₀‖ :=
    (hs.inter (convex_ball x₀ r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y ↦ D (y, t)) (f' := fun y ↦ (fderivWithin ℝ D K (y, t)).comp (.inl ℝ E ℝ))
      (fun z (hz : z ∈ s ∩ ball x₀ r) ↦
        ((hD1.differentiableOn one_ne_zero _ ⟨hz.1, ht⟩).hasFDerivWithinAt).comp z
          (hasFDerivAt_prodMk_left z t).hasFDerivWithinAt fun z' hz' ↦ ⟨hz'.1, ht⟩)
      (fun z (hz : z ∈ s ∩ ball x₀ r) ↦ ((fderivWithin ℝ D K (z, t)).opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
          |>.trans (hbd hz ht).2))
      hx₀r hy
  calc ‖(D (y, t)).comp (.inr ℝ E ℝ)‖ = ‖(D (y, t) - D (x₀, t)).comp (.inr ℝ E ℝ)‖ := by
        rw [ContinuousLinearMap.sub_comp, hD₀, sub_zero]
    _ ≤ ‖D (y, t) - D (x₀, t)‖ := ((D (y, t) - D (x₀, t)).opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E ℝ))
    _ ≤ C * ‖y - x₀‖ := hlip

end TauCeti
