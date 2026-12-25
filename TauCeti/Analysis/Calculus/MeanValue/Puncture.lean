/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Mean value inequalities and derivative recovery across a puncture

Let `s` be a convex open subset of a real normed space `E` of dimension greater than one, and let
`p` be a point. If `f` is differentiable on `s ∖ {p}` with `‖Df‖ ≤ C` there, then
`‖f y - f x‖ ≤ C ‖y - x‖` for all `x, y ∈ s ∖ {p}`, with the same constant as on a convex set,
although `s ∖ {p}` is not convex.

When the segment `[x, y]` avoids `p`, this is the mean value inequality. Otherwise `y - x` is
parallel to `p - x`; moving `y` to `y + t v`, with `v` not parallel to `p - x`, gives segments
`[x, y + t v]` that avoid `p` for `t ≠ 0`, and the inequality for `y` follows by letting `t → 0`.

In dimension one this mean value inequality fails: the sign function on `ℝ ∖ {0}` has
zero derivative but is not continuous across `0`.

In any dimension, a map continuous at `p`, differentiable on a punctured neighbourhood of `p`,
and whose derivatives tend to `L` there has derivative `L` at `p`. This recovers differentiability
at the puncture from continuity and convergence of the nearby derivatives.

## Main results

* `Convex.norm_image_sub_le_of_norm_fderiv_le_sdiff_singleton`: the mean value inequality on
  `s ∖ {p}`.
* `Convex.lipschitzOnWith_sdiff_singleton_of_nnNorm_fderiv_le`: the Lipschitz form.
* `TauCeti.hasFDerivAt_of_tendsto_fderiv_nhdsNE`: a continuous filling has the limiting
  derivative at the puncture.
* `Filter.Eventually.hasDerivAt_of_nhdsNE`: the corresponding derivative rule
  for a real curve with a continuous proposed derivative.

## References

* O. Chodosh, *Introduction to minimal surfaces*, proof of Theorem 32.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Set
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {s : Set E} {p x y : E} {f : E → F} {C : ℝ}

/-- **The mean value inequality across a puncture.** In a real normed space of dimension greater
than one, if `f` is differentiable on `s ∖ {p}`, with `s` convex and open, and `‖Df‖ ≤ C` there,
then `‖f y - f x‖ ≤ C ‖y - x‖` for all `x, y ∈ s ∖ {p}`. -/
theorem Convex.norm_image_sub_le_of_norm_fderiv_le_sdiff_singleton (hs : Convex ℝ s)
    (hso : IsOpen s) (hE : 1 < Module.rank ℝ E) (hf : ∀ z ∈ s \ {p}, DifferentiableAt ℝ f z)
    (bound : ∀ z ∈ s \ {p}, ‖fderiv ℝ f z‖ ≤ C) (hx : x ∈ s \ {p}) (hy : y ∈ s \ {p}) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  have key : ∀ y' ∈ s, p ∉ segment ℝ x y' → ‖f y' - f x‖ ≤ C * ‖y' - x‖ := by
    intro y' hy' hp
    have hsub : segment ℝ x y' ⊆ s \ {p} :=
      fun z hz ↦ ⟨hs.segment_subset hx.1 hy' hz, fun h ↦ hp (h ▸ hz)⟩
    exact (convex_segment x y').norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ hf z (hsub hz))
      (fun z hz ↦ bound z (hsub hz)) (left_mem_segment ℝ x y') (right_mem_segment ℝ x y')
  have hspan : ∀ y' : E, p ∈ segment ℝ x y' → y' - x ∈ Submodule.span ℝ {p - x} := by
    intro y' hp
    rw [segment_eq_image'] at hp
    obtain ⟨θ, -, hθ⟩ := hp
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      exact hx.2 (by simpa using hθ)
    refine Submodule.mem_span_singleton.2 ⟨θ⁻¹, ?_⟩
    simp [← hθ, hθ0]
  by_cases hseg : p ∈ segment ℝ x y
  · obtain ⟨v, hv⟩ := Submodule.exists_smul_notMem_of_rank_lt
      (N := Submodule.span ℝ {p - x}) ((rank_span_le _).trans_lt (by simpa using hE))
    have hyx := hspan y hseg
    have hc : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝[≠] 0) (𝓝 y) := by
      have h : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝 0) (𝓝 (y + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const v)
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖f (y + t • v) - f x‖ ≤ C * ‖y + t • v - x‖ := by
      filter_upwards [hc.eventually (hso.mem_nhds hy.1), self_mem_nhdsWithin] with t hts ht0
      refine key _ hts fun hp ↦ hv t ht0 ?_
      have h := sub_mem (hspan _ hp) hyx
      convert h using 1; abel
    exact le_of_tendsto_of_tendsto
      (((hf y hy).continuousAt.tendsto.comp hc).sub_const (f x)).norm
      ((hc.sub_const x).norm.const_mul C) hev
  · exact key y hy.1 hseg

/-- **Lipschitz bound across a puncture.** In a real normed space of dimension greater than one,
a function differentiable on `s ∖ {p}`, with `s` convex and open, and with `‖Df‖₊ ≤ C` there, is
`C`-Lipschitz on `s ∖ {p}`. -/
theorem Convex.lipschitzOnWith_sdiff_singleton_of_nnNorm_fderiv_le (hs : Convex ℝ s)
    (hso : IsOpen s) (hE : 1 < Module.rank ℝ E) {C : ℝ≥0}
    (hf : ∀ z ∈ s \ {p}, DifferentiableAt ℝ f z) (bound : ∀ z ∈ s \ {p}, ‖fderiv ℝ f z‖₊ ≤ C) :
    LipschitzOnWith C f (s \ {p}) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  exact hs.norm_image_sub_le_of_norm_fderiv_le_sdiff_singleton hso hE hf
    (fun z hz ↦ NNReal.coe_le_coe.2 (bound z hz)) hy hx

namespace TauCeti

open Metric

/-- If a map is continuous at a point, differentiable on the punctured neighborhood, and its
derivatives converge there, its derivative at the point is the same limit. -/
theorem hasFDerivAt_of_tendsto_fderiv_nhdsNE {L : E →L[ℝ] F} (hc : ContinuousAt f p)
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℝ f z)
    (hlim : Tendsto (fderiv ℝ f) (𝓝[≠] p) (𝓝 L)) : HasFDerivAt f L p := by
  let g := fun z ↦ f z - L z
  have hgc : ContinuousAt g p := hc.sub L.continuous.continuousAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsmall := hd.and (hlim.eventually (ball_mem_nhds L hε))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hsmall)
  have hg (z : E) (hz : z ∈ ball p r) (hzp : z ≠ p) :
      HasFDerivAt g (fderiv ℝ f z - L) z ∧ ‖fderiv ℝ f z - L‖ ≤ ε := by
    obtain ⟨hf, hh⟩ := hball z hz hzp
    exact ⟨hf.hasFDerivAt.sub L.hasFDerivAt, (dist_eq_norm _ _).symm.trans_le (mem_ball.1 hh).le⟩
  have hcont : ContinuousOn g (ball p r) := by
    intro z hz
    rcases eq_or_ne z p with rfl | hzp
    · exact hgc.continuousWithinAt
    · exact (hg z hz hzp).1.continuousAt.continuousWithinAt
  filter_upwards [ball_mem_nhds p hr] with y hy
  by_cases hyp : y = p
  · simp [hyp]
  let γ := AffineMap.lineMap (k := ℝ) y p
  have hγ : MapsTo γ (Icc 0 1) (ball p r) := fun _ ht ↦
    (convex_ball p r).lineMap_mem hy (mem_ball_self hr) ht
  have hγp (t : ℝ) (ht : t ∈ Ico 0 1) : γ t ≠ p :=
    fun h ↦ (AffineMap.lineMap_eq_right_iff.1 h).elim hyp ht.2.ne
  have hγd (t : ℝ) (ht : t ∈ Ico 0 1) := hg (γ t) (hγ ⟨ht.1, ht.2.le⟩) (hγp t ht)
  have hLip := norm_image_sub_le_of_norm_deriv_right_le_segment
    (hcont.comp AffineMap.lineMap_continuous.continuousOn hγ)
    (fun t ht ↦ ((hγd t ht).1.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap).hasDerivWithinAt)
    (fun t ht ↦ ((fderiv ℝ f (γ t) - L).le_opNorm (p - y)).trans
      (mul_le_mul_of_nonneg_right (hγd t ht).2 (norm_nonneg _)))
    1 (right_mem_Icc.2 zero_le_one)
  have h : ‖g p - g y‖ ≤ ε * ‖p - y‖ := by simpa [γ] using hLip
  rw [norm_sub_rev (g p), norm_sub_rev p] at h
  simpa [g, map_sub, sub_sub_sub_comm] using h

/-- A derivative given on a punctured neighbourhood of a real point extends across that point
when the curve and the proposed derivative are continuous there. -/
theorem _root_.Filter.Eventually.hasDerivAt_of_nhdsNE {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f g : ℝ → Y} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ Y
  have hlim : Tendsto (fun y ↦ L (g y)) (𝓝[≠] x) (𝓝 (L (g x))) :=
    ((L.continuous.tendsto (g x)).comp hg.tendsto).mono_left nhdsWithin_le_nhds
  have hdL : ∀ᶠ y in 𝓝[≠] x, L (g y) = fderiv ℝ f y :=
    hd.mono fun _ hy ↦ hy.hasFDerivAt.fderiv.symm
  exact hasDerivAt_iff_hasFDerivAt.mpr <| by
    simpa only [L, ContinuousLinearMap.toSpanSingletonLIE_apply] using
      hasFDerivAt_of_tendsto_fderiv_nhdsNE hf
        (hd.mono fun _ hy ↦ hy.differentiableAt) (hlim.congr' hdL)

end TauCeti
