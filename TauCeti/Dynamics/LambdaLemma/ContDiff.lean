/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Dynamics.LambdaLemma.Nonlinear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The λ-lemma for `C¹` maps at a hyperbolic fixed point

Let `F` be a map of a product `Eₛ × Eᵤ` of real normed spaces, `C¹` near the origin, with `Eᵤ`
proper (finite-dimensional). Suppose that, near the origin, `F` preserves the stable axis `y = 0`
and the unstable axis `x = 0`, and that its derivative at the origin is the block-diagonal map
`S × T` with `‖S‖ < 1` and `‖T⁻¹‖⁻¹ > 1`, so that `S` contracts and `T` expands (the second
condition excludes `Eᵤ = 0`, where `‖T⁻¹‖ = 0`). These are coordinates in which the local stable
and unstable manifolds of a hyperbolic fixed point have been straightened onto the two axes, for a
norm in which the linear part contracts the first factor and expands the second.

The **λ-lemma** (inclination lemma) says that the forward images of a disc crossing the stable axis
accumulate on the unstable axis, as graphs converging in `C¹`. Given a slope bound `σ`, this file
proves it on every small enough box `‖x‖, ‖y‖ ≤ r`
(`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`): if `g₀` is a
`σ`-Lipschitz map on a ball of radius `ρ₀ ≤ r` of `Eᵤ` with values in the ball of radius `r` of
`Eₛ`, then for every large `n` the `n`-th image of its graph `{(g₀ y, y)}` contains the graph of a
map `gₙ` on the whole ball of radius `r`, the maps `gₙ` tend to zero uniformly, and their Lipschitz
constants tend to zero.

This is the λ-lemma for maps in Lipschitz form,
`TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, whose box hypotheses
a `C¹` map satisfies on a small box:

* Strict differentiability at the origin makes `F` approximate `S × T` with an arbitrarily small
  constant `ε` on a small box (`HasStrictFDerivAt.approximates_deriv_on_nhds`). So the stable
  component contracts with constant `‖S‖ + ε`, its dependence on `y` is `ε`-Lipschitz, and the
  unstable component is `T` up to an `ε`-Lipschitz error.
* Since `F` preserves the unstable axis, the derivative of `(F p).1` in `y` vanishes along it. The
  derivative of `F` is continuous near the origin and the segment `{0} × closedBall 0 r` of the
  axis is compact, so this partial derivative is less than `η` on a thin slab `‖x‖ ≤ δ` around the
  segment, for every `η > 0`. By the mean value inequality, the `y`-dependence of `(F p).1` is
  `η`-Lipschitz on that slab.

The slope bound `σ` constrains only the size of the box: the smaller `ε`, the steeper the discs the
graph transform accepts.

## Main results

* `ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`: **the λ-lemma**
  for a `C¹` map at a hyperbolic fixed point whose local stable and unstable manifolds are the
  coordinate axes.

## References

* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace ContDiffAt

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [ProperSpace Eᵤ]
  {F : Eₛ × Eᵤ → Eₛ × Eᵤ} {S : Eₛ →L[ℝ] Eₛ} {T : Eᵤ ≃L[ℝ] Eᵤ}

omit [ProperSpace Eᵤ] in
/-- If `F` approximates `S × T` with constant `ε` on `s`, then on `s` its stable component
contracts with constant `‖S‖ + ε` up to an `ε`-Lipschitz dependence on `y`, and its unstable
component is `T` up to an `ε`-Lipschitz error. -/
private theorem approximatesLinearOn_prodMap_estimates {s : Set (Eₛ × Eᵤ)} {ε : ℝ≥0}
    (h : ApproximatesLinearOn F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) s ε) :
    (∀ p ∈ s, ∀ q ∈ s,
      ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖) ∧
    (∀ p ∈ s, ∀ q ∈ s,
      ‖(F p).2 - (F q).2 - T (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)) := by
  -- The error `F p - F q - (S × T) (p - q)`, bounded through `‖z‖ = max ‖z.1‖ ‖z.2‖`.
  have happ (p : Eₛ × Eᵤ) (hp : p ∈ s) (q : Eₛ × Eᵤ) (hq : q ∈ s) :
      ‖F p - F q - S.prodMap (T : Eᵤ →L[ℝ] Eᵤ) (p - q)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) :=
    (h p hp q hq).trans (mul_le_mul_of_nonneg_left ((Prod.norm_def _).le.trans
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))) ε.coe_nonneg)
  refine ⟨fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have heq : (F p).1 - (F q).1 =
        (F p - F q - S.prodMap (T : Eᵤ →L[ℝ] Eᵤ) (p - q)).1 + S (p.1 - q.1) := by
      simp
    calc ‖(F p).1 - (F q).1‖
        ≤ ‖F p - F q - S.prodMap (T : Eᵤ →L[ℝ] Eᵤ) (p - q)‖ + ‖S‖ * ‖p.1 - q.1‖ := by
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add (norm_fst_le _) (S.le_opNorm _))
      _ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) + ‖S‖ * ‖p.1 - q.1‖ := by
          gcongr
          exact happ p hp q hq
      _ = (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖ := by
          push_cast
          ring
  · have heq : (F p).2 - (F q).2 - T (p.2 - q.2) =
        (F p - F q - S.prodMap (T : Eᵤ →L[ℝ] Eᵤ) (p - q)).2 := by
      simp
    rw [heq]
    exact (norm_snd_le _).trans (happ p hp q hq)

/-- Let `F` be `C¹` on the ball of radius `R` and let its stable component vanish on the unstable
axis there. Then the `y`-derivative of the stable component vanishes on the compact segment
`{0} × closedBall 0 r` of the axis, for `r < R`, so it is small on a thin slab around that segment:
for every `η > 0`, the stable component is `η`-Lipschitz in `y` on the slab `‖x‖ ≤ δ`,
`‖y‖ ≤ r`, for some `δ > 0`. -/
private theorem exists_slab {R r : ℝ} (hrR : r < R) (hcd : ContDiffOn ℝ 1 F (ball 0 R))
    (hFs : ∀ y : Eᵤ, ‖y‖ < R → (F (0, y)).1 = 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : Eₛ, ‖x‖ ≤ δ → ∀ y ∈ closedBall (0 : Eᵤ) r, ∀ y' ∈ closedBall (0 : Eᵤ) r,
      ‖(F (x, y)).1 - (F (x, y')).1‖ ≤ η * ‖y - y'‖ := by
  -- The `y`-derivative `φ` of the stable component, continuous on the ball.
  set φ : Eₛ × Eᵤ → Eᵤ →L[ℝ] Eₛ := fun p ↦
    (ContinuousLinearMap.fst ℝ Eₛ Eᵤ).comp ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Eₛ Eᵤ))
  have hφderiv (x : Eₛ) (y : Eᵤ) (hxy : (x, y) ∈ ball (0 : Eₛ × Eᵤ) R) :
      HasFDerivAt (fun y' ↦ (F (x, y')).1) (φ (x, y)) y :=
    (((hcd.differentiableOn one_ne_zero _ hxy).differentiableAt
      (isOpen_ball.mem_nhds hxy)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fst
  have hO : IsOpen (ball (0 : Eₛ × Eᵤ) R ∩ φ ⁻¹' ball 0 η) :=
    (continuousOn_const.clm_comp ((hcd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_comp
      continuousOn_const)).isOpen_inter_preimage isOpen_ball isOpen_ball
  -- `φ` vanishes on the segment `K`, so `K` lies in the open set where `‖φ‖ < η`.
  have hKO : ({0} : Set Eₛ) ×ˢ closedBall (0 : Eᵤ) r ⊆ ball (0 : Eₛ × Eᵤ) R ∩ φ ⁻¹' ball 0 η := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hx
    subst hx
    have hy' : ‖y‖ < R := (mem_closedBall_zero_iff.1 hy).trans_lt hrR
    have hmem : ((0 : Eₛ), y) ∈ ball (0 : Eₛ × Eᵤ) R := by simpa [mem_ball_zero_iff] using hy'
    have hzero : (fun y' ↦ (F (0, y')).1) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy')] with y' hy'
      exact hFs y' (mem_ball_zero_iff.1 hy')
    have h0 : φ (0, y) = 0 :=
      ((hφderiv 0 y hmem).congr_of_eventuallyEq hzero.symm).unique (hasFDerivAt_const 0 y)
    exact ⟨hmem, by simpa [h0] using hη⟩
  obtain ⟨δ, hδ, hδK⟩ :=
    (isCompact_singleton.prod (isCompact_closedBall _ _)).exists_thickening_subset_open hO hKO
  refine ⟨δ / 2, half_pos hδ, fun x hx y hy y' hy' ↦ ?_⟩
  -- On the slice through `x`, the `y`-derivative has norm less than `η`; apply the mean value
  -- inequality.
  have hslice (z : Eᵤ) (hz : z ∈ closedBall (0 : Eᵤ) r) :
      (x, z) ∈ ball (0 : Eₛ × Eᵤ) R ∩ φ ⁻¹' ball 0 η := by
    refine hδK (mem_thickening_iff.2 ⟨(0, z), ⟨mem_singleton _, hz⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg _)]
    exact hx.trans_lt (half_lt_self hδ)
  exact (convex_closedBall (0 : Eᵤ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ (F (x, z)).1) (f' := fun z ↦ φ (x, z)) (C := η)
    (fun z hz ↦ (hφderiv x z (hslice z hz).1).hasFDerivWithinAt)
    (fun z hz ↦ (mem_ball_zero_iff.1 (hslice z hz).2).le) hy' hy

/-- The box hypotheses of the λ-lemma in Lipschitz form hold on a small box for a `C¹` map
preserving the two axes, with derivative `S × T` at the origin, contraction constant `‖S‖ + ε`
and errors `ε`, for any `ε > 0`. -/
private theorem exists_box (hF : ContDiffAt ℝ 1 F 0)
    (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r₀ > 0, (∀ y ∈ closedBall (0 : Eᵤ) r₀, (F (0, y)).1 = 0) ∧
      (∀ x ∈ closedBall (0 : Eₛ) r₀, (F (x, 0)).2 = 0) ∧
      (∀ p ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
        ∀ q ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
          ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖) ∧
      (∀ η : ℝ≥0, 0 < η → ∃ δ > 0, ∀ p ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
        ∀ q ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
          ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖) ∧
      (∀ p ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
        ∀ q ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
          ‖(F p).2 - (F q).2 - T (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)) := by
  obtain ⟨s, hs, happrox⟩ := HasStrictFDerivAt.approximates_deriv_on_nhds
    (hF.hasStrictFDerivAt hF' one_ne_zero) (Or.inr hε)
  obtain ⟨u, hu, hFu'⟩ := hF.contDiffOn le_rfl (by simp)
  -- A radius `R` on whose ball `F` is `C¹`, approximates `S × T` and preserves the axes.
  obtain ⟨R₁, hR₁, hR₁su⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hu)
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.eventually_nhds_iff_ball.1 hFs
  obtain ⟨R₃, hR₃, hR₃u⟩ := Metric.eventually_nhds_iff_ball.1 hFu
  set R := min R₁ (min R₂ R₃)
  have hR₀ : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  have hball : ball (0 : Eₛ × Eᵤ) R ⊆ s ∩ u := (ball_subset_ball (min_le_left _ _)).trans hR₁su
  have hFs' (y : Eᵤ) (hy : ‖y‖ < R) : (F (0, y)).1 = 0 :=
    hR₂s y (mem_ball_zero_iff.2 (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hFu'' (x : Eₛ) (hx : ‖x‖ < R) : (F (x, 0)).2 = 0 :=
    hR₃u x (mem_ball_zero_iff.2 (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  -- The box of radius `R / 2` lies in the ball of radius `R`.
  have hR2 : R / 2 < R := half_lt_self hR₀
  have hbox : closedBall (0 : Eₛ) (R / 2) ×ˢ closedBall (0 : Eᵤ) (R / 2) ⊆ s := by
    rw [closedBall_prod_same, Prod.mk_zero_zero]
    exact fun p hp ↦ (hball (closedBall_subset_ball hR2 hp)).1
  obtain ⟨hF₁, hF₂⟩ := approximatesLinearOn_prodMap_estimates (happrox.mono_set hbox)
  refine ⟨R / 2, half_pos hR₀, fun y hy ↦ hFs' y ((mem_closedBall_zero_iff.1 hy).trans_lt hR2),
    fun x hx ↦ hFu'' x ((mem_closedBall_zero_iff.1 hx).trans_lt hR2), hF₁,
    fun η hη ↦ ?_, hF₂⟩
  -- Split the difference at `(q.1, p.2)`: the `x`-part contracts and the `y`-part is small on the
  -- slab.
  obtain ⟨δ, hδ, hslab⟩ := exists_slab hR2 (hFu'.mono fun p hp ↦ (hball hp).2) hFs' hη
  refine ⟨δ, hδ, fun p hp q hq _ hq₁ ↦ ?_⟩
  calc ‖(F p).1 - (F q).1‖
      ≤ ‖(F p).1 - (F (q.1, p.2)).1‖ + ‖(F (q.1, p.2)).1 - (F q).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖ :=
        add_le_add (by simpa using hF₁ p hp (q.1, p.2) ⟨hq.1, hp.2⟩)
          (hslab q.1 hq₁ p.2 hp.2 q.2 hq.2)

/-- **The λ-lemma** for a `C¹` map at a hyperbolic fixed point whose local stable and unstable
manifolds are the coordinate axes. Let `F` be `C¹` near the origin of `Eₛ × Eᵤ`, with `Eᵤ` proper,
preserve the stable axis `y = 0` and the unstable axis `x = 0` near the origin, and have derivative
`S × T` at the origin with `‖S‖ < 1` and `‖T⁻¹‖⁻¹ > 1`. Then for every slope bound `σ` there is
`r₀ > 0` such that on every box of radius `r ≤ r₀` the following holds. If `g₀` is `σ`-Lipschitz on
a ball of radius `ρ₀ ≤ r` with values in the ball of radius `r`, then for every large `n` the `n`-th
image of the graph `{(g₀ y, y)}` contains the graph of a map `g n` on the whole ball of radius `r`,
the maps `g n` tend to zero uniformly, and their Lipschitz constants tend to zero: the images of
the disc converge to the unstable axis. -/
theorem exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn
    (hF : ContDiffAt ℝ 1 F 0) (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    (hS : ‖S‖₊ < 1) (hT : 1 < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (σ : ℝ≥0) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ {g₀ : Eᵤ → Eₛ} {ρ₀ : ℝ}, 0 < ρ₀ → ρ₀ ≤ r →
      LipschitzOnWith σ g₀ (closedBall 0 ρ₀) → MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) →
      ∃ g : ℕ → Eᵤ → Eₛ,
        (∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : Eᵤ) r,
          (g n z, z) ∈ F^[n] '' ((fun y ↦ (g₀ y, y)) '' closedBall 0 ρ₀)) ∧
        (∀ τ : ℝ≥0, 0 < τ → ∀ᶠ n in atTop, LipschitzOnWith τ (g n) (closedBall 0 r)) ∧
        TendstoUniformlyOn g 0 atTop (closedBall 0 r) := by
  -- An expansion rate `1 < m < ‖T⁻¹‖⁻¹`, and an error `ε` small enough for the slope bound
  -- `σ + 1`.
  obtain ⟨m, hm, hmT⟩ := exists_between hT
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ≥0),
      ‖S‖₊ + ε + ε < 1 ∧ m + ε * (1 + (σ + 1)) < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := by
    have h₁ : Tendsto (fun ε : ℝ≥0 ↦ ‖S‖₊ + ε + ε) (𝓝 0) (𝓝 (‖S‖₊ + 0 + 0)) :=
      (tendsto_const_nhds.add tendsto_id).add tendsto_id
    have h₂ : Tendsto (fun ε : ℝ≥0 ↦ m + ε * (1 + (σ + 1))) (𝓝 0) (𝓝 (m + 0 * (1 + (σ + 1)))) :=
      tendsto_const_nhds.add (tendsto_id.mul_const _)
    rw [add_zero, add_zero] at h₁
    rw [zero_mul, add_zero] at h₂
    exact (h₁.eventually (gt_mem_nhds hS)).and (h₂.eventually (gt_mem_nhds hmT))
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hε : 0 < ε := hε
  obtain ⟨r₀, hr₀, hF₁₀, hF₂₀, hF₁, hF₁', hF₂⟩ := exists_box hF hF' hFs hFu hε
  refine ⟨r₀, hr₀, fun r hr g₀ ρ₀ hρ₀ hρ₀r hg₀ hg₀r ↦ ?_⟩
  have hsub : closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ⊆
      closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀ :=
    prod_mono (closedBall_subset_closedBall hr.2) (closedBall_subset_closedBall hr.2)
  have hk : ‖S‖₊ + ε < 1 := (lt_add_of_pos_right _ hε).trans hε₁
  -- The slope bound `σ + 1` is preserved: `k (σ + 1) + ε ≤ m (σ + 1)`.
  have hslope : (‖S‖₊ + ε) * (σ + 1) + ε ≤ m * (σ + 1) := by
    have h1 : (1 : ℝ≥0) ≤ σ + 1 := le_add_self
    calc (‖S‖₊ + ε) * (σ + 1) + ε ≤ (‖S‖₊ + ε) * (σ + 1) + ε * (σ + 1) := by
          gcongr
          exact le_mul_of_one_le_right' h1
      _ = (‖S‖₊ + ε + ε) * (σ + 1) := by ring
      _ ≤ 1 * (σ + 1) := by gcongr
      _ ≤ m * (σ + 1) := by gcongr
  exact TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn
    (F := F) (B := T) (r := r) (k := ‖S‖₊ + ε) (ε := ε)
    (fun y hy ↦ hF₁₀ y (closedBall_subset_closedBall hr.2 hy))
    (fun x hx ↦ hF₂₀ x (closedBall_subset_closedBall hr.2 hx))
    (fun p hp q hq ↦ hF₁ p (hsub hp) q (hsub hq))
    (fun η hη ↦ (hF₁' η hη).imp fun δ ⟨hδ, h⟩ ↦
      ⟨hδ, fun p hp q hq hp₁ hq₁ ↦ h p (hsub hp) q (hsub hq) hp₁ hq₁⟩)
    (fun p hp q hq ↦ hF₂ p (hsub hp) q (hsub hq)) hk hm hε₂.le hslope hρ₀ hρ₀r
    (hg₀.weaken le_self_add) hg₀r

end ContDiffAt
