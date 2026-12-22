/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Disk
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.Algebra.Indicator

/-!
# Continuity in `L¹` of the Green kernel of a ball in its pole

Let `B` be the unit ball of `ℝⁿ` or a disk of `ℂ`, and `G` its Dirichlet Green kernel. This file
proves that `y ↦ 1_B(y) G(·, y)` is a continuous map from the whole space into `L¹(B)`: for every
`y₀`,

`∫_B |1_B(y) G(x, y) - 1_B(y₀) G(x, y₀)| dx → 0` as `y → y₀`.

Inside the ball this is continuity of `G(·, y)` in `L¹(B)`. At a point `y₀` of the sphere, where
`G(·, y₀) = 0`, it says that `G(·, y) → 0` in `L¹(B)` as the pole `y` tends to the sphere; outside
the closed ball the map vanishes near `y₀`. Equivalently, for `y₀` in the closed ball,
`∫_B |G(x, y) - G(x, y₀)| dx → 0` as `y → y₀` within the closed ball. This continuity is the input
for passing to the limit in Green potentials `x ↦ ∫ 1_B(y) G(x, y) dν(y)` along weakly convergent
finite measures `ν`, as in the Riesz decomposition of a subharmonic function on a ball.

The pointwise convergence `G(x, y) → G(x, y₀)` for `x ≠ y₀` does not suffice by itself, since the
singularity of `G(x, ·)` at `x = y` moves with `y`. The argument uses instead the bound
`|G(x, y)| ≤ |K(x - y)| + C` by a locally integrable kernel `K` continuous off `0`, here the
Newtonian kernel, and dominated convergence with the translated bounds `|K(· - y)| + C`
(`MeasureTheory.Integrable.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub`), which converge in
`L¹(B)` because translation is continuous in `L¹`. This is done once for any kernel with such a
bound that is continuous in its second variable (in the ambient space) at the points of the closed
ball off the diagonal and vanishes on the sphere
(`TauCeti.tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le`), and applied to the
Green kernel of the unit ball of `ℝⁿ` and to that of a disk of `ℂ` of any centre and radius. In
dimension two `TauCeti.ballGreenKernel` vanishes identically, and the planar Green kernel is
`TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le`: the continuity of
  `y ↦ 1_B(y) G(·, y)` into `L¹(B)` for a kernel dominated by a locally integrable kernel.
* `TauCeti.tendsto_setIntegral_abs_ball_sub_of_abs_le`: the same kernel is continuous in its pole
  into `L¹(B)` within the closed ball.
* `TauCeti.tendsto_setIntegral_abs_indicator_ballGreenKernel_sub`,
  `TauCeti.tendsto_setIntegral_abs_ballGreenKernel_sub_right`: the Green kernel of the unit ball
  of `ℝⁿ`.
* `TauCeti.tendsto_setIntegral_abs_indicator_planarGreenKernelDisk_sub`,
  `TauCeti.tendsto_setIntegral_abs_planarGreenKernelDisk_sub`: the Green kernel of a disk.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (the Riesz
  decomposition, Proposition 4.22).
* L. C. Evans, *Partial Differential Equations*, Section 2.2.4 (Green's function for a ball).
-/

public section

namespace TauCeti

open Filter Topology MeasureTheory Metric Set

section General

variable {E : Type*} [NormedAddCommGroup E] {K : E → ℝ} {G : E → E → ℝ} {c : E} {R C : ℝ}

variable [MeasurableSpace E] {μ : Measure E}

/-- **The kernel of a ball is continuous in its pole, in `L¹`.** Let `B = ball c R` in a
nontrivial finite-dimensional space with an additive Haar measure, and let `G` be a kernel on `B`
with `|G(x, y)| ≤ |K(x - y)| + C` for `x ≠ y` in `B`, where `K` is locally integrable and continuous
off `0`. Suppose that, for every `x ∈ B`, `G(x, ·)` is continuous (in the ambient space) at every
point of the closed ball other than `x`, and vanishes on the sphere. Then `y ↦ 1_B(y) G(·, y)` is
continuous into `L¹(B)`: `∫_B |1_B(y) G(x, y) - 1_B(y₀) G(x, y₀)| dx → 0` as `y → y₀`, for every
`y₀`. -/
theorem tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (hK : LocallyIntegrable K μ) (hKc : ∀ w ≠ 0, ContinuousAt K w)
    (hGm : ∀ y ∈ ball c R, AEStronglyMeasurable (fun x ↦ G x y) (μ.restrict (ball c R)))
    (hGK : ∀ x ∈ ball c R, ∀ y ∈ ball c R, x ≠ y → |G x y| ≤ |K (x - y)| + C)
    (hGc : ∀ x ∈ ball c R, ∀ y ∈ closedBall c R, x ≠ y → ContinuousAt (G x) y)
    (hG0 : ∀ x ∈ ball c R, ∀ y ∈ sphere c R, G x y = 0) (y₀ : E) :
    Tendsto (fun y ↦ ∫ x in ball c R,
      |(ball c R).indicator (G x) y - (ball c R).indicator (G x) y₀| ∂μ) (𝓝 y₀) (𝓝 0) := by
  by_cases hy₀ : y₀ ∈ closedBall c R
  swap
  · -- Off the closed ball the indicator vanishes near `y₀`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy₀] with y hy
    have h₀ : y₀ ∉ ball c R := fun h ↦ hy₀ (ball_subset_closedBall h)
    have h : y ∉ ball c R := fun h ↦ hy (ball_subset_closedBall h)
    simp [indicator_of_notMem h, indicator_of_notMem h₀]
  -- The bound `k (x - y)`, where `‖x - y‖ < 2 R` for `x ∈ ball c R` and `y ∈ closedBall c R`.
  set k : E → ℝ := (ball 0 (2 * R)).indicator fun w ↦ |K w| + |C| with hk_def
  have hk : Integrable k μ := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    exact ((hK.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set
      ball_subset_closedBall).norm.add (integrableOn_const measure_ball_lt_top.ne)
  have hsub {x y : E} (hx : x ∈ ball c R) (hy : y ∈ closedBall c R) :
      x - y ∈ ball 0 (2 * R) := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    linarith [dist_triangle_right x y c, mem_ball.1 hx, mem_closedBall.1 hy]
  have hne : ∀ᵐ x ∂μ.restrict (ball c R), x ≠ y₀ :=
    ae_restrict_of_ae (μ.ae_ne y₀)
  have hind (y : E) : AEStronglyMeasurable (fun x ↦ (ball c R).indicator (G x) y)
      (μ.restrict (ball c R)) := by
    by_cases hy : y ∈ ball c R
    · simpa only [indicator_of_mem hy] using hGm y hy
    · simp only [indicator_of_notMem hy]
      exact aestronglyMeasurable_const
  -- The bound holds for every `y`: in the ball by `hGK`, outside it the indicator vanishes.
  have hbound (y : E) : ∀ᵐ x ∂μ.restrict (ball c R),
      ‖(ball c R).indicator (G x) y‖ ≤ k (x - y) := by
    by_cases hy : y ∈ ball c R
    · filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (μ.ae_ne y)] with x hx hxy
      rw [indicator_of_mem hy, Real.norm_eq_abs, hk_def,
        indicator_of_mem (hsub hx (ball_subset_closedBall hy))]
      exact (hGK x hx y hy hxy).trans (by gcongr; exact le_abs_self C)
    · refine .of_forall fun x ↦ ?_
      rw [indicator_of_notMem hy, norm_zero, hk_def]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _
  have hkc : ∀ᵐ x ∂μ.restrict (ball c R), ContinuousAt k (x - y₀) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with x hx hxy
    exact ((hKc _ (sub_ne_zero.2 hxy)).abs.add continuousAt_const).congr
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hx hy₀)) fun w hw ↦
        (indicator_of_mem hw _).symm)
  have hlim : ∀ᵐ x ∂μ.restrict (ball c R), Tendsto (fun y ↦ (ball c R).indicator (G x) y)
      (𝓝 y₀) (𝓝 ((ball c R).indicator (G x) y₀)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with x hx hxy
    exact ((hGc x hx y₀ hy₀ hxy).indicator fun h ↦
      hG0 x hx y₀ (frontier_ball_subset_sphere h)).tendsto
  simpa only [Real.norm_eq_abs] using hk.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub
    tendsto_id hkc (.of_forall hind) (hind y₀) (.of_forall hbound) (hbound y₀) hlim

/-- On the closed ball, the indicator form of a kernel vanishing on the sphere is the kernel. -/
private theorem tendsto_nhdsWithin_of_tendsto_indicator [OpensMeasurableSpace E]
    (hG0 : ∀ x ∈ ball c R, ∀ y ∈ sphere c R, G x y = 0) {y₀ : E} (hy₀ : y₀ ∈ closedBall c R)
    (h : Tendsto (fun y ↦ ∫ x in ball c R,
      |(ball c R).indicator (G x) y - (ball c R).indicator (G x) y₀| ∂μ) (𝓝 y₀) (𝓝 0)) :
    Tendsto (fun y ↦ ∫ x in ball c R, |G x y - G x y₀| ∂μ) (𝓝[closedBall c R] y₀) (𝓝 0) := by
  have hind {x y : E} (hx : x ∈ ball c R) (hy : y ∈ closedBall c R) :
      (ball c R).indicator (G x) y = G x y := by
    by_cases h : y ∈ ball c R
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hG0 x hx y (by rw [← closedBall_sdiff_ball]; exact ⟨hy, h⟩)]
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hind hx hy, hind hx hy₀]

/-- **The kernel of a ball is continuous in its pole on the closed ball, in `L¹`.** Under the
hypotheses of `TauCeti.tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le`, for `y₀` in the
closed ball `∫_B |G(x, y) - G(x, y₀)| dx → 0` as `y → y₀` within the closed ball. For `y₀` on the
sphere `G(·, y₀) = 0`, so `G(·, y) → 0` in `L¹(B)` as the pole tends to the sphere. -/
theorem tendsto_setIntegral_abs_ball_sub_of_abs_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (hK : LocallyIntegrable K μ) (hKc : ∀ w ≠ 0, ContinuousAt K w)
    (hGm : ∀ y ∈ ball c R, AEStronglyMeasurable (fun x ↦ G x y) (μ.restrict (ball c R)))
    (hGK : ∀ x ∈ ball c R, ∀ y ∈ ball c R, x ≠ y → |G x y| ≤ |K (x - y)| + C)
    (hGc : ∀ x ∈ ball c R, ∀ y ∈ closedBall c R, x ≠ y → ContinuousAt (G x) y)
    (hG0 : ∀ x ∈ ball c R, ∀ y ∈ sphere c R, G x y = 0) {y₀ : E} (hy₀ : y₀ ∈ closedBall c R) :
    Tendsto (fun y ↦ ∫ x in ball c R, |G x y - G x y₀| ∂μ) (𝓝[closedBall c R] y₀) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_indicator hG0 hy₀
    (tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le hK hKc hGm hGK hGc hG0 y₀)

end General

open InnerProductSpace

section Ball

variable {n : ℕ}

/-- **The Green kernel of the unit ball is continuous in its pole, in `L¹`.** For the unit ball
`B` of `ℝⁿ`, the map `y ↦ 1_B(y) G(·, y)` is continuous into `L¹(B)`: for every `y₀`,
`∫_B |1_B(y) G(x, y) - 1_B(y₀) G(x, y₀)| dx → 0` as `y → y₀`. In dimension two the kernel
`TauCeti.ballGreenKernel 2` vanishes identically; see
`TauCeti.tendsto_setIntegral_abs_indicator_planarGreenKernelDisk_sub` for the planar kernel. -/
theorem tendsto_setIntegral_abs_indicator_ballGreenKernel_sub (y₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun y ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(ball 0 1).indicator (ballGreenKernel n x) y -
        (ball 0 1).indicator (ballGreenKernel n x) y₀|) (𝓝 y₀) (𝓝 0) := by
  rcases n with _ | n
  · -- The space `ℝ⁰` is a point.
    refine tendsto_const_nhds.congr fun y ↦ ?_
    rw [Subsingleton.elim y y₀]
    simp
  obtain ⟨C, hC⟩ := exists_abs_ballGreenKernel_le (n + 1)
  refine tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le (G := ballGreenKernel (n + 1))
    (locallyIntegrable_newtonianKernel (n + 1))
    (fun w hw ↦ (contDiffAt_newtonianKernel _ hw).continuousAt)
    (fun y _ ↦ ((measurable_ballGreenKernel _).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hC
    (fun x hx y hy hxy ↦ ?_) (fun x _ y hy ↦ ballGreenKernel_eq_zero_of_norm_eq_one_right x
      (mem_sphere_zero_iff_norm.1 hy)) y₀
  have hxy' : ‖x‖ * ‖y‖ < 1 := (mul_le_of_le_one_right (norm_nonneg x)
    (mem_closedBall_zero_iff.1 hy)).trans_lt (mem_ball_zero_iff.1 hx)
  exact (harmonicAt_ballGreenKernel (Ne.symm hxy)
    (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxy'.ne)).1.continuousAt

/-- **The Green kernel of the unit ball is continuous in its pole on the closed ball, in `L¹`.**
Let `B` be the unit ball of `ℝⁿ`. For `y₀` in the closed ball, `∫_B |G(x, y) - G(x, y₀)| dx → 0`
as `y → y₀` within the closed ball. For `y₀` on the sphere `G(·, y₀) = 0`, so `G(·, y) → 0` in
`L¹(B)` as the pole tends to the sphere. This is the form, with the pole in the second variable, of
`TauCeti.tendsto_setIntegral_abs_ballGreenKernel_sub`. -/
theorem tendsto_setIntegral_abs_ballGreenKernel_sub_right {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : y₀ ∈ closedBall 0 1) :
    Tendsto (fun y ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |ballGreenKernel n x y - ballGreenKernel n x y₀|) (𝓝[closedBall 0 1] y₀) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_indicator (fun x _ _ hy ↦
    ballGreenKernel_eq_zero_of_norm_eq_one_right x (mem_sphere_zero_iff_norm.1 hy)) hy₀
    (tendsto_setIntegral_abs_indicator_ballGreenKernel_sub y₀)

end Ball

section Disk

/-- **The Green kernel of a disk is continuous in its pole, in `L¹`.** For the disk `D = ball c R`
of `ℂ`, the map `y ↦ 1_D(y) G(·, y)`, with `G = TauCeti.planarGreenKernelDisk c R`, is continuous
into `L¹(D)`: for every `y₀`, `∫_D |1_D(y) G(x, y) - 1_D(y₀) G(x, y₀)| dx → 0` as `y → y₀`. -/
theorem tendsto_setIntegral_abs_indicator_planarGreenKernelDisk_sub (c : ℂ) (R : ℝ) (y₀ : ℂ) :
    Tendsto (fun y ↦ ∫ x in ball c R, |(ball c R).indicator (planarGreenKernelDisk c R x) y -
      (ball c R).indicator (planarGreenKernelDisk c R x) y₀|) (𝓝 y₀) (𝓝 0) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hR' : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have hGm : Measurable (Function.uncurry (planarGreenKernelDisk c R)) := by
    have : Function.uncurry (planarGreenKernelDisk c R) = Function.uncurry planarGreenKernel ∘
        fun p : ℂ × ℂ ↦ (R⁻¹ • (p.1 - c), R⁻¹ • (p.2 - c)) :=
      funext fun p ↦ planarGreenKernelDisk_def c R p.1 p.2
    rw [this]
    exact measurable_planarGreenKernel.comp (by fun_prop)
  -- The kernel is dominated by the planar Newtonian kernel read at the scale of the disk.
  refine tendsto_setIntegral_abs_indicator_ball_sub_of_abs_le (G := planarGreenKernelDisk c R)
    (K := fun w ↦ planarNewtonianKernel (R⁻¹ • w)) (C := |planarNewtonianKernel 2|)
    (locallyIntegrable_planarNewtonianKernel.comp_smul hR')
    (fun w hw ↦ (contDiffAt_planarNewtonianKernel (n := 0) (smul_ne_zero hR' hw)).continuousAt.comp
      (continuous_const_smul _).continuousAt)
    (fun y _ ↦ (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (fun x hx y hy hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun x _ y hy ↦
      planarGreenKernelDisk_eq_zero_of_norm_sub_eq hR (mem_sphere_iff_norm.1 hy)) y₀
  · rw [planarGreenKernelDisk_def]
    refine (abs_planarGreenKernel_le ((norm_inv_smul_lt_one_iff hR).2 (mem_ball_iff_norm.1 hx))
      ((norm_inv_smul_lt_one_iff hR).2 (mem_ball_iff_norm.1 hy))
      (fun h ↦ hxy (sub_left_inj.1 (smul_right_injective ℂ hR' h)).symm)).trans_eq ?_
    rw [← planarNewtonianKernel_neg (R⁻¹ • (x - y))]
    congr 3
    module
  · by_cases h : y ∈ ball c R
    · exact (harmonicAt_planarGreenKernelDisk hR (mem_ball_iff_norm.1 hx) (mem_ball_iff_norm.1 h)
        (Ne.symm hxy)).1.continuousAt
    · have hs : y ∈ sphere c R := by rw [← closedBall_sdiff_ball]; exact ⟨hy, h⟩
      exact (differentiableAt_planarGreenKernelDisk (mem_ball_iff_norm.1 hx).le
        (mem_sphere_iff_norm.1 hs).le (Ne.symm hxy)).continuousAt

/-- **The Green kernel of a disk is continuous in its pole on the closed disk, in `L¹`.** Let
`D = ball c R` be a disk of `ℂ` and `G = TauCeti.planarGreenKernelDisk c R`. For `y₀` in the
closed disk, `∫_D |G(x, y) - G(x, y₀)| dx → 0` as `y → y₀` within the closed disk. For `y₀` on the
circle `G(·, y₀) = 0`, so `G(·, y) → 0` in `L¹(D)` as the pole tends to the circle. -/
theorem tendsto_setIntegral_abs_planarGreenKernelDisk_sub {c y₀ : ℂ} {R : ℝ}
    (hy₀ : y₀ ∈ closedBall c R) :
    Tendsto (fun y ↦ ∫ x in ball c R, |planarGreenKernelDisk c R x y -
      planarGreenKernelDisk c R x y₀|) (𝓝[closedBall c R] y₀) (𝓝 0) := by
  rcases le_or_gt R 0 with hR | hR
  · simpa [ball_eq_empty.2 hR] using tendsto_const_nhds
  exact tendsto_nhdsWithin_of_tendsto_indicator (fun _ _ _ hy ↦
    planarGreenKernelDisk_eq_zero_of_norm_sub_eq hR (mem_sphere_iff_norm.1 hy)) hy₀
    (tendsto_setIntegral_abs_indicator_planarGreenKernelDisk_sub c R y₀)

end Disk

end TauCeti
