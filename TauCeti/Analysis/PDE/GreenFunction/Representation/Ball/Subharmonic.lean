/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Mollification
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Laplacian
import TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The Riesz representation of a subharmonic function on a ball

Let `u : ℝⁿ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on an open set `Ω` containing the
closed ball `closedBall c R`, finite somewhere on each connected component of `Ω`, and let `ν` be
its Riesz measure: the measure on `Ω` with `∫ Δφ u = ∫ φ dν` for every test function `φ` on `Ω`.
For `n ≠ 0, 2` this file proves that almost everywhere in the ball `B = B(c, R)`,
`u(x) = P_{c,R}[u](x) - ∫_B G_{c,R}(x, t) dν(t)`,
where `P_{c,R}[u]` is the Poisson integral of the restriction of `u` to `sphere c R`
(`TauCeti.rescaledBallPoissonIntegral`) and `G_{c,R} = TauCeti.rescaledBallGreenKernel n c R` is
the Dirichlet Green kernel of `B`
(`ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`).
In particular `u` is finite almost everywhere in `B`. The case of the unit ball, with
`TauCeti.ballPoissonIntegral` and `TauCeti.ballGreenKernel`, is
`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`.

The proof passes to the limit in Green's representation formula
`uₖ(x) = P_{c,R}[uₖ](x) - ∫_B G_{c,R}(x, y) Δuₖ(y) dy` for the smooth radial mollifications
`uₖ = ρₖ ⋆ u`
(`TauCeti.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_mul_laplacian`),
which holds on `B` itself since `uₖ` is smooth on a neighbourhood of the closed ball. Radial
kernels mollify a subharmonic function from above and converge to it at every point
(`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`). So `uₖ(x)`
tends to `u(x)` everywhere in `B`, and on the sphere `u ≤ uₖ ≤ sup u` gives the domination under
which the Poisson integrals converge
(`TauCeti.ESubharmonicOn.tendsto_rescaledBallPoissonIntegral_of_le`), since `u` is integrable on
the sphere (`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul`). The Green
potentials of the measures `Δuₖ` converge in `L¹(B)` to that of `ν`
(`TauCeti.tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1`), hence almost
everywhere along a subsequence.

In dimension two `TauCeti.rescaledBallGreenKernel` vanishes identically, and the Green kernel of
a disk is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`: the
  Riesz representation of a subharmonic function on a ball `B(c, R)`, almost everywhere.
* `TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`: the case of
  the unit ball.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open ContinuousLinearMap Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EReal} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]

/-- The mollifications `ρ k ⋆ u` of a subharmonic function `u` by the radial kernels of
`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal` are eventually
`C²` near the closed ball `closedBall c R`, lie above `u` there and are bounded above uniformly in
`k`. -/
private theorem ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le
    (hu : ESubharmonicOn u Ω) (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R) (hΩ : closedBall c R ⊆ Ω)
    {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρd : ∀ k, ContDiff ℝ ∞ (ρ k)) (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρ1 : ∀ k, ∫ y, ρ k y = 1)
    (hρs : ∀ k : ℕ, Function.support (ρ k) ⊆ ball 0 (1 / (k + 1)))
    (hρle : ∀ (k : ℕ) x, closedBall x (1 / (k + 1)) ⊆ Ω →
      u x ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y ∈ closedBall c R,
      ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ∧
        u y ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal) ∧
          (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ≤ M := by
  obtain ⟨δ, hδ, hδΩ⟩ := exists_pos_closedBall_add_subset Ω.isOpen hR hΩ
  -- `u` is bounded above on the compact neighbourhood `closedBall c (δ + R)` of the closed ball.
  obtain ⟨M, hM⟩ := (hu.upperSemicontinuousOn.mono hδΩ).exists_forall_le_coe
    (isCompact_closedBall c (δ + R)) fun y hy ↦ hu.ne_top y (hδΩ hy)
  refine ⟨max M 0, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  intro y hy
  have hyδ : closedBall y (1 / ((k : ℝ) + 1)) ⊆ closedBall c (δ + R) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy])
  refine ⟨((hρd k).of_le (by simp)).contDiffAt_convolution_left_of_locallyIntegrableOn (n := 2)
    ((hρs k).trans ball_subset_closedBall) Ω.isOpen hloc (hyδ.trans hδΩ),
    hρle k y (hyδ.trans hδΩ), ?_⟩
  -- Where the mollification exists it averages values of `(u ·).toReal ≤ max M 0`; elsewhere it
  -- is `0`.
  by_cases hex : ConvolutionExistsAt (ρ k) (fun y ↦ (u y).toReal) y (lsmul ℝ ℝ)
  · refine convolution_lsmul_le_of_forall_le (hρs k) (hρ0 k) (hρ1 k) hex fun z hz ↦ ?_
    have hzK := hyδ (ball_subset_closedBall hz)
    by_cases hz' : u z = ⊥
    · simp [hz']
    have := hM z hzK
    rw [← EReal.coe_toReal (hu.ne_top z (hδΩ hzK)) hz', EReal.coe_le_coe_iff] at this
    exact this.trans (le_max_left _ _)
  · rw [convolution_def, integral_undef hex]
    exact le_max_right _ _

/-- **The Riesz representation on a ball `B(c, R)`, almost everywhere.** Let `n ≠ 0, 2`, and let
`u` be subharmonic on an open `Ω` containing the closed ball `closedBall c R`, in the sense of
functions with values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω`. Let
`ν` be a measure on `Ω`, finite on compact sets, representing the distributional Laplacian of `u`
on `Ω`. Then for almost every `x` in `B(c, R)`,
`u x = P_{c,R}[u](x) - ∫_{B(c, R)} G_{c,R}(x, t) dν(t)`, with `P_{c,R}[u]` the Poisson integral
of the values of `u` on `sphere c R` and `G_{c,R}` the Green kernel of `B(c, R)`. -/
theorem ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel
    (hn : n ≠ 2) (hn0 : n ≠ 0) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hΩ : closedBall c R ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (ball c R),
      u x = ((rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
          rescaledBallGreenKernel n c R x t ∂ν : ℝ) : EReal) := by
  -- For `R ≤ 0` the ball is empty.
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- The real part of `u` is locally integrable, and `u ≠ ⊥` a.e. on `Ω`.
  have hloc := hu.locallyIntegrableOn Ω.isOpen
  have hbot := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hu.ae_ne_bot Ω.isOpen hfin)
  -- Smooth radial kernels `ρ k` supported in `ball 0 (1 / (k + 1))` mollify `u` from above, and
  -- the mollifications converge to `u` wherever `u` is finite.
  obtain ⟨ρ, hρ, hρle, hρlim⟩ :=
    hu.exists_contDiff_radial_tendsto_convolution_lsmul_toReal Ω.isOpen hbot
  simp only [forall_and] at hρ
  obtain ⟨hρd, -, hρ0, hρ1, hρsupp⟩ := hρ
  have hρb (k : ℕ) := (hρsupp k).subset
  have hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets :=
    ((tendsto_closedBall_smallSets 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).smallSets_mono
      (.of_forall fun k ↦ (hρb k).trans ball_subset_closedBall)
  have hconv {y : EuclideanSpace ℝ (Fin n)} (hyΩ : y ∈ Ω) (hy : u y ≠ ⊥) :
      Tendsto (fun k ↦ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop (𝓝 (u y).toReal) := by
    have := (hρlim y hyΩ).mono_right nhdsWithin_le_nhds
    rw [← EReal.coe_toReal (hu.ne_top y hyΩ) hy] at this
    exact EReal.tendsto_coe.1 this
  obtain ⟨M, hM⟩ :=
    hu.exists_eventually_contDiffAt_convolution_and_le hloc hR.le hΩ hρd hρ0 hρ1 hρb hρle
  -- The Poisson integrals of the mollifications converge to that of `u`.
  have hP := hu.tendsto_rescaledBallPoissonIntegral_of_le Ω.isOpen hfin hR hΩ (l := atTop)
    (w := fun k ↦ ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal)
    (hM.mono fun k hk ↦ (ContinuousOn.comp_continuous (fun y hy ↦
      (hk y (sphere_subset_closedBall hy)).1.continuousAt.continuousWithinAt) (by fun_prop)
        fun θ ↦ add_smul_mem_sphere_one hR.le θ.property).aestronglyMeasurable)
    (hM.mono fun k hk y hy ↦ (hk y (sphere_subset_closedBall hy)).2.1)
    (hM.mono fun k hk y hy ↦ (hk y (sphere_subset_closedBall hy)).2.2)
    fun y hy ↦ hconv (hΩ (sphere_subset_closedBall hy))
  -- Along a subsequence, the Green potentials of the mollified measures converge a.e. to that of
  -- `ν`.
  obtain ⟨ns, hns, hG⟩ :=
    exists_seq_tendsto_ae_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution hloc huν
      hΩ (.of_forall hρd) (.of_forall hρ0) (.of_forall hρ1) hρs
  filter_upwards [hG, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbot] with x hxG hx hxb
  have hxΩ : x ∈ Ω := hΩ (ball_subset_closedBall hx)
  have hux := hxb hxΩ
  -- By Green's representation of the mollifications, their Green potentials at `x` also converge
  -- to `P_{c,R}[u](x) - u(x)`.
  have hG' : Tendsto (fun k ↦ ∫ y in ball c R, rescaledBallGreenKernel n c R x y *
      Δ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop
      (𝓝 (rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x - (u x).toReal)) := by
    refine ((hP x).sub (hconv hxΩ hux)).congr' ?_
    filter_upwards [hM] with k hk
    have := eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_mul_laplacian
      hn hn0 (fun y hy ↦ (hk y hy).1) hx
    linarith
  rw [← EReal.coe_toReal (hu.ne_top x hxΩ) hux, EReal.coe_eq_coe_iff,
    ← tendsto_nhds_unique (hG'.comp hns.tendsto_atTop) hxG]
  ring

/-- **The Riesz representation on the unit ball, almost everywhere.** Let `n ≠ 0, 2`, and let `u`
be subharmonic on an open `Ω` containing the closed unit ball, in the sense of functions with
values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω`. Let `ν` be a measure
on `Ω`, finite on compact sets, representing the distributional Laplacian of `u` on `Ω`. Then for
almost every `x` in the unit ball, `u x = P[u](x) - ∫_B G(x, t) dν(t)`, with `P[u]` the Poisson
integral of the values of `u` on the unit sphere and `G` the Green kernel of the unit ball. -/
theorem ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel (hn : n ≠ 2)
    (hn0 : n ≠ 0) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      u x = ((ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1, ballGreenKernel n x t ∂ν : ℝ) :
          EReal) := by
  simpa using
    hu.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel hn hn0 hfin huν hΩ

end TauCeti
