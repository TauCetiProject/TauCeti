/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Mollification
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Laplacian
import TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The Riesz representation of a subharmonic function on the unit ball

Let `u : ℝⁿ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on an open set `Ω` containing the
closed unit ball, finite somewhere on each connected component of `Ω`, and let `ν` be its Riesz
measure: the measure on `Ω` with `∫ Δφ u = ∫ φ dν` for every test function `φ` on `Ω`. For
`n ≠ 2` this file proves that almost everywhere in the unit ball `B`,
`u(x) = P[u](x) - ∫_B G(x, t) dν(t)`,
where `P[u]` is the Poisson integral of the restriction of `u` to the unit sphere
(`TauCeti.ballPoissonIntegral`) and `G = TauCeti.ballGreenKernel n` is the Dirichlet Green kernel
of `B` (`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`). In
particular `u` is finite almost everywhere in `B`.

The proof passes to the limit in Green's representation formula
`uₖ(x) = P[uₖ](x) - ∫_B G(x, y) Δuₖ(y) dy` for the smooth radial mollifications `uₖ = ρₖ ⋆ u`
(`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian`). Radial kernels
mollify a subharmonic function from above and converge to it at every point
(`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`). So `uₖ(x)`
tends to `u(x)` everywhere in `B`, and on the sphere `u ≤ uₖ ≤ sup u` gives the domination under
which the Poisson integrals converge, since `u` is integrable on the sphere
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere`). The Green potentials of the measures
`Δuₖ` converge in `L¹(B)` to that of `ν`
(`TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`), hence almost everywhere
along a subsequence.

In dimension two `TauCeti.ballGreenKernel` vanishes identically, and the Green kernel of the disk
is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`: the Riesz
  representation of a subharmonic function on the unit ball, almost everywhere.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open ContinuousLinearMap Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution ContDiff Distributions

variable {n : ℕ}

section Poisson

variable {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → EReal}

/-- **Poisson integrals of approximations from above.** Let `u` be subharmonic on an open `U`
containing the closed unit ball, in the sense of functions with values in `[-∞, ∞)`, and finite
somewhere on each connected component of `U`. If functions `w i`, measurable on the unit sphere,
satisfy `u ≤ w i ≤ M` there and tend to `u` at each point of the sphere where `u` is finite, then
`P[w i](x) → P[u](x)` at every `x`. -/
theorem ESubharmonicOn.tendsto_ballPoissonIntegral_of_le (hn0 : n ≠ 0) (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥)
    (hUb : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwm : ∀ᶠ i in l, AEStronglyMeasurable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ w i y) volume.toSphere)
    (hle : ∀ᶠ i in l, ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u y ≤ w i y) {M : ℝ}
    (hM : ∀ᶠ i in l, ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w i y ≤ M)
    (hlim : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u y ≠ ⊥ →
      Tendsto (fun i ↦ w i y) l (𝓝 (u y).toReal))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ ballPoissonIntegral
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ w i y) x) l
      (𝓝 (ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
        x)) := by
  have hs := hu.isSuperharmonicOn_neg hfin
  -- A point of the open ball where `u` is finite: `u ≠ ⊥` almost everywhere on `U`.
  obtain ⟨x₀, hx₀, hx₀u⟩ : ∃ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-u) x₀ ≠ ⊤ := by
    have : (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume 0 one_pos).ne'
    exact (((ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hUb) (hs.ae_ne_top hU)))).exists
  -- On the sphere `u` is integrable and finite almost everywhere, which gives the domination
  -- `|w i| ≤ |u| + |M|`.
  have hint : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
      volume.toSphere := by
    convert (hs.integrable_toReal_sphere hn0 hUb hx₀ hx₀u).neg using 1
    ext y
    simp
  refine tendsto_ballPoissonIntegral_of_dominated (bound := fun y ↦ |(u y).toReal| + |M|) hwm ?_
    (hint.abs.add (integrable_const _)) ?_ x
  · filter_upwards [hle, hM] with i hi hiM
    filter_upwards [hs.ae_ne_top_sphere hn0 hUb hx₀ hx₀u] with y hy
    have hlo := hi y y.property
    rw [← EReal.coe_toReal (hu.ne_top y (hUb (sphere_subset_closedBall y.property)))
      (by simpa [EReal.neg_eq_top_iff] using hy), EReal.coe_le_coe_iff] at hlo
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (u y).toReal, abs_nonneg (u y).toReal, le_abs_self M,
      abs_nonneg M, hiM y y.property]
  · filter_upwards [hs.ae_ne_top_sphere hn0 hUb hx₀ hx₀u] with y hy
    exact hlim y y.property (by simpa [EReal.neg_eq_top_iff] using hy)

end Poisson

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EReal} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]

/-- The mollifications `ρ k ⋆ u` of a subharmonic function `u` by the radial kernels of
`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal` are eventually
`C²` near the closed unit ball, lie above `u` there and are bounded above uniformly in `k`. -/
private theorem ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le
    (hu : ESubharmonicOn u Ω) (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω) {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ∀ k : ℕ, ContDiff ℝ ∞ (ρ k) ∧ (ρ k).IsRadial ∧ (∀ y, 0 ≤ ρ k y) ∧ ∫ y, ρ k y = 1 ∧
      Function.support (ρ k) = ball 0 (1 / (k + 1)))
    (hρle : ∀ (k : ℕ) x, closedBall x (1 / (k + 1)) ⊆ Ω →
      u x ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ∧
        u y ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal) ∧
          (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ≤ M := by
  obtain ⟨δ, hδ, hδΩ⟩ := exists_pos_closedBall_add_subset Ω.isOpen zero_le_one hΩ
  -- `u` is bounded above on the compact neighbourhood `closedBall 0 (δ + 1)` of the closed ball.
  obtain ⟨c, hc⟩ := (hu.upperSemicontinuousOn.mono hδΩ).exists_forall_le_coe
    (isCompact_closedBall 0 (δ + 1)) fun y hy ↦ hu.ne_top y (hδΩ hy)
  refine ⟨max c 0, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  intro y hy
  have hyδ : closedBall y (1 / ((k : ℝ) + 1)) ⊆ closedBall 0 (δ + 1) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith [mem_closedBall_zero_iff.1 hy])
  refine ⟨((hρ k).1.of_le (by simp)).contDiffAt_convolution_left_of_locallyIntegrableOn (n := 2)
    ((hρ k).2.2.2.2.subset.trans ball_subset_closedBall) Ω.isOpen hloc (hyδ.trans hδΩ),
    hρle k y (hyδ.trans hδΩ), ?_⟩
  -- Where the mollification exists it averages values of `(u ·).toReal ≤ max c 0`; elsewhere it
  -- is `0`.
  by_cases hex : ConvolutionExistsAt (ρ k) (fun y ↦ (u y).toReal) y (lsmul ℝ ℝ)
  · refine convolution_lsmul_le_of_forall_le (hρ k).2.2.2.2.subset (hρ k).2.2.1 (hρ k).2.2.2.1
      hex fun z hz ↦ ?_
    have hzK := hyδ (ball_subset_closedBall hz)
    by_cases hz' : u z = ⊥
    · simp [hz']
    have := hc z hzK
    rw [← EReal.coe_toReal (hu.ne_top z (hδΩ hzK)) hz', EReal.coe_le_coe_iff] at this
    exact this.trans (le_max_left _ _)
  · rw [convolution_def, integral_undef hex]
    exact le_max_right _ _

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
  -- `-u` is superharmonic, so the real part of `u` is locally integrable and `u ≠ ⊥` a.e.
  have hs := hu.isSuperharmonicOn_neg hfin
  have hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω := by
    convert (hs.locallyIntegrableOn Ω.isOpen).neg using 1
    ext y
    simp
  have hbot : ∀ᵐ y, y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) → u y ≠ ⊥ := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (hs.ae_ne_top Ω.isOpen)]
      with y hy hyΩ
    simpa [EReal.neg_eq_top_iff] using hy hyΩ
  -- Smooth radial kernels `ρ k` supported in `ball 0 (1 / (k + 1))` mollify `u` from above, and
  -- the mollifications converge to `u` wherever `u` is finite.
  obtain ⟨ρ, hρ, hρle, hρlim⟩ :=
    hu.exists_contDiff_radial_tendsto_convolution_lsmul_toReal Ω.isOpen hbot hloc
  have hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets :=
    ((tendsto_closedBall_smallSets 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).smallSets_mono
      (.of_forall fun k ↦ (hρ k).2.2.2.2.subset.trans ball_subset_closedBall)
  have hconv {y : EuclideanSpace ℝ (Fin n)} (hyΩ : y ∈ Ω) (hy : u y ≠ ⊥) :
      Tendsto (fun k ↦ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop (𝓝 (u y).toReal) := by
    have := (hρlim y hyΩ).mono_right nhdsWithin_le_nhds
    rw [← EReal.coe_toReal (hu.ne_top y hyΩ) hy] at this
    exact EReal.tendsto_coe.1 this
  obtain ⟨M, hM⟩ := hu.exists_eventually_contDiffAt_convolution_and_le hloc hΩ hρ hρle
  -- The Poisson integrals of the mollifications converge to that of `u`.
  have hP := hu.tendsto_ballPoissonIntegral_of_le hn0 Ω.isOpen hfin hΩ (l := atTop)
    (w := fun k ↦ ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal)
    (hM.mono fun k hk ↦ ContinuousOn.domRestrict (fun y hy ↦
      (hk y (sphere_subset_closedBall hy)).1.continuousAt.continuousWithinAt)
        |>.aestronglyMeasurable)
    (hM.mono fun k hk y hy ↦ (hk y (sphere_subset_closedBall hy)).2.1)
    (hM.mono fun k hk y hy ↦ (hk y (sphere_subset_closedBall hy)).2.2)
    fun y hy ↦ hconv (hΩ (sphere_subset_closedBall hy))
  -- Along a subsequence, the Green potentials of the mollified measures converge a.e. to that of
  -- `ν`.
  obtain ⟨ns, hns, hG⟩ :=
    exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution hloc huν hΩ
      (.of_forall fun k ↦ (hρ k).1) (.of_forall fun k ↦ (hρ k).2.2.1)
      (.of_forall fun k ↦ (hρ k).2.2.2.1) hρs
  filter_upwards [hG, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbot] with x hxG hx hxb
  have hxΩ : x ∈ Ω := hΩ (ball_subset_closedBall hx)
  have hux := hxb hxΩ
  -- By Green's representation of the mollifications, their Green potentials at `x` also converge
  -- to `P[u](x) - u(x)`.
  have hG' : Tendsto (fun k ↦ ∫ y in ball 0 1, ballGreenKernel n x y *
      Δ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop
      (𝓝 (ballPoissonIntegral
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal) x - (u x).toReal)) := by
    refine ((hP x).sub (hconv hxΩ hux)).congr' ?_
    filter_upwards [hM] with k hk
    have := eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian hn hn0
      (fun y hy ↦ (hk y hy).1) hx
    linarith
  rw [← EReal.coe_toReal (hu.ne_top x hxΩ) hux, EReal.coe_eq_coe_iff,
    ← tendsto_nhds_unique (hG'.comp hns.tendsto_atTop) hxG]
  ring

end TauCeti
