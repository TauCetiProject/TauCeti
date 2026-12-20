/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Laplacian
import TauCeti.Analysis.PDE.GreenFunction.Representation.Mollification
import TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic

/-!
# The Riesz representation of a subharmonic function on the unit ball

Let `B` be the unit ball of `ℝⁿ`, `n = 1` or `n ≥ 3`, with sphere `S`, Green kernel
`G = TauCeti.ballGreenKernel n` and Poisson integral `P = TauCeti.ballPoissonIntegral`. Let
`u : ℝⁿ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on an open set `Ω` containing the
closed ball, finite somewhere on each connected component of `Ω`, and let `ν` be its Riesz
measure: the measure on `Ω`, finite on compact sets, that represents the distributional Laplacian
of `u`, `∫ Δφ • u = ∫ φ dν` for every test function `φ` on `Ω`. Then

`u(x) = P[u|_S](x) - ∫_B G(x, y) dν(y)` for almost every `x ∈ B`

(`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`): `u` is
the Poisson integral of its boundary values minus the Green potential of its Riesz measure.

## The argument

The function `u` is locally integrable on `Ω`, finite almost everywhere there and integrable on
`S` (through `TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`). Its mollifications
`w_k = ρ_k ⋆ u` by smooth radial kernels `ρ_k` supported in `ball 0 (1 / (k + 1))` lie above `u`
and converge to it at every point of `Ω`
(`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`). Once the
kernels are small, `w_k` is smooth on a neighbourhood of the closed ball, so Green's
representation of `C²` functions applies to it on `B`:

`w_k(x) = P[w_k|_S](x) - ∫_B G(x, y) Δw_k(y) dy`

(`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian`). As `k → ∞`:

* the left side tends to `u(x)` at every `x ∈ B`;
* the Poisson integrals tend to `P[u|_S](x)` by dominated convergence on the sphere
  (`TauCeti.tendsto_ballPoissonIntegral_of_dominated`), since `u ≤ w_k ≤ M` near `S`, with `M` an
  upper bound of the upper semicontinuous `u` on a compact neighbourhood of `S`;
* the Green potentials converge to that of `ν` almost everywhere on `B` along a subsequence
  (`TauCeti.exists_strictMono_ae_tendsto_setIntegral_ballGreenKernel_mul_laplacian_convolution`).

The formula holds at almost every point. At every point it says that the superharmonic function
`P[u|_S] - u` equals the Green potential of `ν`, which needs that potential to be superharmonic.
Dimension two is degenerate here as in `TauCeti.ballGreenKernel`, which vanishes identically for
`n = 2`; the Green kernel of the disc is `TauCeti.planarGreenKernelDisk`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22.
-/

public section

open ContinuousLinearMap Filter Laplacian Metric MeasureTheory Set Topology
open scoped Convolution Distributions

namespace TauCeti

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EReal} {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- A function upper semicontinuous on a nonempty compact set, and never `⊤` there, has real part
bounded above there by a nonnegative real number. -/
private theorem exists_nonneg_toReal_le {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hu : UpperSemicontinuousOn u K) (htop : ∀ y ∈ K, u y ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, (u y).toReal ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨z, hzK, hz⟩ := hu.exists_isMaxOn hne hK
  refine ⟨max (u z).toReal 0, le_max_right _ _, fun y hy ↦ ?_⟩
  rcases eq_or_ne (u y) ⊥ with hy' | hy'
  · simp [hy']
  exact (EReal.toReal_le_toReal (hz hy) hy' (htop z hzK)).trans (le_max_left _ _)

/-- Near the closed unit ball, the mollifications `ρ k ⋆ u` by kernels supported in
`ball 0 (1 / (k + 1))` are eventually `C²`, above `u` when they lie above `u` at the centre of
every closed ball of radius `1 / (k + 1)` in `Ω`, and below a constant `M`, since `u` is bounded
above on a compact neighbourhood of the closed ball in `Ω`. -/
private theorem ESubharmonicOn.exists_eventually_convolution_le (hu : ESubharmonicOn u Ω)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω) (hρc : ∀ k, ContDiff ℝ 2 (ρ k))
    (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρ1 : ∀ k, ∫ y, ρ k y = 1)
    (hρs : ∀ k : ℕ, Function.support (ρ k) ⊆ ball 0 (1 / (k + 1)))
    (hρle : ∀ (k : ℕ) x, closedBall x (1 / (k + 1)) ⊆ Ω →
      u x ≤ ((ρ k ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) x : EReal)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) y ∧
      u y ≤ ((ρ k ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) y : EReal) ∧
      (ρ k ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) y ≤ M := by
  -- A compact neighbourhood `L` of the closed ball in `Ω`, on which `u ≤ M`.
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    |>.exists_cthickening_subset_open Ω.isOpen hΩ
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_toReal_le (isCompact_closedBall _ 1).cthickening
    (hu.upperSemicontinuousOn.mono hδΩ) fun y hy ↦ hu.ne_top y (hδΩ hy)
  refine ⟨M, hM0, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
    with k hk y hy
  have hball : closedBall y (1 / (k + 1)) ⊆ cthickening δ (closedBall 0 1) :=
    (closedBall_subset_closedBall hk.le).trans (closedBall_subset_cthickening hy δ)
  refine ⟨contDiffAt_convolution_left_of_locallyIntegrableOn (hρc k) (hρs k) Ω.isOpen hloc
    (hball.trans hδΩ), hρle k y (hball.trans hδΩ), ?_⟩
  by_cases hex : ConvolutionExistsAt (ρ k) (fun y ↦ (u y).toReal) y (lsmul ℝ ℝ)
  · exact convolution_lsmul_le_of_forall_le (hρs k) (hρ0 k) (hρ1 k) hex
      fun z hz ↦ hM z (hball (ball_subset_closedBall hz))
  · rw [convolution_def, integral_undef hex]
    exact hM0

/-- **The Poisson integrals of the mollifications converge.** Under the hypotheses of
`ESubharmonicOn.exists_eventually_convolution_le`, if `u` is finite somewhere on each connected
component of `Ω` and almost everywhere on `Ω`, and the mollifications `ρ k ⋆ u` converge to `u` on
the closed ball, then along any sequence of indices tending to infinity their Poisson integrals
converge to that of `u` at every point. Indeed `u` is finite almost everywhere on the unit sphere,
with integrable real part there, and the mollifications are dominated on the sphere by `|u| + M`. -/
private theorem ESubharmonicOn.tendsto_ballPoissonIntegral_convolution (hn0 : n ≠ 0)
    (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin n))) x, u y ≠ ⊥)
    (hbot : ∀ᵐ y, y ∈ Ω → u y ≠ ⊥) (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω)
    (hρc : ∀ k, ContDiff ℝ 2 (ρ k)) (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρ1 : ∀ k, ∫ y, ρ k y = 1)
    (hρs : ∀ k : ℕ, Function.support (ρ k) ⊆ ball 0 (1 / (k + 1)))
    (hρle : ∀ (k : ℕ) x, closedBall x (1 / (k + 1)) ⊆ Ω →
      u x ≤ ((ρ k ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) x : EReal))
    (hρlim : ∀ x ∈ Ω, Tendsto (fun k ↦
      ((ρ k ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) x : EReal)) atTop (𝓝 (u x)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (ρ (φ k) ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) y) x) atTop
      (𝓝 (ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
        x)) := by
  -- `-u` is superharmonic and finite at some point of `B`, so `u` is finite almost everywhere on
  -- the unit sphere, with integrable real part there.
  have hs := hu.isSuperharmonicOn_neg hfin
  obtain ⟨x₀, hx₀, hx₀u⟩ : ∃ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-u) x₀ ≠ ⊤ := by
    have : (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos _ _ one_pos).ne'
    obtain ⟨y, hy, hy'⟩ := ((ae_restrict_mem (μ := volume)
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1))).and
      (ae_restrict_of_ae hbot)).exists
    exact ⟨y, hy, by simpa [EReal.neg_eq_top_iff] using hy' (hΩ (ball_subset_closedBall hy))⟩
  have hvint : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
      volume.toSphere := by
    convert (hs.integrable_toReal_sphere hn0 hΩ hx₀ hx₀u).neg using 1
    funext y
    simp
  have hvS : ∀ᵐ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere, u y ≠ ⊥ := by
    filter_upwards [hs.ae_ne_top_sphere hn0 hΩ hx₀ hx₀u] with y hy
    simpa [EReal.neg_eq_top_iff] using hy
  obtain ⟨M, hM0, hM⟩ := hu.exists_eventually_convolution_le hΩ hloc hρc hρ0 hρ1 hρs hρle
  have hMφ := hφ.eventually hM
  refine tendsto_ballPoissonIntegral_of_dominated (bound := fun y ↦ |(u y).toReal| + M) ?_ ?_
    (hvint.abs.add (integrable_const M)) ?_ x
  · filter_upwards [hMφ] with k hk
    exact (continuous_iff_continuousAt.2 fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (hk y (sphere_subset_closedBall y.property)).1.continuousAt.comp
        continuous_subtypeVal.continuousAt).aestronglyMeasurable
  · filter_upwards [hMφ] with k hk
    filter_upwards [hvS] with y hy
    obtain ⟨-, hlow, hup⟩ := hk y (sphere_subset_closedBall y.property)
    rw [← EReal.coe_toReal (hu.ne_top _ (hΩ (sphere_subset_closedBall y.property))) hy,
      EReal.coe_le_coe_iff] at hlow
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (u y).toReal, abs_nonneg (u y).toReal]
  · filter_upwards [hvS] with y hy
    refine EReal.tendsto_coe.1 ?_
    rw [EReal.coe_toReal (hu.ne_top _ (hΩ (sphere_subset_closedBall y.property))) hy]
    exact (hρlim y (hΩ (sphere_subset_closedBall y.property))).comp hφ

/-- **The Riesz representation on the unit ball, almost everywhere.** Let `u` be subharmonic, in
the sense of functions with values in `[-∞, ∞)`, on an open set `Ω ⊆ ℝⁿ` containing the closed
unit ball, `n = 1` or `n ≥ 3`, and finite somewhere on each connected component of `Ω`. Let `ν`
be a measure on `Ω`, finite on compact sets, representing the distributional Laplacian of `u`:
`∫ Δφ • u = ∫ φ dν` for every test function `φ` on `Ω`. Then at almost every point `x` of the
open unit ball `B`, `u x` is the Poisson integral of the values of `u` on the unit sphere minus the
Green potential `∫_B G(x, y) dν(y)` of `ν`. -/
theorem ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel (hn : n ≠ 2)
    (hn0 : n ≠ 0) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin n))) x, u y ≠ ⊥)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν) :
    ∀ᵐ x, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      u x = ((ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
        x - ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1,
          ballGreenKernel n x t ∂ν : ℝ) : EReal) := by
  -- `-u` is superharmonic, so `u` is locally integrable and finite almost everywhere on `Ω`.
  have hs := hu.isSuperharmonicOn_neg hfin
  have hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω := by
    convert (hs.locallyIntegrableOn Ω.isOpen).neg using 1
    funext y
    simp
  have hbot : ∀ᵐ y, y ∈ Ω → u y ≠ ⊥ := by
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).1 ?_
    filter_upwards [hs.ae_ne_top Ω.isOpen] with y hy
    simpa [EReal.neg_eq_top_iff] using hy
  -- Smooth radial mollifications `ρ k ⋆ u` lie above `u` and converge to it on `Ω`.
  obtain ⟨ρ, hρ, hρle, hρlim⟩ :=
    hu.exists_contDiff_radial_tendsto_convolution_lsmul_toReal Ω.isOpen hbot hloc
  have hρc (k : ℕ) : ContDiff ℝ 2 (ρ k) := (hρ k).1.of_le (by simp)
  have hρ0 (k : ℕ) := (hρ k).2.2.1
  have hρ1 (k : ℕ) := (hρ k).2.2.2.1
  have hρsupp (k : ℕ) := (hρ k).2.2.2.2
  have hρlim' (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) := (hρlim x hx).mono_right
    nhdsWithin_le_nhds
  have hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets := by
    refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with k hk
    rw [hρsupp k]
    exact (ball_subset_ball hk.le).trans hεt
  obtain ⟨M, -, hM⟩ := hu.exists_eventually_convolution_le hΩ hloc hρc hρ0 hρ1
    (fun k ↦ (hρsupp k).subset) hρle
  -- Along a subsequence, the Green potentials converge almost everywhere on `B`.
  obtain ⟨φ, hφ, hG⟩ :=
    exists_strictMono_ae_tendsto_setIntegral_ballGreenKernel_mul_laplacian_convolution hloc huν hΩ
      (.of_forall fun k ↦ (hρ k).1) (.of_forall hρ0) (.of_forall hρ1) hρs
  -- Green's representation of the smooth mollifications passes to the limit.
  filter_upwards [hG] with x hxG hx
  refine tendsto_nhds_unique ((hρlim' x (hΩ (ball_subset_closedBall hx))).comp hφ.tendsto_atTop)
    (EReal.tendsto_coe.2 ?_)
  refine (((hu.tendsto_ballPoissonIntegral_convolution hn0 hfin hbot hΩ hloc hρc
    hρ0 hρ1 (fun k ↦ (hρsupp k).subset) hρle hρlim'
    hφ.tendsto_atTop x).sub (hxG hx))).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hM] with k hk
  exact (eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian hn hn0
    (fun y hy ↦ (hk y hy).1) hx).symm

end TauCeti
