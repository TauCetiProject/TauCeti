/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Mollification
public import TauCeti.Analysis.PDE.GreenFunction.Representation.PlanarL1
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Laplacian
import TauCeti.Analysis.PDE.GreenFunction.Representation.Disk
import TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The Riesz representation of a subharmonic function on the unit ball

Let `u : ℝⁿ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on an open set `Ω` containing the
closed unit ball, finite somewhere on each connected component of `Ω`, and let `ν` be its Riesz
measure: the measure on `Ω` with `∫ Δφ u = ∫ φ dν` for every test function `φ` on `Ω`. For
`n ≠ 0` this file proves that almost everywhere in the unit ball `B`,
`u(x) = P[u](x) - ∫_B G(x, t) dν(t)`,
where `P[u]` is the Poisson integral of the restriction of `u` to the unit sphere
(`TauCeti.ballPoissonIntegral`) and `G` is the Dirichlet Green kernel of `B`. In particular `u` is
finite almost everywhere in `B`.

* For `n ≠ 2` the kernel is `G = TauCeti.ballGreenKernel n`
  (`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`).
* In dimension two `TauCeti.ballGreenKernel` vanishes identically, and the kernel is the
  logarithmic Green kernel of the unit disk, `G(x, t) = TauCeti.planarGreenKernel (e x) (e t)` in
  the coordinates of a linear isometry `e : ℝ² ≃ ℂ`
  (`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel`).

The proof passes to the limit in Green's representation formula
`uₖ(x) = P[uₖ](x) - ∫_B G(x, y) Δuₖ(y) dy` for the smooth radial mollifications `uₖ = ρₖ ⋆ u`
(`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian`, and
`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel_mul_laplacian` in the plane).
Radial kernels mollify a subharmonic function from above and converge to it at every point
(`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`). So `uₖ(x)`
tends to `u(x)` everywhere in `B`, and on the sphere `u ≤ uₖ ≤ sup u` gives the domination under
which the Poisson integrals converge
(`TauCeti.ESubharmonicOn.tendsto_ballPoissonIntegral_of_le`), since `u` is integrable on the sphere
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere`). The Green potentials of the measures
`Δuₖ` converge in `L¹(B)` to that of `ν`, hence almost everywhere along a subsequence
(`TauCeti.exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution`, and
`TauCeti.exists_seq_tendsto_ae_setIntegral_planarGreenKernel_mul_laplacian_convolution` in the
plane). The argument does not depend on the kernel beyond these two facts, and both theorems are
instances of it.

## Main declarations

* `TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`: the Riesz
  representation of a subharmonic function on the unit ball, almost everywhere, for `n ≠ 0, 2`.
* `TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel`: the same
  on the unit disk of `ℝ²`.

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
`C²` near the closed unit ball, lie above `u` there and are bounded above uniformly in `k`. -/
private theorem ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le
    (hu : ESubharmonicOn u Ω) (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω) {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρd : ∀ k, ContDiff ℝ ∞ (ρ k)) (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρ1 : ∀ k, ∫ y, ρ k y = 1)
    (hρs : ∀ k : ℕ, Function.support (ρ k) ⊆ ball 0 (1 / (k + 1)))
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
  refine ⟨((hρd k).of_le (by simp)).contDiffAt_convolution_left_of_locallyIntegrableOn (n := 2)
    ((hρs k).trans ball_subset_closedBall) Ω.isOpen hloc (hyδ.trans hδΩ),
    hρle k y (hyδ.trans hδΩ), ?_⟩
  -- Where the mollification exists it averages values of `(u ·).toReal ≤ max c 0`; elsewhere it
  -- is `0`.
  by_cases hex : ConvolutionExistsAt (ρ k) (fun y ↦ (u y).toReal) y (lsmul ℝ ℝ)
  · refine convolution_lsmul_le_of_forall_le (hρs k) (hρ0 k) (hρ1 k) hex fun z hz ↦ ?_
    have hzK := hyδ (ball_subset_closedBall hz)
    by_cases hz' : u z = ⊥
    · simp [hz']
    have := hc z hzK
    rw [← EReal.coe_toReal (hu.ne_top z (hδΩ hzK)) hz', EReal.coe_le_coe_iff] at this
    exact this.trans (le_max_left _ _)
  · rw [convolution_def, integral_undef hex]
    exact le_max_right _ _

omit [IsFiniteMeasureOnCompacts ν] in
/-- The common skeleton of the Riesz representation on the unit ball: if a kernel `G` gives
Green's representation `v(x) = P[v](x) - ∫_B G(x, y) Δv(y) dy` of functions of class `C²` near the
closed ball, and the Green potentials of the mollified Riesz measures of `u` converge almost
everywhere along a subsequence, then `u(x) = P[u](x) - ∫_B G(x, t) dν(t)` almost everywhere. -/
private theorem ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_of_forall (hn0 : n ≠ 0)
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hrep : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 v x) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        v x = ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ v y) x -
          ∫ y in ball 0 1, G x y * Δ v y)
    (hG : ∀ ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ k, ContDiff ℝ ∞ (ρ k)) →
      (∀ k x, 0 ≤ ρ k x) → (∀ k, ∫ x, ρ k x = 1) →
      Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂volume.restrict (ball 0 1),
        Tendsto (fun j ↦ ∫ y in ball 0 1, G x y *
            Δ (ρ (ns j) ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) y) atTop
          (𝓝 (∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1, G x t ∂ν))) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      u x = ((ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1, G x t ∂ν : ℝ) : EReal) := by
  -- The real part of `u` is locally integrable, and `u ≠ ⊥` almost everywhere.
  have hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω := hu.locallyIntegrableOn Ω.isOpen
  have hbot : ∀ᵐ y, y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) → u y ≠ ⊥ :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hu.ae_ne_bot Ω.isOpen hfin)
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
  obtain ⟨M, hM⟩ := hu.exists_eventually_contDiffAt_convolution_and_le hloc hΩ hρd hρ0 hρ1 hρb hρle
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
  obtain ⟨ns, hns, hGlim⟩ := hG ρ hρd hρ0 hρ1 hρs
  filter_upwards [hGlim, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbot]
    with x hxG hx hxb
  have hxΩ : x ∈ Ω := hΩ (ball_subset_closedBall hx)
  have hux := hxb hxΩ
  -- By Green's representation of the mollifications, their Green potentials at `x` also converge
  -- to `P[u](x) - u(x)`.
  have hG' : Tendsto (fun k ↦ ∫ y in ball 0 1, G x y *
      Δ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop
      (𝓝 (ballPoissonIntegral
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal) x - (u x).toReal)) := by
    refine ((hP x).sub (hconv hxΩ hux)).congr' ?_
    filter_upwards [hM] with k hk
    have := hrep _ (fun y hy ↦ (hk y hy).1) x hx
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
          EReal) :=
  hu.ae_eq_ballPoissonIntegral_sub_of_forall hn0 hfin hΩ (ballGreenKernel n)
    (fun _ hv _ hx ↦
      eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian hn hn0 hv hx)
    fun _ hρd hρ0 hρ1 hρs ↦
      exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution
        (hu.locallyIntegrableOn Ω.isOpen) huν hΩ (.of_forall hρd) (.of_forall hρ0)
        (.of_forall hρ1) hρs

/-- **The Riesz representation on the unit disk, almost everywhere.** Let `e : ℝ² ≃ ℂ` be a
linear isometry, and let `u` be subharmonic on an open `Ω ⊆ ℝ²` containing the closed unit disk
`closedBall 0 1`, in the sense of functions with values in `[-∞, ∞)`, and finite somewhere on each
connected component of `Ω`. Let `ν` be a measure on `Ω`, finite on compact sets, representing the
distributional Laplacian of `u` on `Ω`. Then for almost every `x` in the unit disk `B`,
`u x = P[u](x) - ∫_B G(x, t) dν(t)`, with `P[u]` the Poisson integral of the values of `u` on the
unit circle and `G(x, t) = TauCeti.planarGreenKernel (e x) (e t)` the Green kernel of `B`. -/
theorem ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EReal} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      u x = ((ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' ball 0 1,
          planarGreenKernel (e x) (e t) ∂ν : ℝ) : EReal) :=
  hu.ae_eq_ballPoissonIntegral_sub_of_forall two_ne_zero hfin hΩ
    (fun x t ↦ planarGreenKernel (e x) (e t))
    (fun _ hv _ hx ↦ eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel_mul_laplacian e hv hx)
    fun _ hρd hρ0 hρ1 hρs ↦
      exists_seq_tendsto_ae_setIntegral_planarGreenKernel_mul_laplacian_convolution e
        (hu.locallyIntegrableOn Ω.isOpen) huν hΩ (.of_forall hρd) (.of_forall hρ0)
        (.of_forall hρ1) hρs

end TauCeti
