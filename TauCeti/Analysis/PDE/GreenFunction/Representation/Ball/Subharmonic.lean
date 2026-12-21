/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Mollification
public import TauCeti.Analysis.PDE.GreenFunction.Representation.PlanarL1
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RadialMollification
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Laplacian
import TauCeti.Analysis.PDE.GreenFunction.Representation.Disk
import TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic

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
a disk is `TauCeti.planarGreenKernelDisk`; the Riesz representation on a disc of `ℂ` is
`TauCeti.ESubharmonicOn.ae_eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk`. On the
unit disk `B` of `ℝ²`, with the Poisson integral `TauCeti.ballPoissonIntegral`, the kernel is
`G(x, t) = TauCeti.planarGreenKernel (e x) (e t)` in the coordinates of a linear isometry
`e : ℝ² ≃ ℂ` (`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel`).
The argument above depends on the kernel only through Green's representation of the
mollifications (`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel_mul_laplacian`
in the plane) and the almost everywhere convergence of their Green potentials
(`TauCeti.exists_seq_tendsto_ae_setIntegral_planarGreenKernel_mul_laplacian_convolution`), so both
theorems are instances of it.

## Main declarations

* `ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`: the
  Riesz representation of a subharmonic function on a ball `B(c, R)`, almost everywhere.
* `TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`: the case of
  the unit ball.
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

omit [IsFiniteMeasureOnCompacts ν] in
/-- The common skeleton of the Riesz representation on a ball `B = B(c, R)`: if a kernel `G` gives
Green's representation `v(x) = P_{c,R}[v](x) - ∫_B G(x, y) Δv(y) dy` of functions of class `C²`
near the closed ball, and the Green potentials of the mollified Riesz measures of `u` converge
almost everywhere along a subsequence, then `u(x) = P_{c,R}[u](x) - ∫_B G(x, t) dν(t)` almost
everywhere. -/
private theorem ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_of_forall
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hΩ : closedBall c R ⊆ Ω)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hrep : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x ∈ closedBall c R, ContDiffAt ℝ 2 v x) →
      ∀ x ∈ ball c R, v x = rescaledBallPoissonIntegral c R v x - ∫ y in ball c R, G x y * Δ v y)
    (hG : ∀ ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ k, ContDiff ℝ ∞ (ρ k)) →
      (∀ k x, 0 ≤ ρ k x) → (∀ k, ∫ x, ρ k x = 1) →
      Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂volume.restrict (ball c R),
        Tendsto (fun j ↦ ∫ y in ball c R, G x y *
            Δ (ρ (ns j) ⋆[lsmul ℝ ℝ, volume] fun y ↦ (u y).toReal) y) atTop
          (𝓝 (∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R, G x t ∂ν))) :
    ∀ᵐ x ∂volume.restrict (ball c R),
      u x = ((rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R, G x t ∂ν : ℝ) : EReal) := by
  -- For `R ≤ 0` the ball is empty.
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- Smooth kernels `ρ k` mollify `u` from above near the closed ball, and the mollifications
  -- converge to `u`.
  obtain ⟨-, hbot, ρ, hρd, hρ0, hρ1, hρs, hlim, M, hM⟩ :=
    hu.exists_mollification hfin hR.le hΩ
  have hconv {y : EuclideanSpace ℝ (Fin n)} (hyΩ : y ∈ Ω) (hy : u y ≠ ⊥) :
      Tendsto (fun k ↦ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop (𝓝 (u y).toReal) := by
    simpa [Function.comp_def] using (EReal.tendsto_toReal (hu.ne_top y hyΩ) hy).comp (hlim y hyΩ)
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
  obtain ⟨ns, hns, hGlim⟩ := hG ρ hρd hρ0 hρ1 hρs
  filter_upwards [hGlim, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbot] with x hxG hx hxb
  have hxΩ : x ∈ Ω := hΩ (ball_subset_closedBall hx)
  have hux := hxb hxΩ
  -- By Green's representation of the mollifications, their Green potentials at `x` also converge
  -- to `P_{c,R}[u](x) - u(x)`.
  have hG' : Tendsto (fun k ↦ ∫ y in ball c R, G x y *
      Δ (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y) atTop
      (𝓝 (rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x - (u x).toReal)) := by
    refine ((hP x).sub (hconv hxΩ hux)).congr' ?_
    filter_upwards [hM] with k hk
    have := hrep _ (fun y hy ↦ (hk y hy).1) x hx
    linarith
  rw [← EReal.coe_toReal (hu.ne_top x hxΩ) hux, EReal.coe_eq_coe_iff,
    ← tendsto_nhds_unique (hG'.comp hns.tendsto_atTop) hxG]
  ring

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
          rescaledBallGreenKernel n c R x t ∂ν : ℝ) : EReal) :=
  hu.ae_eq_rescaledBallPoissonIntegral_sub_of_forall hfin hΩ (rescaledBallGreenKernel n c R)
    (fun _ hv _ hx ↦
      eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_mul_laplacian hn hn0
        hv hx)
    fun _ hρd hρ0 hρ1 hρs ↦
      exists_seq_tendsto_ae_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution
        (hu.locallyIntegrableOn Ω.isOpen) huν hΩ (.of_forall hρd) (.of_forall hρ0)
        (.of_forall hρ1) hρs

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
          planarGreenKernel (e x) (e t) ∂ν : ℝ) : EReal) := by
  simpa only [rescaledBallPoissonIntegral_zero_one] using
    hu.ae_eq_rescaledBallPoissonIntegral_sub_of_forall hfin hΩ
      (fun x t ↦ planarGreenKernel (e x) (e t))
      (fun _ hv _ hx ↦ by
        simpa only [rescaledBallPoissonIntegral_zero_one] using
          eq_ballPoissonIntegral_sub_setIntegral_planarGreenKernel_mul_laplacian e hv hx)
      fun _ hρd hρ0 hρ1 hρs ↦
        exists_seq_tendsto_ae_setIntegral_planarGreenKernel_mul_laplacian_convolution e
          (hu.locallyIntegrableOn Ω.isOpen) huν hΩ (.of_forall hρd) (.of_forall hρ0)
          (.of_forall hρ1) hρs

end TauCeti
