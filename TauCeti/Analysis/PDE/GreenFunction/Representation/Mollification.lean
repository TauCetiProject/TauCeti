/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.GreenFunction.Representation.L1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Bochner.L1

/-!
# Green potentials of mollified Riesz measures

Let `u` be locally integrable on an open set `Ω ⊆ ℝⁿ` containing the closed unit ball, and
suppose that its distributional Laplacian is a measure `ν` on `Ω`, finite on compact sets, as for
the Riesz measure of a subharmonic function. Mollifying `u` by smooth nonnegative kernels `ρ_ε` of
integral `1` with shrinking supports gives smooth functions `ρ_ε ⋆ u`, whose Laplacians converge to
`ν` against continuous functions with compact support in `Ω`
(`TauCeti.tendsto_integral_laplacian_convolution_smul`). The kernels may be normalized bumps or
radial kernels; the latter mollify a subharmonic function from above.

This file shows that the Green potentials on the unit ball `B` converge too. With
`G = TauCeti.ballGreenKernel n` the Dirichlet Green kernel of `B`, the functions
`x ↦ ∫_B G(x, y) Δ(ρ_ε ⋆ u)(y) dy` converge in `L¹(B)` to the Green potential
`x ↦ ∫_B G(x, y) dν(y)` of `ν` on `B`
(`TauCeti.tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub`).

The pairing is with the `L¹(B)`-valued function `y ↦ 1_B(y) G(y, ·)`
(`TauCeti.ballGreenKernelL1`), which is continuous with compact support. So the vague convergence of
the mollified measures gives convergence of the `L¹(B)`-valued integrals
(`TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`), and these
integrals are the Green potentials (`TauCeti.coeFn_integral_smul_ballGreenKernelL1`,
`TauCeti.coeFn_integral_ballGreenKernelL1_subtype`, both in
`TauCeti.Analysis.PDE.GreenFunction.Representation.L1`). This is the
limit that passes Green's representation `ρ_ε ⋆ u = P[ρ_ε ⋆ u] - ∫_B G(·, y) Δ(ρ_ε ⋆ u)(y) dy` of
the mollifications to the Riesz representation of a subharmonic function on the ball. As in
`TauCeti.ballGreenKernel`, dimension two is degenerate: that kernel vanishes identically there,
and the Green kernel of the disk is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`: convergence of
  the Green potentials as elements of `L¹(B)`.
* `TauCeti.tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub`:
  the same convergence for the Green potentials as functions.
* `TauCeti.exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution`: along a
  subsequence, the Green potentials converge almost everywhere in `B`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open ContinuousLinearMap Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution ContDiff Distributions ENNReal

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
  {ι : Type*} {l : Filter ι} {ρ : ι → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The mollified Riesz measures converge against the Green kernel in `L¹`.** Let `u` be locally
integrable on an open `Ω` containing the closed unit ball, with distributional Laplacian a measure
`ν` on `Ω` that is finite on compact sets. If `ρ i` are smooth nonnegative kernels of integral `1`
whose supports shrink to `0`, then the `L¹(B)`-valued integrals `∫ Δ(ρ i ⋆ u)(y) 1_B(y) G(y, ·) dy`
converge to `∫ 1_B(y) G(y, ·) dν(y)`. -/
theorem tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i => ∫ y, Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y • ballGreenKernelL1 n y) l
      (𝓝 (∫ t, ballGreenKernelL1 n t ∂ν)) :=
  tendsto_integral_laplacian_convolution_smul hu huν (continuous_ballGreenKernelL1 n)
    (hasCompactSupport_ballGreenKernelL1 n) ((tsupport_ballGreenKernelL1_subset n).trans hΩ) hρd
    hρ0 hρ1 hρs

/-- Once the supports of the kernels `ρ i` are small, the `L¹(B)`-valued integrals
`∫ Δ(ρ i ⋆ u)(y) 1_B(y) G(y, ·) dy` are the Green potentials `x ↦ ∫_B G(x, y) Δ(ρ i ⋆ u)(y) dy`,
almost everywhere on `B`. -/
private theorem eventually_coeFn_integral_laplacian_convolution_smul_ballGreenKernelL1
    (hu : LocallyIntegrableOn u Ω) (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i))
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    ∀ᶠ i in l, ⇑(∫ y, Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y • ballGreenKernelL1 n y)
      =ᵐ[volume.restrict (ball 0 1)] fun x ↦
        ∫ y in ball 0 1, ballGreenKernel n x y * Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y := by
  -- The Laplacian of the mollification is eventually continuous on the closed ball, so it is
  -- integrable on the ball.
  filter_upwards [eventually_continuousOn_laplacian_convolution Ω.isOpen hu
    (isCompact_closedBall 0 1) hΩ (hρd.mono fun i hi ↦ hi.of_le (by simp)) hρs] with i hi
  exact coeFn_integral_smul_ballGreenKernelL1
    ((hi.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall)

/-- **The Green potentials of the mollified Riesz measures converge in `L¹`.** Let `u` be locally
integrable on an open `Ω` containing the closed unit ball, with distributional Laplacian a measure
`ν` on `Ω` that is finite on compact sets. If `ρ i` are smooth nonnegative kernels of integral `1`
whose supports shrink to `0`, then the Green potentials `x ↦ ∫_B G(x, y) Δ(ρ i ⋆ u)(y) dy` converge
in `L¹(B)` to the Green potential `x ↦ ∫_B G(x, y) dν(y)` of `ν` on `B`. -/
theorem tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i => ∫ x in ball 0 1, |(∫ y in ball 0 1, ballGreenKernel n x y *
        Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y) -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1, ballGreenKernel n x t ∂ν|)
      l (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using tendsto_integral_norm_sub_of_tendsto_L1
    (tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1 hu huν hΩ hρd hρ0 hρ1 hρs)
    (eventually_coeFn_integral_laplacian_convolution_smul_ballGreenKernelL1 hu hΩ hρd hρs)
    (coeFn_integral_ballGreenKernelL1_subtype hΩ)

/-- **The Green potentials of the mollified Riesz measures converge almost everywhere along a
subsequence.** Let `u` be locally integrable on an open `Ω` containing the closed unit ball, with
distributional Laplacian a measure `ν` on `Ω` that is finite on compact sets. If `ρ k` are smooth
nonnegative kernels of integral `1` whose supports shrink to `0`, then along some subsequence the
Green potentials `x ↦ ∫_B G(x, y) Δ(ρ k ⋆ u)(y) dy` converge at almost every point of `B` to the
Green potential `x ↦ ∫_B G(x, y) dν(y)` of `ν` on `B`. -/
theorem exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution
    {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρd : ∀ᶠ k in atTop, ContDiff ℝ ∞ (ρ k)) (hρ0 : ∀ᶠ k in atTop, ∀ x, 0 ≤ ρ k x)
    (hρ1 : ∀ᶠ k in atTop, ∫ x, ρ k x = 1)
    (hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂volume.restrict (ball 0 1),
      Tendsto (fun j => ∫ y in ball 0 1, ballGreenKernel n x y *
          Δ (ρ (ns j) ⋆[lsmul ℝ ℝ, volume] u) y) atTop
        (𝓝 (∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1,
          ballGreenKernel n x t ∂ν)) :=
  -- Convergence in `L¹(B)` gives almost everywhere convergence along a subsequence.
  ((tendstoInMeasure_of_tendsto_Lp
    (tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1 hu huν hΩ hρd hρ0 hρ1
      hρs)).congr'
    (eventually_coeFn_integral_laplacian_convolution_smul_ballGreenKernelL1 hu hΩ hρd hρs)
    (coeFn_integral_ballGreenKernelL1_subtype hΩ)).exists_seq_tendsto_ae

end TauCeti
