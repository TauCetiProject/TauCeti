/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.GreenFunction.Representation.L1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Green potentials of mollified Riesz measures

Let `u` be locally integrable on an open set `Ω ⊆ ℝⁿ` containing the closed ball `closedBall c R`,
and suppose that its distributional Laplacian is a measure `ν` on `Ω`, finite on compact sets, as
for the Riesz measure of a subharmonic function. Mollifying `u` by smooth nonnegative kernels `ρ_ε`
of integral `1` with shrinking supports gives smooth functions `ρ_ε ⋆ u`, whose Laplacians converge
to `ν` against continuous functions with compact support in `Ω`
(`TauCeti.tendsto_integral_laplacian_convolution_smul`). The kernels may be normalized bumps or
radial kernels; the latter mollify a subharmonic function from above.

This file shows that the Green potentials on the ball `B = B(c, R)` converge too. With
`G_{c,R} = TauCeti.rescaledBallGreenKernel n c R` the Dirichlet Green kernel of `B`, the functions
`x ↦ ∫_B G_{c,R}(x, y) Δ(ρ_ε ⋆ u)(y) dy` converge in `L¹(B)` to the Green potential
`x ↦ ∫_B G_{c,R}(x, y) dν(y)` of `ν` on `B`, and almost everywhere along a subsequence
(`TauCeti.exists_seq_tendsto_ae_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution`).
The convergence in `L¹(B)` is the theorem
`TauCeti.tendsto_setIntegral_abs_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution_sub`
below.

The pairing is with the `L¹(B)`-valued function `y ↦ 1_B(y) G_{c,R}(y, ·)`
(`TauCeti.rescaledBallGreenKernelL1`), which is continuous with compact support. So the vague
convergence of the mollified measures gives convergence of the `L¹(B)`-valued integrals
(`TauCeti.tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1`), and these
integrals are the Green potentials (`TauCeti.coeFn_integral_smul_rescaledBallGreenKernelL1`,
`TauCeti.coeFn_integral_rescaledBallGreenKernelL1_subtype`, both in
`TauCeti.Analysis.PDE.GreenFunction.Representation.L1`). This is the limit that passes Green's
representation `ρ_ε ⋆ u = P_{c,R}[ρ_ε ⋆ u] - ∫_B G_{c,R}(·, y) Δ(ρ_ε ⋆ u)(y) dy` of the
mollifications to the Riesz representation of a subharmonic function on the ball. The statements
are also given for the unit ball, with `TauCeti.ballGreenKernel n` and `TauCeti.ballGreenKernelL1`.
As in `TauCeti.ballGreenKernel`, dimension two is degenerate: that kernel vanishes identically
there, and the Green kernel of the disk is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1`: convergence of
  the Green potentials as elements of `L¹(B)`.
* The theorem
`TauCeti.tendsto_setIntegral_abs_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution_sub`
  states the convergence in `L¹(B)` for the Green potentials as functions.
* `TauCeti.exists_seq_tendsto_ae_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution`:
  along a subsequence, the Green potentials converge almost everywhere in `B`.
* `TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`,
  `TauCeti.tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub`,
  `TauCeti.exists_seq_tendsto_ae_setIntegral_ballGreenKernel_mul_laplacian_convolution`: the same
  for the unit ball.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open ContinuousLinearMap Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution ContDiff Distributions ENNReal

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {ν : Measure Ω}
  [IsFiniteMeasureOnCompacts ν]
  {ι : Type*} {l : Filter ι} {ρ : ι → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The mollified Riesz measures converge against the Green kernel of `B(c, R)` in `L¹`.** Let `u`
be locally integrable on an open `Ω` containing the closed ball `closedBall c R`, with
distributional Laplacian a measure `ν` on `Ω` that is finite on compact sets. If `ρ i` are smooth
nonnegative kernels of integral `1` whose supports shrink to `0`, then the `L¹(B(c, R))`-valued
integrals `∫ Δ(ρ i ⋆ u)(y) 1_{B(c, R)}(y) G_{c,R}(y, ·) dy` converge to
`∫ 1_{B(c, R)}(y) G_{c,R}(y, ·) dν(y)`. -/
theorem tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω)
    (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i => ∫ y, Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y • rescaledBallGreenKernelL1 n c R y)
      l (𝓝 (∫ t, rescaledBallGreenKernelL1 n c R t ∂ν)) :=
  tendsto_integral_laplacian_convolution_smul hu huν (continuous_rescaledBallGreenKernelL1 n c R)
    (hasCompactSupport_rescaledBallGreenKernelL1 n c R)
    ((tsupport_rescaledBallGreenKernelL1_subset n c R).trans hΩ) hρd hρ0 hρ1 hρs

/-- **The Green potentials of the mollified Riesz measures converge in `L¹(B(c, R))`.** Let `u` be
locally integrable on an open `Ω` containing the closed ball `closedBall c R`, with distributional
Laplacian a measure `ν` on `Ω` that is finite on compact sets. If `ρ i` are smooth nonnegative
kernels of integral `1` whose supports shrink to `0`, then the Green potentials
`x ↦ ∫_{B(c, R)} G_{c,R}(x, y) Δ(ρ i ⋆ u)(y) dy` converge in `L¹(B(c, R))` to the Green potential
`x ↦ ∫_{B(c, R)} G_{c,R}(x, y) dν(y)` of `ν` on `B(c, R)`. -/
theorem tendsto_setIntegral_abs_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution_sub
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω)
    (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i => ∫ x in ball c R, |(∫ y in ball c R, rescaledBallGreenKernel n c R x y *
        Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y) -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
          rescaledBallGreenKernel n c R x t ∂ν|)
      l (𝓝 0) := by
  -- The `L¹(B(c, R))` distance of the `L¹`-valued integrals, which tends to `0`.
  have h := tendsto_iff_dist_tendsto_zero.1
    (tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1 hu huν hΩ hρd hρ0 hρ1
      hρs)
  refine h.congr' ?_
  -- Once the Laplacians are continuous on the closed ball, these integrals are the Green
  -- potentials.
  filter_upwards [eventually_continuousOn_laplacian_convolution Ω.isOpen hu
    (isCompact_closedBall c R) hΩ (hρd.mono fun i hi ↦ hi.of_le (by simp)) hρs] with i hi
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_integral_smul_rescaledBallGreenKernelL1
      ((hi.integrableOn_compact (μ := volume) (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall),
    coeFn_integral_rescaledBallGreenKernelL1_subtype (ν := ν) hΩ] with x h₁ h₂
  rw [h₁, h₂, Real.dist_eq]
  simp_rw [rescaledBallGreenKernel_comm c R _ x]

/-- **The Green potentials of the mollified Riesz measures converge almost everywhere in
`B(c, R)` along a subsequence.** Let `u` be locally integrable on an open `Ω` containing the closed
ball `closedBall c R`, with distributional Laplacian a measure `ν` on `Ω` that is finite on compact
sets. If `ρ k` are smooth nonnegative kernels of integral `1` whose supports shrink to `0`, then
along some subsequence the Green potentials `x ↦ ∫_{B(c, R)} G_{c,R}(x, y) Δ(ρ k ⋆ u)(y) dy`
converge at almost every point of `B(c, R)` to the Green potential
`x ↦ ∫_{B(c, R)} G_{c,R}(x, y) dν(y)` of `ν` on `B(c, R)`. -/
theorem exists_seq_tendsto_ae_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution
    {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω)
    (hρd : ∀ᶠ k in atTop, ContDiff ℝ ∞ (ρ k)) (hρ0 : ∀ᶠ k in atTop, ∀ x, 0 ≤ ρ k x)
    (hρ1 : ∀ᶠ k in atTop, ∫ x, ρ k x = 1)
    (hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂volume.restrict (ball c R),
      Tendsto (fun j => ∫ y in ball c R, rescaledBallGreenKernel n c R x y *
          Δ (ρ (ns j) ⋆[lsmul ℝ ℝ, volume] u) y) atTop
        (𝓝 (∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
          rescaledBallGreenKernel n c R x t ∂ν)) := by
  -- Convergence in `L¹(B(c, R))` gives almost everywhere convergence along a subsequence.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1 hu huν hΩ hρd hρ0 hρ1
      hρs)).exists_seq_tendsto_ae
  -- Once the Laplacians are continuous on the closed ball, the `L¹(B(c, R))`-valued integrals are
  -- the Green potentials.
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_continuousOn_laplacian_convolution Ω.isOpen hu
    (isCompact_closedBall c R) hΩ (hρd.mono fun k hk ↦ hk.of_le (by simp)) hρs)
  have hid : ∀ᵐ x ∂volume.restrict (ball c R), ∀ k, K ≤ k →
      (∫ y, Δ (ρ k ⋆[lsmul ℝ ℝ, volume] u) y • rescaledBallGreenKernelL1 n c R y) x =
        ∫ y in ball c R, rescaledBallGreenKernel n c R x y *
          Δ (ρ k ⋆[lsmul ℝ ℝ, volume] u) y := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : K ≤ k
    · filter_upwards [coeFn_integral_smul_rescaledBallGreenKernelL1
        (((hK k hk).integrableOn_compact (μ := volume) (isCompact_closedBall c R)).mono_set
          ball_subset_closedBall)] with x hx _
      simp_rw [hx, rescaledBallGreenKernel_comm c R _ x]
    · exact .of_forall fun x h ↦ absurd h hk
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hid, coeFn_integral_rescaledBallGreenKernelL1_subtype (ν := ν) hΩ]
    with x hx hxk hxG
  rw [← hxG]
  refine hx.congr' ?_
  filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop K)] with j hj
  exact hxk _ hj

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
      (𝓝 (∫ t, ballGreenKernelL1 n t ∂ν)) := by
  simpa only [ballGreenKernelL1_eq] using
    tendsto_integral_laplacian_convolution_smul_rescaledBallGreenKernelL1 hu huν hΩ hρd hρ0 hρ1 hρs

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
  simpa only [rescaledBallGreenKernel_zero_one] using
    tendsto_setIntegral_abs_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution_sub hu
      huν hΩ hρd hρ0 hρ1 hρs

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
          ballGreenKernel n x t ∂ν)) := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    exists_seq_tendsto_ae_setIntegral_rescaledBallGreenKernel_mul_laplacian_convolution hu huν hΩ
      hρd hρ0 hρ1 hρs

end TauCeti
