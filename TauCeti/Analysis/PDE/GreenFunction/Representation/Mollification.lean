/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.GreenFunction.Representation.L1

/-!
# Green potentials of mollified Riesz measures

Let `u` be locally integrable on an open set `Ω ⊆ ℝⁿ` containing the closed unit ball, and
suppose that its distributional Laplacian is a measure `ν` on `Ω`, finite on compact sets, as for
the Riesz measure of a subharmonic function. Mollifying `u` by smooth nonnegative kernels `ρ_ε` of
integral `1` with shrinking supports gives smooth functions `ρ_ε ⋆ u`, whose Laplacians converge to
`ν` against continuous functions with compact support in `Ω`
(`TauCeti.tendsto_integral_laplacian_convolution_smul`). The kernels may be normalized bumps, or
the radial kernels that the comparison of mollifications of a subharmonic function with its sphere
means requires.

This file shows that the Green potentials on the unit ball `B` converge too. With
`G = TauCeti.ballGreenKernel n` the Dirichlet Green kernel of `B`, the functions
`x ↦ ∫_B G(x, y) Δ(ρ_ε ⋆ u)(y) dy` converge in `L¹(B)` to the Green potential
`x ↦ ∫_B G(x, y) dν(y)` of `ν` on `B`
(`TauCeti.tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub`).

The pairing is with the `L¹(B)`-valued function `y ↦ 1_B(y) G(y, ·)`
(`TauCeti.ballGreenKernelL1`), which is continuous with compact support. So the vague convergence of
the mollified measures gives convergence of the `L¹(B)`-valued integrals
(`TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`), and these
integrals are the Green potentials (`TauCeti.coeFn_integral_smul_ballGreenKernelL1`). Convergence
in `L¹(B)` gives convergence almost everywhere along a subsequence
(`TauCeti.exists_strictMono_ae_tendsto_setIntegral_ballGreenKernel_mul_laplacian_convolution`).
This is the limit that passes Green's representation
`ρ_ε ⋆ u = P[ρ_ε ⋆ u] - ∫_B G(·, y) Δ(ρ_ε ⋆ u)(y) dy` of the mollifications to the Riesz
representation of a subharmonic function on the ball
(`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`). As in
`TauCeti.ballGreenKernel`, dimension two is degenerate: that kernel vanishes identically there,
and the Green kernel of the disk is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1`: convergence of
  the Green potentials as elements of `L¹(B)`.
* `TauCeti.tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub`:
  the same convergence for the Green potentials as functions.
* `TauCeti.exists_strictMono_ae_tendsto_setIntegral_ballGreenKernel_mul_laplacian_convolution`:
  convergence almost everywhere on `B` along a subsequence.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open ContinuousLinearMap Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution Distributions ENNReal

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
  {ι : Type*} {l : Filter ι} {ρ : ι → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The mollified Riesz measures converge against the Green kernel in `L¹`.** Let `u` be locally
integrable on an open `Ω` containing the closed unit ball, with distributional Laplacian a measure
`ν` on `Ω` that is finite on compact sets. If the kernels `ρ i` are eventually smooth, nonnegative
and of integral `1`, and their supports shrink to `0`, then the `L¹(B)`-valued integrals
`∫ Δ(ρ i ⋆ u)(y) 1_B(y) G(y, ·) dy` converge to `∫ 1_B(y) G(y, ·) dν(y)`. -/
theorem tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρc : ∀ᶠ i in l, ContDiff ℝ (⊤ : ℕ∞) (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i => ∫ y, Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y •
      ballGreenKernelL1 n y) l (𝓝 (∫ t, ballGreenKernelL1 n t ∂ν)) :=
  tendsto_integral_laplacian_convolution_smul hu huν (continuous_ballGreenKernelL1 n)
    (hasCompactSupport_ballGreenKernelL1 n) ((tsupport_ballGreenKernelL1_subset n).trans hΩ)
    hρc hρ0 hρ1 hρs

/-- Once the kernels are small, the `L¹(B)`-valued integrals of
`TauCeti.tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1` are represented by the
Green potentials of the mollified Riesz measures, and their limit by the Green potential of `ν`. -/
private theorem eventually_coeFn_integral_ballGreenKernelL1_ae_eq
    (hu : LocallyIntegrableOn u Ω) (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρc : ∀ᶠ i in l, ContDiff ℝ (⊤ : ℕ∞) (ρ i))
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    (∀ᶠ i in l, ⇑(∫ y, Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y • ballGreenKernelL1 n y) =ᵐ[volume.restrict
      (ball 0 1)] fun x ↦ ∫ y in ball 0 1, ballGreenKernel n x y *
        Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y) ∧
    ⇑(∫ t, ballGreenKernelL1 n t ∂ν) =ᵐ[volume.restrict (ball 0 1)]
      fun x ↦ ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1,
        ballGreenKernel n x t ∂ν := by
  -- The limit is the `L¹(B)`-valued integral against the image of `ν` in `ℝⁿ`, an s-finite
  -- measure since the open set `Ω` is σ-compact.
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have hval : AEMeasurable ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ν :=
    measurable_subtypeVal.aemeasurable
  have hmap : ∫ t, ballGreenKernelL1 n t ∂ν = ∫ x, ballGreenKernelL1 n x ∂(ν.map (↑)) :=
    (integral_map hval (continuous_ballGreenKernelL1 n).aestronglyMeasurable).symm
  have hK : IsCompact (((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' closedBall 0 1) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hΩ hx⟩, rfl⟩]
    exact isCompact_closedBall 0 1
  have hfin : ν.map (↑) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball]
    exact ((measure_mono (preimage_mono ball_subset_closedBall)).trans_lt
      hK.measure_lt_top).ne
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_continuousOn_laplacian_convolution Ω.isOpen hu
      (isCompact_closedBall 0 1) hΩ (hρc.mono fun i hi ↦ hi.of_le (by simp)) hρs] with i hi
    exact coeFn_integral_smul_ballGreenKernelL1
      ((hi.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)
  · rw [hmap]
    filter_upwards [coeFn_integral_ballGreenKernelL1 hfin] with x hx
    rw [hx, setIntegral_map measurableSet_ball
      (measurable_ballGreenKernel n).of_uncurry_left.aestronglyMeasurable hval]

/-- **The Green potentials of the mollified Riesz measures converge in `L¹`.** Let `u` be locally
integrable on an open `Ω` containing the closed unit ball, with distributional Laplacian a measure
`ν` on `Ω` that is finite on compact sets. If the kernels `ρ i` are eventually smooth, nonnegative
and of integral `1`, and their supports shrink to `0`, then the Green potentials
`x ↦ ∫_B G(x, y) Δ(ρ i ⋆ u)(y) dy` converge in `L¹(B)` to the Green potential
`x ↦ ∫_B G(x, y) dν(y)` of `ν` on `B`. -/
theorem tendsto_setIntegral_abs_setIntegral_ballGreenKernel_mul_laplacian_convolution_sub
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρc : ∀ᶠ i in l, ContDiff ℝ (⊤ : ℕ∞) (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i => ∫ x in ball 0 1, |(∫ y in ball 0 1, ballGreenKernel n x y *
        Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y) -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1, ballGreenKernel n x t ∂ν|)
      l (𝓝 0) := by
  have h := tendsto_iff_dist_tendsto_zero.1
    (tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1 hu huν hΩ hρc hρ0 hρ1 hρs)
  obtain ⟨hρae, hνae⟩ := eventually_coeFn_integral_ballGreenKernelL1_ae_eq (ν := ν) hu hΩ hρc hρs
  refine h.congr' ?_
  filter_upwards [hρae] with i hi
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [hi, hνae] with x h₁ h₂
  rw [h₁, h₂, Real.dist_eq]

/-- **The Green potentials of the mollified Riesz measures converge almost everywhere along a
subsequence.** Let `u` be locally integrable on an open `Ω` containing the closed unit ball, with
distributional Laplacian a measure `ν` on `Ω` that is finite on compact sets. If the kernels `ρ k`
of a sequence are eventually smooth, nonnegative and of integral `1`, and their supports shrink to
`0`, then along a subsequence the Green potentials `∫_B G(x, y) Δ(ρ k ⋆ u)(y) dy` converge to the
Green potential `∫_B G(x, y) dν(y)` of `ν` at almost every `x ∈ B`. -/
theorem exists_strictMono_ae_tendsto_setIntegral_ballGreenKernel_mul_laplacian_convolution
    {ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u x =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω)
    (hρc : ∀ᶠ k in atTop, ContDiff ℝ (⊤ : ℕ∞) (ρ k)) (hρ0 : ∀ᶠ k in atTop, ∀ x, 0 ≤ ρ k x)
    (hρ1 : ∀ᶠ k in atTop, ∫ x, ρ k x = 1)
    (hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Tendsto (fun k ↦ ∫ y in ball 0 1, ballGreenKernel n x y *
        Δ (ρ (φ k) ⋆[lsmul ℝ ℝ, volume] u) y) atTop
        (𝓝 (∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1,
          ballGreenKernel n x t ∂ν)) := by
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_integral_laplacian_convolution_smul_ballGreenKernelL1 hu huν hΩ hρc hρ0 hρ1
      hρs)).exists_seq_tendsto_ae
  obtain ⟨hρae, hνae⟩ := eventually_coeFn_integral_ballGreenKernelL1_ae_eq (ν := ν) hu hΩ hρc hρs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hρae
  have hall := ae_all_iff.2 fun k : ℕ ↦ hN (N + k) (Nat.le_add_right N k)
  refine ⟨φ, hφ, (ae_restrict_iff' measurableSet_ball).1 ?_⟩
  filter_upwards [hlim, hall, hνae] with x hx hρx hνx
  rw [← hνx]
  refine hx.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, hρx m]

end TauCeti
