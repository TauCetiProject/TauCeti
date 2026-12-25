/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Rescaled
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Disk
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.CompactSupport
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Sobolev
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# The Green potential of a ball through the Poisson integral of a trace

Let `B = B(c, R)` be a ball of `ℝⁿ`, `Φ = TauCeti.newtonianKernel n` the Newtonian kernel and
`G = TauCeti.rescaledBallGreenKernel n c R` the Green kernel of `B`. The Green potential of `f` is
the Newtonian potential `Φ ⋆ f` corrected by the harmonic function in `B` whose boundary values are
those of `Φ ⋆ f` on the sphere `S = ∂B`. This file writes that correction as the Poisson integral
`P = TauCeti.rescaledBallPoissonIntegral c R` of the boundary values, so that

`∫_B G(x, y) f(y) dy = (Φ ⋆ f)(x) - P[(Φ ⋆ f)|_S](x)`.

The kernel `TauCeti.newtonianKernel 2` is degenerate, and in the plane the statements are made with
the logarithmic kernel `Φ ∘ e`, `Φ = TauCeti.planarNewtonianKernel`, `Φ(z) = -(2π)⁻¹ log ‖z‖`, read
in the coordinates of a linear isometry `e : ℝ² ≃ ℂ`, and the Green kernel
`G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` of the disk. For `c = 0` and `R = 1`
the kernels and the Poisson integral are `TauCeti.ballGreenKernel`, `TauCeti.planarGreenKernel` and
`TauCeti.ballPoissonIntegral` (`TauCeti.rescaledBallGreenKernel_zero_one`,
`TauCeti.planarGreenKernelDisk_zero_one`, `TauCeti.rescaledBallPoissonIntegral_zero_one`).

* **Continuous data.** For `f` continuous with `tsupport f ⊆ B`, the potential `Φ ⋆ f` is
  continuous, and the identity holds at every point of `B`
  (`TauCeti.integral_rescaledBallGreenKernel_mul_eq_sub_rescaledBallPoissonIntegral`, and for the
  disk `TauCeti.integral_planarGreenKernelDisk_mul_eq_sub_rescaledBallPoissonIntegral`). The
  harmonic correction of `TauCeti.integral_rescaledBallGreenKernel_mul_eq_sub` (for the disk, of
  `TauCeti.integral_planarGreenKernelDisk_mul_eq_sub`) is continuous on the closed ball with
  boundary values `Φ ⋆ f`, so it is the Poisson integral of these values
  (`TauCeti.eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd`).
* **Integrable data.** For `f` integrable on `B` the Newtonian potential of `f`, extended by zero
  off `B`, need not be continuous, and its boundary values are its Sobolev trace: `Φ ⋆ f` lies in
  `W^{1,1}(B)` (`TauCeti.exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution`, and for the
  disk `TauCeti.exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution`), and the
  trace `T : W^{1,1}(B) → L¹(S)` of the Lipschitz domain `B`
  (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) gives an integrable function on the sphere. The
  identity holds for almost every `x ∈ B`, with `T(Φ ⋆ f)` in place of `(Φ ⋆ f)|_S`
  (`TauCeti.ae_setIntegral_rescaledBallGreenKernel_mul_eq_sub_rescaledBallPoissonIntegral`, and for
  the disk `TauCeti.ae_setIntegral_planarGreenKernelDisk_mul_eq_sub_rescaledBallPoissonIntegral`).
  The Poisson integral parametrizes `S` by `θ ↦ c + R • θ`, `θ` in the unit sphere, which carries
  the surface measure of the unit sphere to a multiple of normalized Hausdorff measure on `S`
  (`TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map`), the measure of the trace.
* **Weak solutions.** For `f ∈ L²(B)`, the weak solution `u ∈ H¹₀(B)` of `-Δu = f` is the Green
  potential of `f`
  (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_rescaledBallGreenKernel_mul` for
  `n = 1` or `n ≥ 3`, and for the disk
  `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_planarGreenKernelDisk_mul`), hence
  `u = Φ ⋆ f - P[T(Φ ⋆ f)]` almost everywhere in `B`
  (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_sub_rescaledBallPoissonIntegral`, and for the
  disk its counterpart in the same namespace,
  `value_ae_eq_planarNewtonianKernel_comp_convolution_sub_rescaledBallPoissonIntegral`).
  So the Green representation holds on every ball in every positive dimension.

## The argument for integrable data

The argument is the same for both kernels, and is carried out once for a locally integrable kernel
`K` with locally integrable weak derivative and a Green kernel dominated by `|K(x - y)| + C` on `B`.
Test functions `φₖ` on `B` converge to `f` in `L¹(B)`
(`TestFunction.exists_seq_tendsto_eLpNorm_sub`), and the identity holds for each `φₖ` at every
point. On `B` the potential only sees the kernel on a bounded set, so by Young's inequality
(`MeasureTheory.LocallyIntegrable.exists_eLpNorm_convolution_restrict_ball_le`)
`φ ↦ K ⋆ φ` and `φ ↦ DK ⋆ φ` are bounded from `L¹(B)` to `L¹(B)`, and the Green operator is
bounded on `L¹(B)` (`MeasureTheory.LocallyIntegrable.exists_eLpNorm_setIntegral_mul_le_of_abs_le`).
So `K ⋆ φₖ → K ⋆ f` in `W^{1,1}(B)`, their traces converge in `L¹(S)`, and the Poisson integrals
converge at every point of `B`
(`TauCeti.tendsto_rescaledBallPoissonIntegral_of_tendsto_lintegral`). The other two terms converge
in `L¹(B)`, hence almost everywhere along a subsequence.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4 (Green's function and the
  corrector) and Section 5.5 (traces).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Sections 2.4 and 2.5.
-/

public section

namespace TauCeti

open Bornology InnerProductSpace MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped Convolution ContDiff ENNReal Distributions

variable {n : ℕ}

/-! ### Continuous data -/

/-- **The Green potential through the Poisson integral, for continuous data.** For `n ≠ 0` and
`f` continuous with `tsupport f` inside the ball `B = B(c, R)` of `ℝⁿ`, at every `x ∈ B`

`∫ G(x, y) f(y) dy = (Φ ⋆ f)(x) - P_{c,R}[Φ ⋆ f](x)`,

where `Φ` is the Newtonian kernel and `P_{c,R}` the Poisson integral of `B`: the Green potential is
the Newtonian potential minus the harmonic extension of its values on the sphere. -/
theorem integral_rescaledBallGreenKernel_mul_eq_sub_rescaledBallPoissonIntegral (hn : n ≠ 0)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c R) :
    ∫ y, rescaledBallGreenKernel n c R x y * f y =
      (newtonianKernel n ⋆ f) x - rescaledBallPoissonIntegral c R (newtonianKernel n ⋆ f) x := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hP := eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd hn
    (continuousOn_integral_rescaledBallGreenCorrector_mul hf hsupp)
    (harmonicOnNhd_integral_rescaledBallGreenCorrector_mul hf hsupp) hx
  beta_reduce at hP
  rw [integral_rescaledBallGreenKernel_mul_eq_sub hf hsupp (mem_ball_iff_norm.1 hx).le, hP,
    rescaledBallPoissonIntegral_congr hR.le fun y hy ↦
      integral_rescaledBallGreenCorrector_mul_eq_convolution hR (mem_sphere_iff_norm.1 hy)]

/-- **The Green potential of a disk through the Poisson integral, for continuous data.** Let
`e : ℝ² ≃ ℂ` be a linear isometry and
`G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` the Green kernel of the disk
`B = B(c, R)` of `ℝ²`. For `f` continuous with `tsupport f` inside `B`, at every `x ∈ B`

`∫ G(x, y) f(y) dy = ((Φ ∘ e) ⋆ f)(x) - P_{c,R}[(Φ ∘ e) ⋆ f](x)`,

where `Φ(z) = -(2π)⁻¹ log ‖z‖` is the logarithmic kernel and `P_{c,R}` the Poisson integral of
`B`. -/
theorem integral_planarGreenKernelDisk_mul_eq_sub_rescaledBallPoissonIntegral
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (hsupp : tsupport f ⊆ ball c R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball c R) :
    ∫ y, planarGreenKernelDisk (e c) R (e x) (e y) * f y =
      ((planarNewtonianKernel ∘ e) ⋆ f) x -
        rescaledBallPoissonIntegral c R ((planarNewtonianKernel ∘ e) ⋆ f) x := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hP := eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd two_ne_zero
    (continuousOn_integral_planarGreenCorrectorDisk_mul e hf hsupp)
    (harmonicOnNhd_integral_planarGreenCorrectorDisk_mul e hf hsupp) hx
  beta_reduce at hP
  rw [integral_planarGreenKernelDisk_mul_eq_sub e hR.ne' hf hsupp (mem_ball_iff_norm.1 hx).le, hP,
    rescaledBallPoissonIntegral_congr hR.le fun y hy ↦
      integral_planarGreenCorrectorDisk_mul_eq_convolution e hR.ne' (subset_closure.trans hsupp)
        (mem_sphere_iff_norm.1 hy)]

/-! ### Integrable data -/

section Integrable

variable {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {K' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ}
  {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}

/-- A function vanishing off a ball has compact support. -/
private theorem hasCompactSupport_of_forall_notMem_ball {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : ∀ y ∉ ball c R, g y = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall c R)
    fun y hy ↦ hg y fun h ↦ hy (ball_subset_closedBall h)

/-- The difference of two functions vanishing off a ball vanishes off the ball. -/
private theorem forall_notMem_ball_sub_eq_zero {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hs₁ : ∀ y ∉ ball c R, g₁ y = 0) (hs₂ : ∀ y ∉ ball c R, g₂ y = 0) :
    ∀ y ∉ ball c R, (g₁ - g₂) y = 0 :=
  fun y hy ↦ by simp [hs₁ y hy, hs₂ y hy]

/-- **Local Young's inequality on a ball of any centre.** Convolution with a locally integrable
kernel `k` is bounded from `L¹(B(c, R))`, extended by zero, to `L¹(B(c, R))`. -/
private theorem exists_eLpNorm_convolution_restrict_ball_le {F E' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : EuclideanSpace ℝ (Fin (n + 1)) → F} (hk : LocallyIntegrable k) (L : F →L[ℝ] ℝ →L[ℝ] E')
    (c : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, AEStronglyMeasurable g →
      (∀ y ∉ ball c R, g y = 0) →
      eLpNorm (k ⋆[L] g) 1 (volume.restrict (ball c R)) ≤
        C * eLpNorm g 1 (volume.restrict (ball c R)) := by
  -- Compare with the ball about the origin of radius `‖c‖ + R`.
  have hsub : ball c R ⊆ ball 0 (‖c‖ + R) :=
    ball_subset_ball' (by rw [dist_zero_right, add_comm])
  obtain ⟨C, hC, hCle⟩ := hk.exists_eLpNorm_convolution_restrict_ball_le L (‖c‖ + R) (‖c‖ + R)
    le_rfl
  refine ⟨C, hC, fun {g} hg hgs ↦ ?_⟩
  have hgsupp : Function.support g ⊆ ball c R := fun y hy ↦ by_contra fun h ↦ hy (hgs y h)
  calc eLpNorm (k ⋆[L] g) 1 (volume.restrict (ball c R))
      ≤ eLpNorm (k ⋆[L] g) 1 (volume.restrict (ball 0 (‖c‖ + R))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    _ ≤ C * eLpNorm g 1 (volume.restrict (ball 0 (‖c‖ + R))) :=
        hCle hg fun y hy ↦ hgs y fun h ↦ hy (hsub h)
    _ = C * eLpNorm g 1 (volume.restrict (ball c R)) := by
        rw [eLpNorm_restrict_eq_of_support_subset hg (hgsupp.trans hsub),
          eLpNorm_restrict_eq_of_support_subset hg hgsupp]

/-- **The potential of a weakly differentiable kernel is bounded from `L¹(B)` to `W^{1,1}(B)`.**
Let `K` be locally integrable with locally integrable weak derivative `K'`. There is a finite `C`
such that every `v ∈ W^{1,1}(B)` whose value is the potential `K ⋆ g` of an integrable `g` vanishing
off `B` has `‖v‖ ≤ C ‖g‖_{L¹(B)}`. -/
private theorem exists_enorm_le_of_value_ae_eq_convolution (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable K')
    (hibp : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ v t, ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, Integrable g → (∀ y ∉ ball c R, g y = 0) →
      ∀ v : W1p volume Omega 1,
        W1p.value v =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] K ⋆ g →
        ‖v‖ₑ ≤ C * eLpNorm g 1 (volume.restrict (ball c R)) := by
  obtain ⟨C₀, hC₀, hC₀le⟩ := exists_eLpNorm_convolution_restrict_ball_le hK
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) c R
  obtain ⟨C₁, hC₁, hC₁le⟩ := exists_eLpNorm_convolution_restrict_ball_le hK'
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).flip c R
  refine ⟨C₀ + C₁, ENNReal.add_ne_top.2 ⟨hC₀, hC₁⟩, fun {g} hg hgs v hv ↦ ?_⟩
  have hgc : HasCompactSupport g := hasCompactSupport_of_forall_notMem_ball hgs
  -- The weak gradient of `v` is the potential of `g` for the derivative of the kernel.
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_w1p_value_gradient_ae_eq_convolution hK hK' hibp
    (memLp_one_iff_integrable.2 hg) hgc (U := Omega) (hΩ ▸ isBounded_ball)
  obtain rfl : v = v₀ := W1p.ext_value (Lp.ext (hv.trans hv₀.symm))
  refine (W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv₀ hv₀').trans ?_
  rw [hΩ, add_mul]
  exact add_le_add (hC₀le hg.aestronglyMeasurable hgs) (hC₁le hg.aestronglyMeasurable hgs)

/-- The measure of the trace on the frontier of `B(c, R)`, `0 < R`, is a nonzero finite multiple of
the image of the surface measure of the unit sphere under `θ ↦ c + R • θ`. -/
private theorem restrict_frontier_eq_smul_map_toSphere (hR : 0 < R)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R) :
    (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] : Measure _).restrict
        (frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      ENNReal.ofReal R ^ (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1) •
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.map
          fun θ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            c + R • (θ : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [hΩ, frontier_ball c hR.ne', euclideanHausdorffMeasure_restrict_sphere_eq_smul_map _ c hR,
    euclideanHausdorffMeasure_restrict_sphere,
    Measure.map_map (by fun_prop) measurable_subtypeVal]
  rfl

/-- The parametrization `θ ↦ c + R • θ` of a sphere is a measurable embedding. -/
private theorem measurableEmbedding_add_smul_coe_sphere (hR : 0 < R) :
    MeasurableEmbedding fun θ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      c + R • (θ : EuclideanSpace ℝ (Fin (n + 1))) :=
  ((Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft c)).measurableEmbedding.comp
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet)

/-- A property holds almost everywhere on the frontier of `B(c, R)` exactly when it holds almost
everywhere in the parameter `θ` of the sphere. -/
private theorem ae_restrict_frontier_iff (hR : 0 < R)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → Prop} :
    (∀ᵐ y ∂(μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] : Measure _).restrict
        (frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))), p y) ↔
      ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∂volume.toSphere,
        p (c + R • (θ : _)) := by
  rw [restrict_frontier_eq_smul_map_toSphere hR hΩ,
    Measure.ae_ennreal_smul_measure_eq (pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne'),
    (measurableEmbedding_add_smul_coe_sphere hR).ae_map_iff]

/-- A function is integrable on the frontier of `B(c, R)` exactly when it is integrable in the
parameter `θ` of the sphere. -/
private theorem integrable_restrict_frontier_iff (hR : 0 < R)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    Integrable g ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] : Measure _).restrict
        (frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) ↔
      Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ g (c + R • (θ : _)))
        volume.toSphere := by
  rw [restrict_frontier_eq_smul_map_toSphere hR hΩ,
    integrable_smul_measure (pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    (measurableEmbedding_add_smul_coe_sphere hR).integrable_map_iff]
  rfl

/-- **Poisson integrals of traces.** If `uₖ → u` in `W^{1,1}(B)`, then the Poisson integrals of
their traces converge at every point. -/
private theorem tendsto_rescaledBallPoissonIntegral_frontierTrace (hR : 0 < R)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {u : ℕ → W1p volume Omega 1} {u₀ : W1p volume Omega 1} (hu : Tendsto u atTop (𝓝 u₀))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Tendsto (fun k ↦ rescaledBallPoissonIntegral c R
        (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb (u k)) x) atTop
      (𝓝 (rescaledBallPoissonIntegral c R
        (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb u₀) x)) := by
  set T := W1p.frontierTraceOfIsLipschitzDomain (mu := volume) ENNReal.one_ne_top hL hb
  have hTi (v : W1p volume Omega 1) :
      Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ T v (c + R • (θ : _)))
        volume.toSphere :=
    (integrable_restrict_frontier_iff hR hΩ).1 (memLp_one_iff_integrable.1 (Lp.memLp (T v)))
  refine tendsto_rescaledBallPoissonIntegral_of_tendsto_lintegral (fun k ↦ hTi (u k)) (hTi u₀)
    ?_ x
  -- The `L¹` norms on the frontier are `a` times those in the parameter `θ`.
  set a := ENNReal.ofReal R ^ (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1)
  have ha₀ : a ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne'
  have ha : a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hlint (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
      ∫⁻ y in frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), g y
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] =
        a * ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (c + R • (θ : _))
          ∂volume.toSphere := by
    rw [restrict_frontier_eq_smul_map_toSphere hR hΩ, lintegral_smul_measure,
      (measurableEmbedding_add_smul_coe_sphere hR).lintegral_map, smul_eq_mul]
  have hlim := ENNReal.Tendsto.const_mul (a := a⁻¹)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((T.continuous.tendsto u₀).comp hu))
    (Or.inr (ENNReal.inv_ne_top.2 ha₀))
  rw [mul_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)),
    hlint, ← mul_assoc, ENNReal.inv_mul_cancel ha₀ ha, one_mul]
  simp only [Function.comp_apply, Pi.sub_apply]

/-- **The identity for continuous data, with the trace.** Let the Green kernel `G` represent the
Green potential of continuous data through the Poisson integral of the boundary values of `K ⋆ φ`.
For `φ` continuous with `tsupport φ` inside the ball `B` and `w ∈ W^{1,1}(B)` with value `K ⋆ φ`,
at every `x ∈ B` `∫_B G(x, y) φ(y) dy - (K ⋆ φ)(x) = -P[T w](x)`. -/
private theorem setIntegral_mul_sub_eq_neg_rescaledBallPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hK : LocallyIntegrable K)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous φ → tsupport φ ⊆ ball c R →
      ∀ x ∈ ball c R, ∫ y, G x y * φ y =
        (K ⋆ φ) x - rescaledBallPoissonIntegral c R (K ⋆ φ) x)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : Continuous φ) (hφB : tsupport φ ⊆ ball c R)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] K ⋆ φ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ ball c R) :
    (∫ y in ball c R, G x y * φ y) - (K ⋆ φ) x =
      -rescaledBallPoissonIntegral c R
        (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hc : Continuous (K ⋆ φ) :=
    (HasCompactSupport.of_tsupport_subset_ball hφB).continuous_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hK hφ
  have htr := (ae_restrict_frontier_iff hR hΩ).1
    (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn ENNReal.one_ne_top hL hb
      hc.continuousOn hw)
  have hP : rescaledBallPoissonIntegral c R (K ⋆ φ) x = rescaledBallPoissonIntegral c R
      (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x := by
    rw [rescaledBallPoissonIntegral_eq_integral hR, rescaledBallPoissonIntegral_eq_integral hR]
    refine integral_congr_ae (htr.mono fun θ hθ ↦ ?_)
    simp only [hθ]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφB h), mul_zero],
    hrep φ hφ hφB x hx, hP]
  ring

/-- **Potentials converge in `W^{1,1}(B)`.** Let `K` be locally integrable with locally integrable
weak derivative `K'`. If `hₖ → h` in `L¹(B)`, all of them integrable and vanishing off `B`, then the
elements of `W^{1,1}(B)` with values `K ⋆ hₖ` converge to the element with value `K ⋆ h`. -/
private theorem tendsto_of_value_ae_eq_convolution (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable K')
    (hibp : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ v t, ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    {h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hi : ∀ k, Integrable (h k)) (hi₀ : Integrable h₀)
    (hs : ∀ k, ∀ y ∉ ball c R, h k y = 0)
    (hs₀ : ∀ y ∉ ball c R, h₀ y = 0)
    (hlim : Tendsto (fun k ↦ eLpNorm (h k - h₀) 1 (volume.restrict (ball c R))) atTop (𝓝 0))
    {u : ℕ → W1p volume Omega 1} {u₀ : W1p volume Omega 1}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      K ⋆ h k)
    (hu₀ : W1p.value u₀ =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      K ⋆ h₀) :
    Tendsto u atTop (𝓝 u₀) := by
  obtain ⟨C, hC, hCle⟩ := exists_enorm_le_of_value_ae_eq_convolution hK hK' hibp hΩ
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hC)) (fun _ ↦ bot_le) fun k ↦ ?_
  rw [eDist_eq_eNorm_sub]
  refine hCle ((hi k).sub hi₀) (forall_notMem_ball_sub_eq_zero (hs k) hs₀) _ ?_
  filter_upwards [W1p.value_sub_ae (u k) u₀, hu k, hu₀,
    ae_restrict_of_ae ((hasCompactSupport_of_forall_notMem_ball (hs k)).ae_convolution_sub_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hasCompactSupport_of_forall_notMem_ball hs₀) hK (hi k)
      hi₀)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]

/-- **The Green potential minus the potential of `K` is continuous on `L¹(B)`.** Let `G` be a
kernel on `B` dominated by `|K(x - y)| + C`. If `hₖ → h` in `L¹(B)`, all of them integrable and
vanishing off `B`, then `x ↦ ∫_B G(x, y) hₖ(y) dy - (K ⋆ hₖ)(x)` converges in `L¹(B)` to the same
expression for `h`. -/
private theorem tendsto_eLpNorm_setIntegral_mul_sub_convolution (hK : LocallyIntegrable K)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hGm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))))
    {C : ℝ} (hG : ∀ x ∈ ball c R, ∀ y ∈ ball c R, x ≠ y →
      |G x y| ≤ |K (x - y)| + C)
    {h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hi : ∀ k, Integrable (h k)) (hi₀ : Integrable h₀)
    (hs : ∀ k, ∀ y ∉ ball c R, h k y = 0)
    (hs₀ : ∀ y ∉ ball c R, h₀ y = 0)
    (hlim : Tendsto (fun k ↦ eLpNorm (h k - h₀) 1 (volume.restrict (ball c R))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦
        ((∫ y in ball c R, G x y * h k y) - (K ⋆ h k) x) -
          ((∫ y in ball c R, G x y * h₀ y) - (K ⋆ h₀) x)) 1 (volume.restrict (ball c R)))
      atTop (𝓝 0) := by
  obtain ⟨CG, hCG, hGle⟩ :=
    hK.exists_eLpNorm_setIntegral_mul_le_of_abs_le measurableSet_ball isBounded_ball hGm hG
  obtain ⟨C₁, hC₁, hΦle⟩ := exists_eLpNorm_convolution_restrict_ball_le hK
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) c R
  have hIntB {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Integrable g) :
      ∀ᵐ x ∂volume.restrict (ball c R),
        Integrable (fun y ↦ G x y * g y) (volume.restrict (ball c R)) :=
    (hK.integrable_uncurry_mul_of_abs_le measurableSet_ball isBounded_ball hGm hG
      hg.integrableOn).prod_right_ae
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.add_ne_top.2 ⟨hCG, hC₁⟩)))
    (fun _ ↦ bot_le) fun k ↦ ?_
  -- By linearity, the difference is the same expression for `hₖ - h`.
  have hsub : (fun x ↦
      ((∫ y in ball c R, G x y * h k y) - (K ⋆ h k) x) -
        ((∫ y in ball c R, G x y * h₀ y) - (K ⋆ h₀) x)) =ᵐ[volume.restrict (ball c R)]
      (fun x ↦ ∫ y in ball c R, G x y * (h k - h₀) y) - (K ⋆ (h k - h₀)) := by
    filter_upwards [hIntB (hi k), hIntB hi₀,
      ae_restrict_of_ae ((hasCompactSupport_of_forall_notMem_ball (hs k)).ae_convolution_sub_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (hasCompactSupport_of_forall_notMem_ball hs₀) hK (hi k)
        hi₀)] with x h₁ h₂ h₃
    rw [Pi.sub_apply, h₃]
    simp only [Pi.sub_apply, mul_sub, integral_sub h₁ h₂]
    ring
  rw [eLpNorm_congr_ae hsub, add_mul]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hGle _ ((hi k).sub hi₀).1.restrict)
    (hΦle ((hi k).sub hi₀).1 (forall_notMem_ball_sub_eq_zero (hs k) hs₀)))

/-- **The Green potential through the Poisson integral of the trace, for any kernel.** Let `K` be
locally integrable with locally integrable weak derivative `K'`, and let `G` be a kernel on the ball
`B = B(c, R)` dominated by `|K(x - y)| + C` that represents the Green potential of continuous data
supported in `B` as `K ⋆ φ - P[(K ⋆ φ)|_S]`. Then for `f` integrable on `B` and `w ∈ W^{1,1}(B)`
with value `K ⋆ f`, extended by zero off `B`, for almost every `x ∈ B`
`∫_B G(x, y) f(y) dy = (K ⋆ f)(x) - P[T w](x)`. -/
private theorem ae_setIntegral_mul_eq_sub_rescaledBallPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable K')
    (hibp : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ v t, ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hGm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))))
    {C : ℝ} (hG : ∀ x ∈ ball c R, ∀ y ∈ ball c R, x ≠ y → |G x y| ≤ |K (x - y)| + C)
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous φ → tsupport φ ⊆ ball c R →
      ∀ x ∈ ball c R, ∫ y, G x y * φ y =
        (K ⋆ φ) x - rescaledBallPoissonIntegral c R (K ⋆ φ) x)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : IntegrableOn f (ball c R))
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      K ⋆ (ball c R).indicator f) :
    ∀ᵐ x ∂volume.restrict (ball c R),
      ∫ y in ball c R, G x y * f y =
        (K ⋆ (ball c R).indicator f) x -
          rescaledBallPoissonIntegral c R
            (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x := by
  -- Test functions `φₖ` on `B` converge to `f`, extended by zero, in `L¹(B)`.
  have hFi : Integrable ((ball c R).indicator f) := hf.integrable_indicator measurableSet_ball
  have hFs : ∀ y ∉ ball c R, (ball c R).indicator f y = 0 :=
    fun y hy ↦ indicator_of_notMem hy f
  obtain ⟨φ, hφ⟩ := TestFunction.exists_seq_tendsto_eLpNorm_sub (n := ⊤) (F := ℝ)
    (μ := volume) ENNReal.one_ne_top ((memLp_one_iff_integrable.2 hFi).restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  rw [hΩ] at hφ
  have hφB (k : ℕ) : tsupport (φ k) ⊆ ball c R := hΩ ▸ (φ k).tsupport_subset
  have hφi (k : ℕ) : Integrable (φ k) :=
    (φ k).continuous.integrable_of_hasCompactSupport (φ k).hasCompactSupport
  have hφs (k : ℕ) (y) (hy : y ∉ ball c R) : φ k y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφB k h)
  -- Their potentials converge in `W^{1,1}(B)`, so the Poisson integrals of their traces converge
  -- at every point.
  have hex (k : ℕ) := exists_w1p_value_gradient_ae_eq_convolution hK hK' hibp
    (memLp_one_iff_integrable.2 (hφi k)) (φ k).hasCompactSupport hb
  choose wφ hwφ _ using hex
  have hwlim := tendsto_of_value_ae_eq_convolution hK hK' hibp hΩ hφi hFi hφs hFs hφ hwφ hw
  -- The Green potentials and the potentials of `K` converge in `L¹(B)`, so almost everywhere along
  -- a subsequence.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_setIntegral_mul_sub_convolution hK hGm hG hφi hFi hφs hFs
      hφ)).exists_seq_tendsto_ae
  -- For the test functions the identity holds at every point; pass to the limit.
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx hxB
  have hlimP := ((tendsto_rescaledBallPoissonIntegral_frontierTrace (pos_of_mem_ball hxB) hΩ hL hb
    hwlim x).comp hns.tendsto_atTop).neg.congr fun j ↦
      (setIntegral_mul_sub_eq_neg_rescaledBallPoissonIntegral hΩ hL hb hK hrep
        (φ (ns j)).continuous (hφB (ns j)) (hwφ (ns j)) hxB).symm
  have heq := tendsto_nhds_unique hx hlimP
  have hfF : ∫ y in ball c R, G x y * f y = ∫ y in ball c R, G x y * (ball c R).indicator f y :=
    setIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [indicator_of_mem hy]
  rw [hfF]
  linarith

/-- **The Green potential through the Poisson integral of the trace.** Let the open set `Ω` be the
ball `B = B(c, R)` of `ℝⁿ⁺¹`, let `T : W^{1,1}(B) → L¹(∂B)` be its trace
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) and `P = TauCeti.rescaledBallPoissonIntegral c R`
its Poisson integral. For `f` integrable on `B`, let `w ∈ W^{1,1}(B)` be the Newtonian potential
`Φ ⋆ f` of `f` extended by zero off `B`, which exists by
`TauCeti.exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution`. Then for almost every
`x ∈ B`

`∫_B G(x, y) f(y) dy = (Φ ⋆ f)(x) - P[T w](x)`:

the Green potential is the Newtonian potential minus the Poisson integral of its trace. The
hypotheses `hL` and `hb` are those of the trace; the ball is bounded and, having `C^{2,α}`
boundary (`TauCeti.hasC2HolderBoundary_ball`), it is a Lipschitz domain
(`Set.HasLipschitzGraphBoundary.isLipschitzDomain`). -/
theorem ae_setIntegral_rescaledBallGreenKernel_mul_eq_sub_rescaledBallPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : IntegrableOn f (ball c R))
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ (ball c R).indicator f) :
    ∀ᵐ x ∂volume.restrict (ball c R),
      ∫ y in ball c R, rescaledBallGreenKernel (n + 1) c R x y * f y =
        (newtonianKernel (n + 1) ⋆ (ball c R).indicator f) x -
          rescaledBallPoissonIntegral c R
            (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x := by
  obtain ⟨C, hC⟩ := exists_abs_rescaledBallGreenKernel_le (n + 1) c R
  exact ae_setIntegral_mul_eq_sub_rescaledBallPoissonIntegral hΩ hL hb
    (locallyIntegrable_newtonianKernel (n + 1)) (locallyIntegrable_fderiv_newtonianKernel (n + 1))
    (fun _ hg hgc v t ↦ integral_fderiv_mul_newtonianKernel_sub (hg.of_le (by simp)) hgc v t)
    (measurable_rescaledBallGreenKernel (n + 1) c R).aestronglyMeasurable hC
    (fun φ hφ hφB x hx ↦
      integral_rescaledBallGreenKernel_mul_eq_sub_rescaledBallPoissonIntegral (by omega) hφ hφB hx)
    hf hw

/-- **The Green potential of a disk through the Poisson integral of the trace.** Let the open set
`Ω` be the disk `B = B(c, R)` of `ℝ²`, identified with the disk `B(e c, R)` of `ℂ` by a linear
isometry `e : ℝ² ≃ ℂ`, let `G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` be its
Green kernel, `T : W^{1,1}(B) → L¹(∂B)` its trace
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) and `P = TauCeti.rescaledBallPoissonIntegral c R`
its Poisson integral. For `f` integrable on `B`, let `w ∈ W^{1,1}(B)` be the Newtonian potential
`(Φ ∘ e) ⋆ f` of `f` extended by zero off `B`, with the logarithmic kernel
`Φ(z) = -(2π)⁻¹ log ‖z‖`, which exists by
`TauCeti.exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution`. Then for almost
every `x ∈ B`

`∫_B G(x, y) f(y) dy = ((Φ ∘ e) ⋆ f)(x) - P[T w](x)`:

the Green potential is the Newtonian potential minus the Poisson integral of its trace. -/
theorem ae_setIntegral_planarGreenKernelDisk_mul_eq_sub_rescaledBallPoissonIntegral
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f (ball c R))
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      (planarNewtonianKernel ∘ e) ⋆ (ball c R).indicator f) :
    ∀ᵐ x ∂volume.restrict (ball c R),
      ∫ y in ball c R, planarGreenKernelDisk (e c) R (e x) (e y) * f y =
        ((planarNewtonianKernel ∘ e) ⋆ (ball c R).indicator f) x -
          rescaledBallPoissonIntegral c R
            (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x :=
  ae_setIntegral_mul_eq_sub_rescaledBallPoissonIntegral (n := 1) hΩ hL hb
    (locallyIntegrable_planarNewtonianKernel_comp e)
    (locallyIntegrable_fderiv_planarNewtonianKernel_comp e)
    (fun _ hg hgc v t ↦
      integral_fderiv_mul_planarNewtonianKernel_comp_sub e (hg.of_le (by simp)) hgc v t)
    (measurable_planarGreenKernelDisk_comp e c R).aestronglyMeasurable
    (abs_planarGreenKernelDisk_comp_le e c R)
    (fun φ hφ hφB x hx ↦
      integral_planarGreenKernelDisk_mul_eq_sub_rescaledBallPoissonIntegral e hφ hφB hx)
    hf hw

end Integrable

/-! ### Weak solutions -/

namespace PDE

variable {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {c : EuclideanSpace ℝ (Fin (n + 1))}
  {R : ℝ}

/-- **The weak solution through the Poisson integral of the trace.** Let `n ≠ 1`, so that the
dimension `n + 1` is `1` or at least `3`, let the open set `Ω` be the ball `B = B(c, R)`, and let
`T : W^{1,1}(B) → L¹(∂B)` be its trace and `P = TauCeti.rescaledBallPoissonIntegral c R` its Poisson
integral. For `f ∈ L²(B)`, let `w ∈ W^{1,1}(B)` be the Newtonian potential `Φ ⋆ f` of `f` extended
by zero off `B`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in
`B`, `u = 0` on `∂B`, is

`u = Φ ⋆ f - P[T w]` almost everywhere in `B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_sub_rescaledBallPoissonIntegral (hn : n ≠ 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ (ball c R).indicator f) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ (newtonianKernel (n + 1) ⋆ (ball c R).indicator f) x -
          rescaledBallPoissonIntegral c R
            (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball c R) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  exact (hu.value_ae_eq_setIntegral_rescaledBallGreenKernel_mul hn hΩ).trans
    (ae_restrict_of_ae_restrict_of_subset hΩ.le
      (ae_setIntegral_rescaledBallGreenKernel_mul_eq_sub_rescaledBallPoissonIntegral hΩ hL hb hf
        hw))

namespace IsWeakSolutionDirichlet

/-- **The weak solution on a disk through the Poisson integral of the trace.** Let the open set
`Ω` be the disk `B = B(c, R)` of `ℝ²`, identified with the disk `B(e c, R)` of `ℂ` by a linear
isometry `e : ℝ² ≃ ℂ`, and let `T : W^{1,1}(B) → L¹(∂B)` be its trace and
`P = TauCeti.rescaledBallPoissonIntegral c R` its Poisson integral. For `f ∈ L²(B)`, let
`w ∈ W^{1,1}(B)` be the Newtonian potential `(Φ ∘ e) ⋆ f` of `f` extended by zero off `B`, with the
logarithmic kernel `Φ(z) = -(2π)⁻¹ log ‖z‖`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`,
`u = 0` on `∂B`, is

`u = (Φ ∘ e) ⋆ f - P[T w]` almost everywhere in `B`. -/
theorem value_ae_eq_planarNewtonianKernel_comp_convolution_sub_rescaledBallPoissonIntegral
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ball c R)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      (planarNewtonianKernel ∘ e) ⋆ (ball c R).indicator f) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ ((planarNewtonianKernel ∘ e) ⋆ (ball c R).indicator f) x -
          rescaledBallPoissonIntegral c R
            (W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w) x := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball c R) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  exact (hu.value_ae_eq_setIntegral_planarGreenKernelDisk_mul e hΩ).trans
    (ae_restrict_of_ae_restrict_of_subset hΩ.le
      (ae_setIntegral_planarGreenKernelDisk_mul_eq_sub_rescaledBallPoissonIntegral e hΩ hL hb hf
        hw))

end IsWeakSolutionDirichlet

end PDE

end TauCeti
