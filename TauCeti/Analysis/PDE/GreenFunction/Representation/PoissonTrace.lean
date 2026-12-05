/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Disk
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.CompactSupport
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Sobolev
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Sobolev
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# The Green potential of the ball through the Poisson integral of a trace

Let `B` be the unit ball of `ℝⁿ`, `Φ = TauCeti.newtonianKernel n` the Newtonian kernel and
`G = TauCeti.ballGreenKernel n` the Green kernel of `B`. The Green potential of `f` is the
Newtonian potential `Φ ⋆ f` corrected by the harmonic function in `B` whose boundary values are
those of `Φ ⋆ f` on the sphere `S = ∂B`. This file writes that correction as the Poisson integral
`TauCeti.ballPoissonIntegral` of the boundary values, so that

`∫_B G(x, y) f(y) dy = (Φ ⋆ f)(x) - P[(Φ ⋆ f)|_S](x)`.

The kernel `TauCeti.newtonianKernel 2` is degenerate, and in the plane the statements are made for
the unit disk with the logarithmic kernel `Φ ∘ e`, `Φ = TauCeti.planarNewtonianKernel`,
`Φ(z) = -(2π)⁻¹ log ‖z‖`, read in the coordinates of a linear isometry `e : ℝ² ≃ ℂ`, and the Green
kernel `G(x, y) = TauCeti.planarGreenKernel (e x) (e y)` of the disk.

* **Continuous data.** For `f` continuous with `tsupport f ⊆ B`, the potential `Φ ⋆ f` is
  continuous, and the identity holds at every point of `B`
  (`TauCeti.integral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral`, and for the disk
  `TauCeti.integral_planarGreenKernel_mul_eq_sub_ballPoissonIntegral`). The harmonic correction of
  `TauCeti.integral_ballGreenKernel_mul_eq_sub` (for the disk, of
  `TauCeti.integral_planarGreenKernel_mul_eq_sub`) is continuous on the closed ball with boundary
  values `Φ ⋆ f`, so it is the Poisson integral of these values
  (`TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd`).
* **Integrable data.** For `f` integrable on `B` the Newtonian potential of `f`, extended by zero
  off `B`, need not be continuous, and its boundary values are its Sobolev trace: `Φ ⋆ f` lies in
  `W^{1,1}(B)` (`TauCeti.exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution`, and for the
  disk `TauCeti.exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution`), and the
  trace `T : W^{1,1}(B) → L¹(S)` of the Lipschitz domain `B`
  (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) gives an integrable function on the sphere. The
  identity holds for almost every `x ∈ B`, with `T(Φ ⋆ f)` in place of `(Φ ⋆ f)|_S`
  (`TauCeti.ae_setIntegral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral`, and for the disk
  `TauCeti.ae_setIntegral_planarGreenKernel_mul_eq_sub_ballPoissonIntegral`). The surface measure
  of the Poisson integral is normalized Hausdorff measure on `S`
  (`TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure`), the measure of the trace.
* **Weak solutions.** For `f ∈ L²(B)`, the weak solution `u ∈ H¹₀(B)` of `-Δu = f` is the Green
  potential of `f`
  (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul` for `n = 1`
  or `n ≥ 3`, and for the disk
  `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_planarGreenKernel_mul`), hence
  `u = Φ ⋆ f - P[T(Φ ⋆ f)]` almost everywhere in `B`
  (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_sub_ballPoissonIntegral`, and for the disk
  `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_planarNewtonianKernel_comp_convolution_sub`).
  So the Green representation holds in every positive dimension.

## The argument for integrable data

The argument is the same for both kernels, and is carried out once for a locally integrable kernel
`K` with locally integrable weak derivative and a Green kernel dominated by `|K(x - y)| + C` on `B`.
Test functions `φₖ` on `B` converge to `f` in `L¹(B)`
(`TestFunction.exists_seq_tendsto_eLpNorm_sub`), and the identity holds for each `φₖ` at every
point. On `B` the potential only sees the kernel on the ball of radius `2`, so by Young's
inequality (`MeasureTheory.eLpNorm_convolution_restrict_ball_le`) `φ ↦ K ⋆ φ` and `φ ↦ DK ⋆ φ` are
bounded from `L¹(B)` to `L¹(B)`, and the Green operator is bounded on `L¹(B)`
(`MeasureTheory.LocallyIntegrable.exists_eLpNorm_setIntegral_mul_le_of_abs_le`). So
`K ⋆ φₖ → K ⋆ f` in `W^{1,1}(B)`, their traces converge in `L¹(S)`, and the Poisson integrals
converge at every point of `B` (`TauCeti.tendsto_ballPoissonIntegral_of_tendsto_lintegral`). The
other two terms converge in `L¹(B)`, hence almost everywhere along a subsequence. Surface measure
and normalized Hausdorff measure on `S` are compared by `TauCeti.ae_toSphere_volume_iff`,
`TauCeti.lintegral_toSphere_volume` and `TauCeti.integrable_toSphere_volume_iff`.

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
`f` continuous with `tsupport f` inside the unit ball `B` of `ℝⁿ`, at every `x ∈ B`

`∫ G(x, y) f(y) dy = (Φ ⋆ f)(x) - P[(Φ ⋆ f)|_S](x)`,

where `Φ` is the Newtonian kernel and `P` the Poisson integral of the unit sphere `S`: the Green
potential is the Newtonian potential minus the harmonic extension of its boundary values. -/
theorem integral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral (hn : n ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hsupp : tsupport f ⊆ ball 0 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ∫ y, ballGreenKernel n x y * f y =
      (newtonianKernel n ⋆ f) x -
        ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (newtonianKernel n ⋆ f) y) x := by
  have hP := eqOn_ballPoissonIntegral_of_harmonicOnNhd hn
    (continuousOn_integral_ballGreenCorrector_mul hf hsupp)
    (harmonicOnNhd_integral_ballGreenCorrector_mul hf hsupp) hx
  beta_reduce at hP
  rw [integral_ballGreenKernel_mul_eq_sub hf hsupp (mem_ball_zero_iff.1 hx).le, hP]
  congr 2
  funext y
  exact integral_ballGreenCorrector_mul_eq_convolution (norm_eq_of_mem_sphere y)

/-- **The Green potential of the disk through the Poisson integral, for continuous data.** Let
`e : ℝ² ≃ ℂ` be a linear isometry and `G(x, y) = TauCeti.planarGreenKernel (e x) (e y)` the Green
kernel of the unit disk `B` of `ℝ²`. For `f` continuous with `tsupport f` inside `B`, at every
`x ∈ B`

`∫ G(x, y) f(y) dy = ((Φ ∘ e) ⋆ f)(x) - P[((Φ ∘ e) ⋆ f)|_S](x)`,

where `Φ(z) = -(2π)⁻¹ log ‖z‖` is the logarithmic kernel and `P` the Poisson integral of the unit
circle `S`. -/
theorem integral_planarGreenKernel_mul_eq_sub_ballPoissonIntegral
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 1) :
    ∫ y, planarGreenKernel (e x) (e y) * f y =
      ((planarNewtonianKernel ∘ e) ⋆ f) x -
        ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ((planarNewtonianKernel ∘ e) ⋆ f) y) x := by
  have hP := eqOn_ballPoissonIntegral_of_harmonicOnNhd two_ne_zero
    (continuousOn_integral_planarNewtonianKernel_one_sub_conj_mul e hf hsupp)
    (harmonicOnNhd_integral_planarNewtonianKernel_one_sub_conj_mul e hf hsupp) hx
  beta_reduce at hP
  rw [integral_planarGreenKernel_mul_eq_sub e hf hsupp (mem_ball_zero_iff.1 hx).le, hP,
    planarNewtonianKernel_comp_convolution_apply e x]
  congr 2
  funext y
  rw [integral_planarNewtonianKernel_one_sub_conj_mul_eq e (norm_eq_of_mem_sphere y),
    planarNewtonianKernel_comp_convolution_apply e]

/-! ### Integrable data -/

section Integrable

variable {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {K' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ}

/-- The frontier of an open set equal to the unit ball is the unit sphere. -/
private theorem frontier_eq_sphere_of_eq_ball
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) :
    frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = sphere 0 1 := by
  rw [hΩ, frontier_ball 0 one_ne_zero]

/-- A function vanishing off the unit ball has compact support. -/
private theorem hasCompactSupport_of_forall_notMem_ball {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g y = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall 0 1)
    fun y hy ↦ hg y fun h ↦ hy (ball_subset_closedBall h)

/-- The difference of two functions vanishing off the unit ball vanishes off the unit ball. -/
private theorem forall_notMem_ball_sub_eq_zero {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hs₁ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₁ y = 0)
    (hs₂ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₂ y = 0) :
    ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (g₁ - g₂) y = 0 :=
  fun y hy ↦ by simp [hs₁ y hy, hs₂ y hy]

/-- A locally integrable function, cut off to the ball of radius `2`, is integrable. -/
private theorem integrable_indicator_ball_two {V : Type*} [NormedAddCommGroup V]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → V} (hk : LocallyIntegrable k) :
    Integrable ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator k) :=
  ((hk.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set
    ball_subset_closedBall).integrable_indicator measurableSet_ball

/-- **The potential of a locally integrable kernel is bounded on `L¹(B)`.** There is a finite `C`
with `‖K ⋆ g‖_{L¹(B)} ≤ C ‖g‖_{L¹(B)}` for every a.e.-strongly measurable `g` vanishing off `B`. -/
private theorem exists_eLpNorm_convolution_le (hK : LocallyIntegrable K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, AEStronglyMeasurable g →
      (∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g y = 0) →
      eLpNorm (K ⋆ g) 1 (volume.restrict (ball 0 1)) ≤
        C * eLpNorm g 1 (volume.restrict (ball 0 1)) :=
  ⟨‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator K) 1 volume,
    ENNReal.mul_ne_top eNorm_ne_top
      (memLp_one_iff_integrable.2 (integrable_indicator_ball_two hK)).eLpNorm_ne_top,
    fun hg hgs ↦ eLpNorm_convolution_restrict_ball_le _ (by norm_num) hK.aestronglyMeasurable hg
      hgs le_rfl⟩

/-- **The potential of a weakly differentiable kernel is bounded from `L¹(B)` to `W^{1,1}(B)`.**
Let `K` be locally integrable with locally integrable weak derivative `K'`. There is a finite `C`
such that every `v ∈ W^{1,1}(B)` whose value is the potential `K ⋆ g` of an integrable `g` vanishing
off `B` has `‖v‖ ≤ C ‖g‖_{L¹(B)}`. -/
private theorem exists_enorm_le_of_value_ae_eq_convolution (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable K')
    (hibp : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ v t, ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, Integrable g → (∀ y ∉ ball 0 1, g y = 0) →
      ∀ v : W1p volume Omega 1,
        W1p.value v =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] K ⋆ g →
        ‖v‖ₑ ≤ C * eLpNorm g 1 (volume.restrict (ball 0 1)) := by
  obtain ⟨C₀, hC₀, hC₀le⟩ := exists_eLpNorm_convolution_le hK
  refine ⟨C₀ +
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).flip‖ₑ *
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator K') 1 volume,
    ENNReal.add_ne_top.2 ⟨hC₀, ENNReal.mul_ne_top eNorm_ne_top
      (memLp_one_iff_integrable.2 (integrable_indicator_ball_two hK')).eLpNorm_ne_top⟩,
    fun {g} hg hgs v hv ↦ ?_⟩
  have hgc : HasCompactSupport g := hasCompactSupport_of_forall_notMem_ball hgs
  -- The weak gradient of `v` is the potential of `g` for the derivative of the kernel.
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_w1p_value_gradient_ae_eq_convolution hK hK' hibp
    (memLp_one_iff_integrable.2 hg) hgc (U := Omega) (hΩ ▸ isBounded_ball)
  obtain rfl : v = v₀ := W1p.ext_value (Lp.ext (hv.trans hv₀.symm))
  refine (W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv₀ hv₀').trans ?_
  rw [hΩ, add_mul]
  exact add_le_add (hC₀le hg.aestronglyMeasurable hgs)
    (eLpNorm_convolution_restrict_ball_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).flip
      (by norm_num) hK'.aestronglyMeasurable hg.aestronglyMeasurable hgs le_rfl)

/-- **Poisson integrals of traces.** If `uₖ → u` in `W^{1,1}(B)`, then the Poisson integrals of
their traces converge at every point. -/
private theorem tendsto_ballPoissonIntegral_frontierTrace
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {u : ℕ → W1p volume Omega 1} {u₀ : W1p volume Omega 1} (hu : Tendsto u atTop (𝓝 u₀))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Tendsto (fun k ↦ ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb (u k) y) x) atTop
      (𝓝 (ballPoissonIntegral (fun y ↦
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb u₀ y) x)) := by
  set T := W1p.frontierTraceOfIsLipschitzDomain (mu := volume) ENNReal.one_ne_top hL hb
  have hμ : (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
      Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (sphere 0 1) =
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] : Measure _).restrict
        (frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [frontier_eq_sphere_of_eq_ball hΩ]
  have hTi (v : W1p volume Omega 1) :
      Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ T v y)
        volume.toSphere := by
    rw [integrable_toSphere_volume_iff, IntegrableOn, hμ]
    exact memLp_one_iff_integrable.1 (Lp.memLp (T v))
  refine tendsto_ballPoissonIntegral_of_tendsto_lintegral (fun k ↦ hTi (u k)) (hTi u₀)
    (((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((T.continuous.tendsto u₀).comp hu)).congr
      fun k ↦ ?_) x
  rw [lintegral_toSphere_volume (fun y ↦ ‖T (u k) y - T u₀ y‖ₑ), hμ,
    eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  simp only [Function.comp_apply, Pi.sub_apply]

/-- **The identity for continuous data, with the trace.** Let the Green kernel `G` represent the
Green potential of continuous data through the Poisson integral of the boundary values of `K ⋆ φ`.
For `φ` continuous with `tsupport φ` inside the unit ball `B` and `w ∈ W^{1,1}(B)` with value
`K ⋆ φ`, at every `x ∈ B` `∫_B G(x, y) φ(y) dy - (K ⋆ φ)(x) = -P[T w](x)`. -/
private theorem setIntegral_mul_sub_eq_neg_ballPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hK : LocallyIntegrable K)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous φ → tsupport φ ⊆ ball 0 1 →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∫ y, G x y * φ y =
        (K ⋆ φ) x - ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ (K ⋆ φ) y) x)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : Continuous φ) (hφB : tsupport φ ⊆ ball 0 1)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] K ⋆ φ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ ball 0 1) :
    (∫ y in ball 0 1, G x y * φ y) - (K ⋆ φ) x =
      -ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  have hc : Continuous (K ⋆ φ) :=
    (HasCompactSupport.of_tsupport_subset_ball hφB).continuous_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hK hφ
  have htr := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn ENNReal.one_ne_top hL hb
    hc.continuousOn hw
  have hP : ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (K ⋆ φ) y) x = ballPoissonIntegral (fun y ↦
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
    rw [ballPoissonIntegral_def, ballPoissonIntegral_def]
    refine integral_congr_ae ((ae_toSphere_volume_iff.2
      (htr.filter_mono (le_of_eq (by rw [frontier_eq_sphere_of_eq_ball hΩ])))).mono fun y hy ↦ ?_)
    simp only [hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφB h), mul_zero],
    hrep φ hφ hφB x hx, hP]
  ring

/-- The potential of a locally integrable kernel is additive almost everywhere on integrable
functions vanishing off the unit ball. -/
private theorem ae_convolution_sub (hK : LocallyIntegrable K)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg₁ : Integrable g₁) (hs₁ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₁ y = 0)
    (hg₂ : Integrable g₂) (hs₂ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₂ y = 0) :
    ∀ᵐ x, (K ⋆ (g₁ - g₂)) x = (K ⋆ g₁) x - (K ⋆ g₂) x := by
  filter_upwards [(hasCompactSupport_of_forall_notMem_ball hs₁).ae_convolutionExistsAt_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hK hg₁,
    (hasCompactSupport_of_forall_notMem_ball hs₂).ae_convolutionExistsAt_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hK hg₂]
    with x h₁ h₂
  exact h₁.distrib_sub h₂

/-- **Potentials converge in `W^{1,1}(B)`.** Let `K` be locally integrable with locally integrable
weak derivative `K'`. If `hₖ → h` in `L¹(B)`, all of them integrable and vanishing off `B`, then the
elements of `W^{1,1}(B)` with values `K ⋆ hₖ` converge to the element with value `K ⋆ h`. -/
private theorem tendsto_of_value_ae_eq_convolution (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable K')
    (hibp : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ v t, ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hi : ∀ k, Integrable (h k)) (hi₀ : Integrable h₀)
    (hs : ∀ k, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h k y = 0)
    (hs₀ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h₀ y = 0)
    (hlim : Tendsto (fun k ↦ eLpNorm (h k - h₀) 1 (volume.restrict (ball 0 1))) atTop (𝓝 0))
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
    ae_restrict_of_ae (ae_convolution_sub hK (hi k) (hs k) hi₀ hs₀)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]

/-- **The Green potential minus the potential of `K` is continuous on `L¹(B)`.** Let `G` be a
kernel on `B` dominated by `|K(x - y)| + C`. If `hₖ → h` in `L¹(B)`, all of them integrable and
vanishing off `B`, then `x ↦ ∫_B G(x, y) hₖ(y) dy - (K ⋆ hₖ)(x)` converges in `L¹(B)` to the same
expression for `h`. -/
private theorem tendsto_eLpNorm_setIntegral_mul_sub_convolution (hK : LocallyIntegrable K)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hGm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (ball 0 1)).prod (volume.restrict (ball 0 1))))
    {C : ℝ} (hG : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ y ∈ ball 0 1, x ≠ y →
      |G x y| ≤ |K (x - y)| + C)
    {h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hi : ∀ k, Integrable (h k)) (hi₀ : Integrable h₀)
    (hs : ∀ k, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h k y = 0)
    (hs₀ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h₀ y = 0)
    (hlim : Tendsto (fun k ↦ eLpNorm (h k - h₀) 1 (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦
        ((∫ y in ball 0 1, G x y * h k y) - (K ⋆ h k) x) -
          ((∫ y in ball 0 1, G x y * h₀ y) - (K ⋆ h₀) x)) 1 (volume.restrict (ball 0 1)))
      atTop (𝓝 0) := by
  obtain ⟨CG, hCG, hGle⟩ :=
    hK.exists_eLpNorm_setIntegral_mul_le_of_abs_le measurableSet_ball isBounded_ball hGm hG
  obtain ⟨C₁, hC₁, hΦle⟩ := exists_eLpNorm_convolution_le hK
  have hIntB {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Integrable g) :
      ∀ᵐ x ∂volume.restrict (ball 0 1),
        Integrable (fun y ↦ G x y * g y) (volume.restrict (ball 0 1)) :=
    (hK.integrable_uncurry_mul_of_abs_le measurableSet_ball isBounded_ball hGm hG
      hg.integrableOn).prod_right_ae
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.add_ne_top.2 ⟨hCG, hC₁⟩)))
    (fun _ ↦ bot_le) fun k ↦ ?_
  -- By linearity, the difference is the same expression for `hₖ - h`.
  have hsub : (fun x ↦
      ((∫ y in ball 0 1, G x y * h k y) - (K ⋆ h k) x) -
        ((∫ y in ball 0 1, G x y * h₀ y) - (K ⋆ h₀) x)) =ᵐ[volume.restrict (ball 0 1)]
      (fun x ↦ ∫ y in ball 0 1, G x y * (h k - h₀) y) - (K ⋆ (h k - h₀)) := by
    filter_upwards [hIntB (hi k), hIntB hi₀,
      ae_restrict_of_ae (ae_convolution_sub hK (hi k) (hs k) hi₀ hs₀)] with x h₁ h₂ h₃
    rw [Pi.sub_apply, h₃]
    simp only [Pi.sub_apply, mul_sub, integral_sub h₁ h₂]
    ring
  rw [eLpNorm_congr_ae hsub, add_mul]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hGle _ ((hi k).sub hi₀).1.restrict)
    (hΦle ((hi k).sub hi₀).1 (forall_notMem_ball_sub_eq_zero (hs k) hs₀)))

/-- **The Green potential through the Poisson integral of the trace, for any kernel.** Let `K` be
locally integrable with locally integrable weak derivative `K'`, and let `G` be a kernel on the unit
ball `B` dominated by `|K(x - y)| + C` that represents the Green potential of continuous data
supported in `B` as `K ⋆ φ - P[(K ⋆ φ)|_S]`. Then for `f` integrable on `B` and `w ∈ W^{1,1}(B)`
with value `K ⋆ f`, extended by zero off `B`, for almost every `x ∈ B`
`∫_B G(x, y) f(y) dy = (K ⋆ f)(x) - P[T w](x)`. -/
private theorem ae_setIntegral_mul_eq_sub_ballPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable K')
    (hibp : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ v t, ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hGm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (ball 0 1)).prod (volume.restrict (ball 0 1))))
    {C : ℝ} (hG : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ y ∈ ball 0 1, x ≠ y →
      |G x y| ≤ |K (x - y)| + C)
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous φ → tsupport φ ⊆ ball 0 1 →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∫ y, G x y * φ y =
        (K ⋆ φ) x - ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ (K ⋆ φ) y) x)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : IntegrableOn f (ball 0 1))
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      K ⋆ (ball 0 1).indicator f) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∫ y in ball 0 1, G x y * f y =
        (K ⋆ (ball 0 1).indicator f) x -
          ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  -- Test functions `φₖ` on `B` converge to `f`, extended by zero, in `L¹(B)`.
  have hFi : Integrable ((ball 0 1).indicator f) := hf.integrable_indicator measurableSet_ball
  have hFs : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (ball 0 1).indicator f y = 0 :=
    fun y hy ↦ indicator_of_notMem hy f
  obtain ⟨φ, hφ⟩ := TestFunction.exists_seq_tendsto_eLpNorm_sub (n := ⊤) (F := ℝ)
    (μ := volume) ENNReal.one_ne_top ((memLp_one_iff_integrable.2 hFi).restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  rw [hΩ] at hφ
  have hφB (k : ℕ) : tsupport (φ k) ⊆ ball 0 1 := hΩ ▸ (φ k).tsupport_subset
  have hφi (k : ℕ) : Integrable (φ k) :=
    (φ k).continuous.integrable_of_hasCompactSupport (φ k).hasCompactSupport
  have hφs (k : ℕ) (y) (hy : y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : φ k y = 0 :=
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
  have hlimP := ((tendsto_ballPoissonIntegral_frontierTrace hΩ hL hb hwlim x).comp
    hns.tendsto_atTop).neg.congr fun j ↦
      (setIntegral_mul_sub_eq_neg_ballPoissonIntegral hΩ hL hb hK hrep
        (φ (ns j)).continuous (hφB (ns j)) (hwφ (ns j)) hxB).symm
  have heq := tendsto_nhds_unique hx hlimP
  have hfF : ∫ y in ball 0 1, G x y * f y = ∫ y in ball 0 1, G x y * (ball 0 1).indicator f y :=
    setIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [indicator_of_mem hy]
  rw [hfF]
  linarith

/-- **The Green potential through the Poisson integral of the trace.** Let the open set `Ω` be the
unit ball `B` of `ℝⁿ⁺¹`, and let `T : W^{1,1}(B) → L¹(∂B)` be its trace
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). For `f` integrable on `B`, let `w ∈ W^{1,1}(B)`
be the Newtonian potential `Φ ⋆ f` of `f` extended by zero off `B`, which exists by
`TauCeti.exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution`. Then for almost every
`x ∈ B`

`∫_B G(x, y) f(y) dy = (Φ ⋆ f)(x) - P[T w](x)`:

the Green potential is the Newtonian potential minus the Poisson integral of its trace. The
hypotheses `hL` and `hb` are those of the trace; the unit ball is bounded and, having `C^{2,α}`
boundary (`TauCeti.hasC2HolderBoundary_ball`), it is a Lipschitz domain
(`Set.HasLipschitzGraphBoundary.isLipschitzDomain`). -/
theorem ae_setIntegral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : IntegrableOn f (ball 0 1))
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ (ball 0 1).indicator f) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * f y =
        (newtonianKernel (n + 1) ⋆ (ball 0 1).indicator f) x -
          ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin (n + 1)), ‖z‖ = 2 :=
    ⟨EuclideanSpace.single 0 2, by simp⟩
  refine ae_setIntegral_mul_eq_sub_ballPoissonIntegral hΩ hL hb
    (locallyIntegrable_newtonianKernel (n + 1)) (locallyIntegrable_fderiv_newtonianKernel (n + 1))
    (fun _ hg hgc v t ↦ integral_fderiv_mul_newtonianKernel_sub (hg.of_le (by simp)) hgc v t)
    (measurable_ballGreenKernel (n + 1)).aestronglyMeasurable (C := |newtonianKernel (n + 1) z|)
    (fun x hx y hy hxy ↦ ?_)
    (fun φ hφ hφB x hx ↦
      integral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral (by omega) hφ hφB hx)
    hf hw
  rw [newtonianKernel_sub_comm _ x y]
  exact abs_ballGreenKernel_le (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy) hxy.symm hz

/-- **The Green potential of the disk through the Poisson integral of the trace.** Let the open set
`Ω` be the unit disk `B` of `ℝ²`, identified with the unit disk of `ℂ` by a linear isometry
`e : ℝ² ≃ ℂ`, let `G(x, y) = TauCeti.planarGreenKernel (e x) (e y)` be its Green kernel and
`T : W^{1,1}(B) → L¹(∂B)` its trace (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). For `f`
integrable on `B`, let `w ∈ W^{1,1}(B)` be the Newtonian potential `(Φ ∘ e) ⋆ f` of `f` extended by
zero off `B`, with the logarithmic kernel `Φ(z) = -(2π)⁻¹ log ‖z‖`, which exists by
`TauCeti.exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution`. Then for almost
every `x ∈ B`

`∫_B G(x, y) f(y) dy = ((Φ ∘ e) ⋆ f)(x) - P[T w](x)`:

the Green potential is the Newtonian potential minus the Poisson integral of its trace. -/
theorem ae_setIntegral_planarGreenKernel_mul_eq_sub_ballPoissonIntegral
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f (ball 0 1))
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      (planarNewtonianKernel ∘ e) ⋆ (ball 0 1).indicator f) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ∫ y in ball 0 1, planarGreenKernel (e x) (e y) * f y =
        ((planarNewtonianKernel ∘ e) ⋆ (ball 0 1).indicator f) x -
          ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  refine ae_setIntegral_mul_eq_sub_ballPoissonIntegral (n := 1) hΩ hL hb
    (locallyIntegrable_planarNewtonianKernel_comp e)
    (locallyIntegrable_fderiv_planarNewtonianKernel_comp e)
    (fun _ hg hgc v t ↦
      integral_fderiv_mul_planarNewtonianKernel_comp_sub e (hg.of_le (by simp)) hgc v t)
    (G := fun x y ↦ planarGreenKernel (e x) (e y))
    (measurable_planarGreenKernel.comp
      (e.continuous.measurable.prodMap e.continuous.measurable)).aestronglyMeasurable
    (C := |planarNewtonianKernel 2|) (fun x hx y hy hxy ↦ ?_)
    (fun φ hφ hφB x hx ↦ integral_planarGreenKernel_mul_eq_sub_ballPoissonIntegral e hφ hφB hx)
    hf hw
  have h := abs_planarGreenKernel_le (by simpa using hx) (by simpa using hy)
    (e.injective.ne hxy.symm)
  rwa [planarNewtonianKernel_sub_comm, ← map_sub] at h

end Integrable

/-! ### Weak solutions -/

namespace PDE

variable {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **The weak solution through the Poisson integral of the trace.** Let `n ≠ 1`, so that the
dimension `n + 1` is `1` or at least `3`, let the open set `Ω` be the unit ball `B`, and let
`T : W^{1,1}(B) → L¹(∂B)` be its trace. For `f ∈ L²(B)`, let `w ∈ W^{1,1}(B)` be the Newtonian
potential `Φ ⋆ f` of `f` extended by zero off `B`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in
`B`, `u = 0` on `∂B`, is

`u = Φ ⋆ f - P[T w]` almost everywhere in `B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_sub_ballPoissonIntegral (hn : n ≠ 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ (ball 0 1).indicator f) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ (newtonianKernel (n + 1) ⋆ (ball 0 1).indicator f) x -
          ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball 0 1) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  exact (hu.value_ae_eq_setIntegral_ballGreenKernel_mul hn hΩ).trans
    (ae_restrict_of_ae_restrict_of_subset hΩ.le
      (ae_setIntegral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral hΩ hL hb hf hw))

/-- **The weak solution on the disk through the Poisson integral of the trace.** Let the open set
`Ω` be the unit disk `B` of `ℝ²`, identified with the unit disk of `ℂ` by a linear isometry
`e : ℝ² ≃ ℂ`, and let `T : W^{1,1}(B) → L¹(∂B)` be its trace. For `f ∈ L²(B)`, let
`w ∈ W^{1,1}(B)` be the Newtonian potential `(Φ ∘ e) ⋆ f` of `f` extended by zero off `B`, with the
logarithmic kernel `Φ(z) = -(2π)⁻¹ log ‖z‖`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`,
`u = 0` on `∂B`, is

`u = (Φ ∘ e) ⋆ f - P[T w]` almost everywhere in `B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_planarNewtonianKernel_comp_convolution_sub
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      (planarNewtonianKernel ∘ e) ⋆ (ball 0 1).indicator f) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ ((planarNewtonianKernel ∘ e) ⋆ (ball 0 1).indicator f) x -
          ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball 0 1) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  exact (hu.value_ae_eq_setIntegral_planarGreenKernel_mul e hΩ).trans
    (ae_restrict_of_ae_restrict_of_subset hΩ.le
      (ae_setIntegral_planarGreenKernel_mul_eq_sub_ballPoissonIntegral e hΩ hL hb hf hw))

end PDE

end TauCeti
