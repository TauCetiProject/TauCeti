/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.CompactSupport
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Sobolev
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# The Green potential of the ball through the Poisson integral of a trace

Let `B` be the unit ball of `ℝⁿ`, `Φ = TauCeti.newtonianKernel n` the Newtonian kernel and
`G = TauCeti.ballGreenKernel n` the Green kernel of `B`. The Green potential of `f` is the
Newtonian potential `Φ ⋆ f` corrected by the harmonic function in `B` whose boundary values are
those of `Φ ⋆ f` on the sphere `S = ∂B`. This file writes that correction as the Poisson integral
`TauCeti.ballPoissonIntegral` of the boundary values, so that

`∫_B G(x, y) f(y) dy = (Φ ⋆ f)(x) - P[(Φ ⋆ f)|_S](x)`.

* **Continuous data.** For `f` continuous with `tsupport f ⊆ B`, the potential `Φ ⋆ f` is
  continuous, and the identity holds at every point of `B`
  (`TauCeti.integral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral`). The harmonic correction of
  `TauCeti.integral_ballGreenKernel_mul_eq_sub` is continuous on the closed ball with boundary
  values `Φ ⋆ f`, so it is the Poisson integral of these values
  (`TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd`).
* **Integrable data.** For `f` integrable on `B` the Newtonian potential of `f`, extended by zero
  off `B`, need not be continuous, and its boundary values are its Sobolev trace: `Φ ⋆ f` lies in
  `W^{1,1}(B)` (`TauCeti.exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution`), and the
  trace `T : W^{1,1}(B) → L¹(S)` of the Lipschitz domain `B`
  (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) gives an integrable function on the sphere. The
  identity holds for almost every `x ∈ B`, with `T(Φ ⋆ f)` in place of `(Φ ⋆ f)|_S`
  (`TauCeti.ae_setIntegral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral`). The surface measure
  of the Poisson integral is normalized Hausdorff measure on `S`
  (`TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure`), the measure of the trace.
* **Weak solutions.** For `f ∈ L²(B)` and `n = 1` or `n ≥ 3`, the weak solution `u ∈ H¹₀(B)` of
  `-Δu = f` is the Green potential of `f`
  (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul`), hence
  `u = Φ ⋆ f - P[T(Φ ⋆ f)]` almost everywhere in `B`
  (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_sub_ballPoissonIntegral`).

## The argument for integrable data

Test functions `φₖ` on `B` converge to `f` in `L¹(B)`
(`TestFunction.denseRange_ambientToLp_restrict`), and the identity holds for each `φₖ` at every
point. On `B` the Newtonian potential only sees the kernel on the ball of radius `2`, so by Young's
inequality (`MeasureTheory.eLpNorm_convolution_restrict_ball_le`) `φ ↦ Φ ⋆ φ` and `φ ↦ DΦ ⋆ φ` are
bounded from `L¹(B)` to `L¹(B)`, and the Green operator is bounded on `L¹(B)`
(`TauCeti.exists_eLpNorm_setIntegral_ballGreenKernel_mul_le`). So `Φ ⋆ φₖ → Φ ⋆ f` in
`W^{1,1}(B)`, their traces converge in `L¹(S)`, and the Poisson integrals converge at every point
of `B` (`TauCeti.tendsto_ballPoissonIntegral_of_tendsto_lintegral`). The other two terms converge in
`L¹(B)`, hence almost everywhere along a subsequence. Surface measure and normalized Hausdorff
measure on `S` are compared by `TauCeti.ae_toSphere_volume_iff`,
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
open scoped Convolution ENNReal Distributions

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
  rw [integral_ballGreenKernel_mul_eq_sub hf hsupp (mem_ball_zero_iff.1 hx).le,
    show (∫ y, ballGreenCorrector n x y * f y) = _ from hP]
  congr 2
  funext y
  exact integral_ballGreenCorrector_mul_eq_convolution (norm_eq_of_mem_sphere y)

/-! ### Integrable data -/

section Integrable

variable {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Test functions on the unit ball approximate every integrable function in `L¹` of the ball. -/
private theorem exists_testFunction_tendsto_eLpNorm
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hF : Integrable F) :
    ∃ φ : ℕ → 𝓓(Omega, ℝ),
      Tendsto (fun k ↦ eLpNorm (⇑(φ k) - F) 1 (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  have hFΩ : MemLp F 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (memLp_one_iff_integrable.2 hF).restrict _
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    (TestFunction.denseRange_ambientToLp_restrict (n := ⊤) (F := ℝ) (μ := volume)
      ENNReal.one_ne_top (hFΩ.toLp F))
  choose φ hφ using hu
  refine ⟨φ, ?_⟩
  rw [← hΩ]
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim).congr fun k ↦ eLpNorm_congr_ae ?_
  rw [← hφ k]
  exact (TestFunction.coeFn_ambientToLp (φ k)).sub hFΩ.coeFn_toLp

/-- **The Newtonian potential is bounded from `L¹(B)` to `W^{1,1}(B)`.** There is a finite `C` such
that every `v ∈ W^{1,1}(B)` whose value is the Newtonian potential `Φ ⋆ g` of an integrable `g`
vanishing off `B` has `‖v‖ ≤ C ‖g‖_{L¹(B)}`. -/
private theorem exists_enorm_le_of_value_ae_eq_newtonianKernel_convolution
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, Integrable g → (∀ y ∉ ball 0 1, g y = 0) →
      ∀ v : W1p volume Omega 1,
        W1p.value v =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          newtonianKernel (n + 1) ⋆ g →
        ‖v‖ₑ ≤ C * eLpNorm g 1 (volume.restrict (ball 0 1)) := by
  have hball : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2) :=
    isCompact_closedBall 0 2
  have hΦi := locallyIntegrable_newtonianKernel (n + 1)
  have hΦ'i := locallyIntegrable_fderiv_newtonianKernel (n + 1)
  refine ⟨‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator (newtonianKernel (n + 1)))
        1 volume +
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).flip‖ₑ *
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator
        fun y ↦ fderiv ℝ (newtonianKernel (n + 1)) y) 1 volume, ?_,
    fun {g} hg hgs v hv ↦ ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top ?_,
      ENNReal.mul_ne_top eNorm_ne_top ?_⟩
    · exact (memLp_one_iff_integrable.2 ((hΦi.integrableOn_isCompact hball).mono_set
        ball_subset_closedBall |>.integrable_indicator measurableSet_ball)).eLpNorm_ne_top
    · exact (memLp_one_iff_integrable.2 ((hΦ'i.integrableOn_isCompact hball).mono_set
        ball_subset_closedBall |>.integrable_indicator measurableSet_ball)).eLpNorm_ne_top
  have hgc : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 1)
    fun y hy ↦ hgs y fun h ↦ hy (ball_subset_closedBall h)
  -- The weak gradient of `v` is the potential of `g` for the derivative of the kernel.
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution
    (memLp_one_iff_integrable.2 hg) hgc (U := Omega) (hΩ ▸ isBounded_ball)
  obtain rfl : v = v₀ := W1p.ext_value (Lp.ext (hv.trans hv₀.symm))
  refine (W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv₀ hv₀').trans ?_
  rw [hΩ, add_mul]
  exact add_le_add
    (eLpNorm_convolution_restrict_ball_le _ (by norm_num) hΦi.aestronglyMeasurable
      hg.aestronglyMeasurable hgs le_rfl)
    (eLpNorm_convolution_restrict_ball_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).flip
      (by norm_num) hΦ'i.aestronglyMeasurable hg.aestronglyMeasurable hgs le_rfl)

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
  have hfront : frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = sphere 0 1 := by
    rw [hΩ, frontier_ball 0 one_ne_zero]
  set T := W1p.frontierTraceOfIsLipschitzDomain (mu := volume) ENNReal.one_ne_top hL hb
  have hμ : (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
      Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (sphere 0 1) =
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] : Measure _).restrict
        (frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [hfront]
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
  rfl

/-- **The identity for continuous data, with the trace.** For `φ` continuous with `tsupport φ`
inside the unit ball `B` and `w ∈ W^{1,1}(B)` with value `Φ ⋆ φ`, at every `x ∈ B`
`∫_B G(x, y) φ(y) dy - (Φ ⋆ φ)(x) = -P[T w](x)`. -/
private theorem setIntegral_ballGreenKernel_mul_sub_eq_neg_ballPoissonIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    (hL : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : Continuous φ) (hφB : tsupport φ ⊆ ball 0 1)
    {w : W1p volume Omega 1}
    (hw : W1p.value w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ φ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ ball 0 1) :
    (∫ y in ball 0 1, ballGreenKernel (n + 1) x y * φ y) - (newtonianKernel (n + 1) ⋆ φ) x =
      -ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
  have hfront : frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = sphere 0 1 := by
    rw [hΩ, frontier_ball 0 one_ne_zero]
  have hc : Continuous (newtonianKernel (n + 1) ⋆ φ) :=
    (HasCompactSupport.of_tsupport_subset_ball hφB).continuous_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_newtonianKernel (n + 1)) hφ
  have htr := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn ENNReal.one_ne_top hL hb
    hc.continuousOn hw
  have hP : ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (newtonianKernel (n + 1) ⋆ φ) y) x = ballPoissonIntegral (fun y ↦
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.one_ne_top hL hb w y) x := by
    rw [ballPoissonIntegral_def, ballPoissonIntegral_def]
    refine integral_congr_ae ((ae_toSphere_volume_iff.2
      (htr.filter_mono (le_of_eq (by rw [hfront])))).mono fun y hy ↦ ?_)
    simp only [hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφB h), mul_zero],
    integral_ballGreenKernel_mul_eq_sub_ballPoissonIntegral (by omega) hφ hφB hx, hP]
  ring

/-- The Newtonian potential is additive almost everywhere on integrable functions vanishing off
the unit ball. -/
private theorem ae_newtonianKernel_convolution_sub {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg₁ : Integrable g₁) (hs₁ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₁ y = 0)
    (hg₂ : Integrable g₂) (hs₂ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₂ y = 0) :
    ∀ᵐ x, (newtonianKernel (n + 1) ⋆ (g₁ - g₂)) x =
      (newtonianKernel (n + 1) ⋆ g₁) x - (newtonianKernel (n + 1) ⋆ g₂) x := by
  have hc {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      (hs : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g y = 0) : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall 0 1)
      fun y hy ↦ hs y fun h ↦ hy (ball_subset_closedBall h)
  filter_upwards [(hc hs₁).ae_convolutionExistsAt_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_newtonianKernel (n + 1)) hg₁,
    (hc hs₂).ae_convolutionExistsAt_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_newtonianKernel (n + 1)) hg₂] with x h₁ h₂
  exact h₁.distrib_sub h₂

/-- **Newtonian potentials converge in `W^{1,1}(B)`.** If `hₖ → h` in `L¹(B)`, all of them
integrable and vanishing off `B`, then the elements of `W^{1,1}(B)` with values `Φ ⋆ hₖ` converge
to the element with value `Φ ⋆ h`. -/
private theorem tendsto_of_value_ae_eq_newtonianKernel_convolution
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hi : ∀ k, Integrable (h k)) (hi₀ : Integrable h₀)
    (hs : ∀ k, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h k y = 0)
    (hs₀ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h₀ y = 0)
    (hlim : Tendsto (fun k ↦ eLpNorm (h k - h₀) 1 (volume.restrict (ball 0 1))) atTop (𝓝 0))
    {u : ℕ → W1p volume Omega 1} {u₀ : W1p volume Omega 1}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ h k)
    (hu₀ : W1p.value u₀ =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      newtonianKernel (n + 1) ⋆ h₀) :
    Tendsto u atTop (𝓝 u₀) := by
  obtain ⟨C, hC, hCle⟩ := exists_enorm_le_of_value_ae_eq_newtonianKernel_convolution hΩ
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hC)) (fun _ ↦ bot_le) fun k ↦ ?_
  rw [eDist_eq_eNorm_sub]
  refine hCle ((hi k).sub hi₀) (fun y hy ↦ by simp [hs k y hy, hs₀ y hy]) _ ?_
  filter_upwards [W1p.value_sub_ae (u k) u₀, hu k, hu₀,
    ae_restrict_of_ae (ae_newtonianKernel_convolution_sub (hi k) (hs k) hi₀ hs₀)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]

/-- **The Green potential minus the Newtonian potential is continuous on `L¹(B)`.** If `hₖ → h` in
`L¹(B)`, all of them integrable and vanishing off `B`, then
`x ↦ ∫_B G(x, y) hₖ(y) dy - (Φ ⋆ hₖ)(x)` converges in `L¹(B)` to the same expression for `h`. -/
private theorem tendsto_eLpNorm_setIntegral_ballGreenKernel_mul_sub_convolution
    {h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hi : ∀ k, Integrable (h k)) (hi₀ : Integrable h₀)
    (hs : ∀ k, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h k y = 0)
    (hs₀ : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h₀ y = 0)
    (hlim : Tendsto (fun k ↦ eLpNorm (h k - h₀) 1 (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦
        ((∫ y in ball 0 1, ballGreenKernel (n + 1) x y * h k y) -
          (newtonianKernel (n + 1) ⋆ h k) x) -
          ((∫ y in ball 0 1, ballGreenKernel (n + 1) x y * h₀ y) -
            (newtonianKernel (n + 1) ⋆ h₀) x)) 1 (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  obtain ⟨CG, hCG, hGle⟩ := exists_eLpNorm_setIntegral_ballGreenKernel_mul_le (n := n)
  have hΦi := locallyIntegrable_newtonianKernel (n + 1)
  set C₁ := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
    eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator (newtonianKernel (n + 1)))
      1 volume
  have hC₁ : C₁ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top
    ((memLp_one_iff_integrable.2 ((hΦi.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall |>.integrable_indicator measurableSet_ball)).eLpNorm_ne_top)
  have hIntB {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Integrable g) :
      ∀ᵐ x ∂volume.restrict (ball 0 1),
        Integrable (fun y ↦ ballGreenKernel (n + 1) x y * g y) (volume.restrict (ball 0 1)) :=
    (integrable_ballGreenKernel_mul hg.integrableOn).prod_right_ae
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.add_ne_top.2 ⟨hCG, hC₁⟩)))
    (fun _ ↦ bot_le) fun k ↦ ?_
  -- By linearity, the difference is the same expression for `hₖ - h`.
  have hsub : (fun x ↦
      ((∫ y in ball 0 1, ballGreenKernel (n + 1) x y * h k y) - (newtonianKernel (n + 1) ⋆ h k) x) -
        ((∫ y in ball 0 1, ballGreenKernel (n + 1) x y * h₀ y) -
          (newtonianKernel (n + 1) ⋆ h₀) x)) =ᵐ[volume.restrict (ball 0 1)]
      (fun x ↦ ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * (h k - h₀) y) -
        (newtonianKernel (n + 1) ⋆ (h k - h₀)) := by
    filter_upwards [hIntB (hi k), hIntB hi₀,
      ae_restrict_of_ae (ae_newtonianKernel_convolution_sub (hi k) (hs k) hi₀ hs₀)]
      with x h₁ h₂ h₃
    rw [Pi.sub_apply, h₃]
    simp only [Pi.sub_apply, mul_sub, integral_sub h₁ h₂]
    ring
  rw [eLpNorm_congr_ae hsub, add_mul]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hGle _ ((hi k).sub hi₀).1.restrict)
    (eLpNorm_convolution_restrict_ball_le _ (by norm_num) hΦi.aestronglyMeasurable
      ((hi k).sub hi₀).1 (fun y hy ↦ by simp [hs k y hy, hs₀ y hy]) le_rfl))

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
  -- Test functions `φₖ` on `B` converge to `f`, extended by zero, in `L¹(B)`.
  have hFi : Integrable ((ball 0 1).indicator f) := hf.integrable_indicator measurableSet_ball
  have hFs : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (ball 0 1).indicator f y = 0 :=
    fun y hy ↦ indicator_of_notMem hy f
  obtain ⟨φ, hφ⟩ := exists_testFunction_tendsto_eLpNorm hΩ hFi
  have hφB (k : ℕ) : tsupport (φ k) ⊆ ball 0 1 := hΩ ▸ (φ k).tsupport_subset
  have hφi (k : ℕ) : Integrable (φ k) :=
    (φ k).continuous.integrable_of_hasCompactSupport (φ k).hasCompactSupport
  have hφs (k : ℕ) (y) (hy : y ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : φ k y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφB k h)
  -- Their potentials converge in `W^{1,1}(B)`, so the Poisson integrals of their traces converge
  -- at every point.
  have hex (k : ℕ) := exists_w1p_value_gradient_ae_eq_newtonianKernel_convolution
    (memLp_one_iff_integrable.2 (hφi k)) (φ k).hasCompactSupport hb
  choose wφ hwφ _ using hex
  have hwlim := tendsto_of_value_ae_eq_newtonianKernel_convolution hΩ hφi hFi hφs hFs hφ hwφ hw
  -- The Green and Newtonian potentials converge in `L¹(B)`, so almost everywhere along a
  -- subsequence.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_setIntegral_ballGreenKernel_mul_sub_convolution hφi hFi hφs hFs
      hφ)).exists_seq_tendsto_ae
  -- For the test functions the identity holds at every point; pass to the limit.
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx hxB
  have hlimP := ((tendsto_ballPoissonIntegral_frontierTrace hΩ hL hb hwlim x).comp
    hns.tendsto_atTop).neg.congr fun j ↦
      (setIntegral_ballGreenKernel_mul_sub_eq_neg_ballPoissonIntegral hΩ hL hb
        (φ (ns j)).continuous (hφB (ns j)) (hwφ (ns j)) hxB).symm
  have heq := tendsto_nhds_unique hx hlimP
  have hfF : ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * f y =
      ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * (ball 0 1).indicator f y :=
    setIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [indicator_of_mem hy]
  rw [hfF]
  linarith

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

end PDE

end TauCeti
