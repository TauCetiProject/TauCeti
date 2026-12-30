/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Path.Constant
public import TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.TrajectoryOperator.Hyperbolic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy

/-!
# Constant trajectories in the space of Sobolev paths

Let `V` be a `C¹` vector field on a manifold `N` without boundary, vanishing at `x`. The constant
path at `x` is a trajectory of `V`, and an element `TauCeti.SobolevPathSpace.const` of the Banach
manifold `P^{1,p}(x, x)` of Sobolev paths from `x` to `x`, `1 ≤ p < ∞`. This file shows that it is a
regular zero of the trajectory section `β ↦ β' - V(β)` when `x` is a **hyperbolic** zero of `V`,
that is, when no complex eigenvalue of the linearization of `V` at `x` has real part zero: in every
tube around the constant path, the derivative of the section is a bijection from `W^{1,p}(ℝ, E)`
onto `Lᵖ(ℝ, E)`. Consequently the constant path is isolated among the trajectories of `V` in
`P^{1,p}(x, x)`.

For `V = -∇f` more is true. The function `f` is nonincreasing along a trajectory, and constant along
it only if the trajectory is constant, so no nonconstant trajectory has the same limit at both ends.
Hence the constant path is the only trajectory in `P^{1,p}(x, x)`, for every critical point `x` of a
differentiable function `f` and every metric. If `x` is nondegenerate, `f` is `C²` and the metric is
`C¹`, then `x` is a hyperbolic zero of `-∇f`. So the trajectories from a nondegenerate critical
point to itself are cut out transversely by the trajectory section for every `C¹` metric. In
transversality arguments for gradient trajectories, where the metric is perturbed along a
nonconstant trajectory, constant trajectories need no perturbation.

The proof computes in the product tube `TauCeti.constPathTube` given by a chart `φ` centred at `x`,
`(s, v) ↦ (s, φ⁻¹ v)`, in which the linearized equation has constant coefficients. The derivative of
the section at a zero is bijective in every tube if it is in one
(`TauCeti.IsPathTube.bijective_fderiv_trajectorySection_comp_symm_iff`), and a zero with bijective
derivative is isolated (`TauCeti.IsPathTube.eventually_trajectorySection_eq_zero_iff_eq`).

## Main results

* `TauCeti.IsPathTube.bijective_fderiv_trajectorySection_comp_symm_const`: the derivative of the
  trajectory section at the constant path at a hyperbolic zero is bijective.
* `TauCeti.SobolevPathSpace.eventually_isMIntegralCurve_iff_eq_const`: the constant path at a
  hyperbolic zero is isolated among the trajectories.
* `TauCeti.SobolevPathSpace.isMIntegralCurve_neg_mgradient_iff_eq_const`: the constant path is the
  only negative gradient trajectory from a critical point to itself.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.bijective_fderiv_trajectorySection_comp_symm_const`:
  at a nondegenerate critical point it is a regular zero of the trajectory section.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Sections 2.1
  and 2.3.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set TopologicalSpace TauCeti.WeakDerivStep
open TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

/-! ### The product tube around a constant path -/

section Tube

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] (x : N)

/-- A vector field independent of time does not depend on the time in the product tube either. -/
private theorem pathTubeField_constPathTube (V : (n : N) → TangentSpace J n) (s t : ℝ) {v : E}
    (hv : v ∈ (centeredChartAt J x).target) :
    pathTubeField J (constPathTube J x) (fun _ ↦ V) (s, v) =
      pathTubeField J (constPathTube J x) (fun _ ↦ V) (t, v) := by
  have h := isPathTube_constPathTube J x
  have hmem (r : ℝ) : (r, v) ∈ (constPathTube J x).source := (mem_constPathTube_source J x).2 hv
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) J (centeredChartAt J x).symm v :=
    (centeredChartAt J x).symm.mdifferentiableAt (by simp) hv
  -- The derivative of the tube at `(r, v)` is `id × d(φ⁻¹)` at `v`, for every time `r`.
  have hd (r : ℝ) (w : E) :
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) (constPathTube J x) (r, v) (1, w) =
        ((1 : ℝ), mfderiv 𝓘(ℝ, E) J (centeredChartAt J x).symm v w) := by
    rw [coe_constPathTube, mfderiv_prodMap mdifferentiableAt_id hsymm, mfderiv_id]
    -- The tangent spaces of the products are the products of the model spaces, on which
    -- `id.prodMap _` acts componentwise by definition. The rewriting lemma
    -- `ContinuousLinearMap.coe_prodMap'` does not apply, because it is stated for the product of
    -- the tangent spaces rather than for the tangent space of the product.
    rfl
  refine h.pathTubeField_eq_of_mfderiv_apply_eq (hmem s) (t := 1) ?_
  have ht := h.mfderiv_apply_pathTubeField (X := fun _ ↦ V) (hmem t)
  rw [hd, timeDependentSuspensionField_def] at ht
  rw [hd, timeDependentSuspensionField_def, coe_constPathTube]
  rw [coe_constPathTube] at ht
  exact ht

end Tube

/-! ### Regularity of the constant trajectory -/

section Hyperbolic

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {x : N} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hp : p ≠ (⊤ : ℝ≥0∞)} {V : (n : N) → TangentSpace J n}

variable (hV : ContMDiff J J.tangent 1 fun n ↦ (⟨n, V n⟩ : TangentBundle J N)) (hx : V x = 0)
  (hhyp : ∀ z : ℂ, Polynomial.aeval z (vectorFieldChartDerivative J V x).charpoly = 0 → z.re ≠ 0)
include hV hx hhyp

/-- In the product tube, the linearized trajectory section at the constant path has the constant
coefficient `-DV(x)`, so it is bijective at a hyperbolic zero. -/
private theorem bijective_fderiv_trajectorySection_constPathTube :
    Bijective (fderiv ℝ ((isPathTube_constPathTube J x).trajectorySection hp (fun _ ↦ V) ∘
      ((isPathTube_constPathTube J x).sobolevChart hp).symm) 0) := by
  have h := isPathTube_constPathTube J x
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, V z.2⟩ : TangentBundle J N) := hV.comp contMDiff_snd
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  set B := fderiv ℝ (fun w ↦ pathTubeField J (constPathTube J x) (fun _ ↦ V) (0, w)) 0
  have hB (s : ℝ) :
      fderiv ℝ (fun w ↦ pathTubeField J (constPathTube J x) (fun _ ↦ V) (s, w)) 0 = B :=
    Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [(centeredChartAt J x).open_target.mem_nhds
        (zero_mem_centeredChartAt_target J x)] with w hw
        using pathTubeField_constPathTube J x V s 0 hw
  -- The coefficient `B` is conjugate to the linearization of `V`, hence hyperbolic.
  obtain ⟨s, e, he⟩ := (h.eventually_atBot_exists_vectorFieldChartDerivative_apply_eq hX
    (.of_forall fun _ ↦ rfl) hx).exists
  have hchar : (B : E →ₗ[ℝ] E).charpoly = (vectorFieldChartDerivative J V x).charpoly := by
    rw [← LinearEquiv.charpoly_conj e.toLinearEquiv (B : E →ₗ[ℝ] E)]
    congr 1
    ext v
    have := he (e.symm v)
    rw [hB, e.apply_symm_apply] at this
    simpa [LinearEquiv.conj_apply] using this.symm
  obtain ⟨P, -, hBP, K, α, -, hα, hs, hu⟩ :=
    B.exists_projection_exponential_bounds_of_charpoly fun z hz ↦ hhyp z (hchar ▸ hz)
  have hAL := (memLp_top_const (μ := volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) (-B)).coeFn_toLp
  have hmem : (0 : SobolevPath p E) ∈ (h.sobolevChart hp).target :=
    h.mem_sobolevChart_target.2 fun s ↦ by simpa using h.mk_zero_mem s
  rw [(h.hasStrictFDerivAt_trajectorySection_comp_symm (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl) hx hx hX hmem (hAL.trans (.of_forall fun s ↦ by
      simp [hB]))).hasFDerivAt.fderiv]
  exact bijective_trajectoryOperator_of_dichotomy hs hu hα hAL hp hBP

/-- **The constant trajectory at a hyperbolic zero is regular.** Let `V` be a `C¹` vector field on a
manifold without boundary, vanishing at `x`, whose linearization at `x` has no complex eigenvalue
with real part zero. In every tube containing the constant path at `x`, the derivative at this path
of the trajectory section `β ↦ β' - V(β)` is a bijection from `W^{1,p}(ℝ, E)` onto `Lᵖ(ℝ, E)`. -/
theorem IsPathTube.bijective_fderiv_trajectorySection_comp_symm_const
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x x Θ)
    (hc : SobolevPathSpace.const J hp x ∈ (h.sobolevChart hp).source) :
    Bijective (fderiv ℝ (h.trajectorySection hp (fun _ ↦ V) ∘ (h.sobolevChart hp).symm)
      (h.sobolevChart hp (SobolevPathSpace.const J hp x))) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have h₀ := isPathTube_constPathTube J x
  have hc₀ : SobolevPathSpace.const J hp x ∈ (h₀.sobolevChart hp).source :=
    SobolevPathSpace.core_constPathTube J hp x ▸ h₀.core_mem_sobolevChart_source
  have hbij := bijective_fderiv_trajectorySection_constPathTube (hp := hp) hV hx hhyp
  rw [← h₀.sobolevChart_core (hp := hp), SobolevPathSpace.core_constPathTube] at hbij
  have hzero : h₀.trajectorySection hp (fun _ ↦ V) (SobolevPathSpace.const J hp x) = 0 := by
    rw [h₀.trajectorySection_const_eq_zero_iff hV hx hx hc₀]
    simpa using hx
  exact (h₀.bijective_fderiv_trajectorySection_comp_symm_iff (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl) hx hx h (hV.comp contMDiff_snd) hc₀ hc hzero).2 hbij

/-- **The constant trajectory at a hyperbolic zero is isolated.** Let `V` be a `C¹` vector field on
a manifold without boundary, vanishing at `x`, whose linearization at `x` has no complex eigenvalue
with real part zero. Near the constant path, in the topology of the space of Sobolev paths from `x`
to `x`, the constant path is the only integral curve of `V`. -/
theorem SobolevPathSpace.eventually_isMIntegralCurve_iff_eq_const :
    ∀ᶠ β : SobolevPathSpace J hp x x in 𝓝 (SobolevPathSpace.const J hp x),
      IsMIntegralCurve β V ↔ β = SobolevPathSpace.const J hp x := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have h := isPathTube_constPathTube J x
  have hc : const J hp x ∈ (h.sobolevChart hp).source :=
    core_constPathTube J hp x ▸ h.core_mem_sobolevChart_source
  have hzero : h.trajectorySection hp (fun _ ↦ V) (const J hp x) = 0 :=
    (h.trajectorySection_const_eq_zero_iff hV hx hx hc).2 (by simpa using hx)
  have hsrc := h.isOpen_sobolevChart_source.mem_nhds hc
  filter_upwards [hsrc, h.eventually_trajectorySection_eq_zero_iff_eq (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl) hx hx (hV.comp contMDiff_snd) hc hzero
    (h.bijective_fderiv_trajectorySection_comp_symm_const hV hx hhyp hc)] with β hβ hβ'
  rw [← h.trajectorySection_const_eq_zero_iff hV hx hx hβ, hβ']

end Hyperbolic

/-! ### Negative gradient trajectories -/

section Gradient

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] [RiemannianBundle (fun n : N ↦ TangentSpace J n)]
  {x : N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ (⊤ : ℝ≥0∞)} {f : N → ℝ}

/-- **The constant path is the only negative gradient trajectory from a critical point to itself**,
among the Sobolev paths. Here `f` only needs to be differentiable, and the critical point may be
degenerate: `f` is nonincreasing along a trajectory, and constant along it only if the trajectory is
constant, so no nonconstant trajectory has the same limit at both ends. -/
theorem SobolevPathSpace.isMIntegralCurve_neg_mgradient_iff_eq_const
    (hf : MDifferentiable J 𝓘(ℝ) f) (hx : x ∈ criticalPoints J f)
    {β : SobolevPathSpace J hp x x} :
    IsMIntegralCurve β (-mgradient J f) ↔ β = SobolevPathSpace.const J hp x := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  refine ⟨fun hβ ↦ (eq_const_iff J hp x).2 fun s ↦ ?_, ?_⟩
  · refine hβ.apply_eq_of_tendsto_atTop_of_tendsto_atBot (f := -f) (fun t ↦ (hf _).neg)
      (fun t ht ↦ ?_) (hf x).neg.continuousAt β.tendsto_atTop β.tendsto_atBot s
    rw [Pi.neg_apply, neg_ne_zero] at ht
    rw [mvfderiv_neg, Pi.neg_apply, neg_apply, map_neg, neg_neg]
    exact mvfderiv_apply_mgradient_pos_iff.2 (mgradient_eq_zero_iff.not.1 ht)
  · rintro rfl
    simpa using hx

variable [IsContMDiffRiemannianBundle J 1 E (fun n : N ↦ TangentSpace J n)]

/-- **The constant trajectory at a nondegenerate critical point is regular for every `C¹`
metric.** Let `f` be a `C²` function on a manifold without boundary and `x` a nondegenerate critical
point. In every tube containing the constant path at `x`, the derivative at this path of the
trajectory section of `-∇f` is a bijection from `W^{1,p}(ℝ, E)` onto `Lᵖ(ℝ, E)`. -/
theorem IsManifoldNondegenerateCriticalPoint.bijective_fderiv_trajectorySection_comp_symm_const
    (hx : IsManifoldNondegenerateCriticalPoint J f x) (hf : ContMDiff J 𝓘(ℝ) 2 f)
    {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x x Θ)
    (hc : SobolevPathSpace.const J hp x ∈ (h.sobolevChart hp).source) :
    Bijective (fderiv ℝ
      (h.trajectorySection hp (fun _ ↦ -mgradient J f) ∘ (h.sobolevChart hp).symm)
      (h.sobolevChart hp (SobolevPathSpace.const J hp x))) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := .of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun n : N ↦ TangentSpace J n) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  exact h.bijective_fderiv_trajectorySection_comp_symm_const (contMDiff_neg_mgradient_one hf)
    (by simpa using hx.mem_criticalPoints)
    (fun _ ↦ hx.re_ne_zero_of_aeval_charpoly_neg_mgradient (mdifferentiable_mgradient hf x)) hc

end Gradient

end TauCeti
