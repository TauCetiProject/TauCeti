/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.TrajectoryOperator.Hyperbolic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy
import TauCeti.Topology.VectorBundle.Coordinates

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

For `V = -∇f` more is true. Since `f` decreases strictly along a nonconstant trajectory, the
constant path is the only trajectory in `P^{1,p}(x, x)`, for every critical point `x` of `f` and
every metric. If `x` is nondegenerate, `f` is `C²` and the metric is `C¹`, then `x` is a hyperbolic
zero of `-∇f`. So the trajectories from a nondegenerate critical point to itself are cut out
transversely by the trajectory section for every `C¹` metric. In transversality arguments for
gradient trajectories, where the metric is perturbed along a nonconstant trajectory, constant
trajectories need no perturbation.

The proof computes in the product tube `(s, v) ↦ (s, φ⁻¹ v)` given by a chart `φ` centred at `x`, in
which the linearized equation has constant coefficients. The transformation law of the derivative of
the section at a zero transfers the result to all tubes.

## Main definitions

* `TauCeti.SobolevPathSpace.const`: the constant path, as an element of `P^{1,p}(x, x)`.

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

/-- The preferred chart at `x`, centred at `x`, as a partial diffeomorphism. -/
private def centredChart : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞ :=
  (chartAt H x).centeredPartialDiffeomorph (IsManifold.chart_mem_maximalAtlas x) x

private theorem mem_centredChart_source : x ∈ (centredChart J x).source := by
  simp [centredChart]

private theorem centredChart_self : centredChart J x x = 0 :=
  (chartAt H x).centeredPartialDiffeomorph_self _ x

private theorem zero_mem_centredChart_target : (0 : E) ∈ (centredChart J x).target :=
  centredChart_self J x ▸ (centredChart J x).map_source (mem_centredChart_source J x)

private theorem centredChart_symm_zero : (centredChart J x).symm 0 = x := by
  have h := (centredChart J x).left_inv (mem_centredChart_source J x)
  rwa [show (centredChart J x).toPartialEquiv x = 0 from centredChart_self J x] at h

/-- The **product tube** around the constant path at `x`: the map `(s, v) ↦ (s, φ⁻¹ v)`, for the
preferred chart `φ` at `x`, translated so that `φ x = 0`. -/
private def constPathTube : OpenPartialHomeomorph (ℝ × E) (ℝ × N) :=
  (OpenPartialHomeomorph.refl ℝ).prod (centredChart J x).toOpenPartialHomeomorph.symm

private theorem coe_constPathTube :
    ⇑(constPathTube J x) = Prod.map id (centredChart J x).symm := by
  ext z <;> simp [constPathTube]

private theorem mem_constPathTube_source {z : ℝ × E} :
    z ∈ (constPathTube J x).source ↔ z.2 ∈ (centredChart J x).target := by
  simp [constPathTube]

/-- The core of the product tube at `x` is the constant path at `x`. -/
private theorem constPathTube_mk_zero (s : ℝ) : constPathTube J x (s, 0) = (s, x) := by
  rw [coe_constPathTube]
  exact congrArg (Prod.mk s) (centredChart_symm_zero J x)

/-- The product tube at `x` is a tube from `x` to `x`. -/
private theorem isPathTube_constPathTube : IsPathTube J x x (constPathTube J x) := by
  have hmem (s : ℝ) : (s, (0 : E)) ∈ (constPathTube J x).source :=
    (mem_constPathTube_source J x).2 (zero_mem_centredChart_target J x)
  refine ⟨fun _ ↦ by simp [coe_constPathTube], ?_, ?_, hmem, 0, 0, ⟨le_rfl, fun s v ↦ ?_,
    fun _ ↦ ?_, hmem 0, hmem 0⟩, congrArg Prod.snd (constPathTube_mk_zero J x 0),
    congrArg Prod.snd (constPathTube_mk_zero J x 0)⟩
  · rw [coe_constPathTube]
    exact contMDiffOn_fst.prodMk ((centredChart J x).symm.contMDiffOn.comp contMDiffOn_snd
      fun _ hz ↦ (mem_constPathTube_source J x).1 hz)
  · refine (contMDiffOn_fst.prodMk ((centredChart J x).contMDiffOn.comp contMDiffOn_snd
      fun z hz ↦ ?_)).congr fun z _ ↦ ?_
    · simpa [constPathTube, PartialDiffeomorph.toOpenPartialHomeomorph_source] using hz
    · simp [constPathTube]
  · simp only [mem_constPathTube_source]
  · rw [coe_constPathTube]
    rfl

/-- A vector field independent of time does not depend on the time in the product tube either. -/
private theorem pathTubeField_constPathTube (V : (n : N) → TangentSpace J n) (s t : ℝ) {v : E}
    (hv : v ∈ (centredChart J x).target) :
    pathTubeField J (constPathTube J x) (fun _ ↦ V) (s, v) =
      pathTubeField J (constPathTube J x) (fun _ ↦ V) (t, v) := by
  have h := isPathTube_constPathTube J x
  have hmem (r : ℝ) : (r, v) ∈ (constPathTube J x).source := (mem_constPathTube_source J x).2 hv
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) J (centredChart J x).symm v :=
    (centredChart J x).symm.mdifferentiableAt (by simp) hv
  -- The derivative of the tube at `(r, v)` is `id × d(φ⁻¹)` at `v`, for every time `r`.
  have hd (r : ℝ) (w : E) :
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) (constPathTube J x) (r, v) (1, w) =
        ((1 : ℝ), mfderiv 𝓘(ℝ, E) J (centredChart J x).symm v w) := by
    rw [coe_constPathTube, mfderiv_prodMap mdifferentiableAt_id hsymm, mfderiv_id]
    rfl
  refine h.pathTubeField_eq_of_mfderiv_apply_eq (hmem s) (t := 1) ?_
  have ht := h.mfderiv_apply_pathTubeField (X := fun _ ↦ V) (hmem t)
  rw [hd, timeDependentSuspensionField_def] at ht
  rw [hd, timeDependentSuspensionField_def, coe_constPathTube]
  rw [coe_constPathTube] at ht
  exact ht

end Tube

/-! ### The constant path -/

namespace SobolevPathSpace

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) (x : N)

/-- The **constant path** at `x`, as a Sobolev path from `x` to `x`. -/
def const : SobolevPathSpace J hp x x :=
  (isPathTube_constPathTube J x).core hp

/-- The constant path at `x`, as a function, has the value `x` at every time. -/
@[simp]
theorem coe_const : ⇑(const J hp x) = fun _ ↦ x := by
  ext s
  simp [const, constPathTube_mk_zero]

/-- A Sobolev path is the constant path exactly when all its values are `x`. -/
theorem eq_const_iff {β : SobolevPathSpace J hp x x} : β = const J hp x ↔ ∀ s, β s = x :=
  ⟨fun h s ↦ by rw [h, coe_const], fun h ↦ ext fun s ↦ by rw [h, coe_const]⟩

end SobolevPathSpace

/-! ### Regularity of the constant trajectory -/

section Hyperbolic

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {x : N} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hp : p ≠ (⊤ : ℝ≥0∞)} {V : (n : N) → TangentSpace J n}

omit [J.Boundaryless] [IsManifold J ∞ N] in
/-- The derivative of a map on the path space at a path is bijective exactly when its derivative in
the chart of a tube is. -/
private theorem IsPathTube.bijective_mvfderiv_iff {y : N} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (g : SobolevPathSpace J hp x y → F) :
    Bijective (mvfderiv 𝓘(ℝ, SobolevPath p E) g β) ↔
      Bijective (fderiv ℝ (g ∘ (h.sobolevChart hp).symm) (h.sobolevChart hp β)) := by
  obtain ⟨e, he, heq⟩ := h.exists_mem_atlas_toPartialEquiv_eq (hp := hp)
  rw [← heq] at hβ ⊢
  have he' : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, SobolevPath p E) 1 (SobolevPathSpace J hp x y) :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hcomp : ⇑(mvfderiv 𝓘(ℝ, SobolevPath p E) g β) = fderiv ℝ (g ∘ e.symm) (e β) ∘
      mfderiv 𝓘(ℝ, SobolevPath p E) 𝓘(ℝ, SobolevPath p E) e β :=
    funext (mvfderiv_apply_eq_fderiv_comp_symm he' hβ g)
  rw [hcomp]
  exact Bijective.of_comp_iff _ (isInvertible_mfderiv_chart he' hβ).bijective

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
      filter_upwards [(centredChart J x).open_target.mem_nhds (zero_mem_centredChart_target J x)]
        with w hw using pathTubeField_constPathTube J x V s 0 hw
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
    h₀.core_mem_sobolevChart_source
  have hbij := bijective_fderiv_trajectorySection_constPathTube (hp := hp) hV hx hhyp
  rw [← h₀.sobolevChart_core (hp := hp)] at hbij
  have hzero : h₀.trajectorySection hp (fun _ ↦ V) (SobolevPathSpace.const J hp x) = 0 := by
    rw [h₀.trajectorySection_const_eq_zero_iff hV hx hx hc₀]
    simpa using hx
  -- The two tubes are exchanged by the transition maps of the bundle of `Lᵖ` fields.
  rw [← h.bijective_mvfderiv_iff hc, h₀.mvfderiv_trajectorySection_eq_coordChange_comp
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) hx hx h (hV.comp contMDiff_snd) hc₀ hc hzero,
    ContinuousLinearMap.coe_comp]
  refine Bijective.comp ?_ ((h₀.bijective_mvfderiv_iff hc₀ _).2 hbij)
  have hbase (i : {Θ // IsPathTube J x x Θ}) :
      (SobolevPathSpace.lpBundleCore J hp x x).baseSet i = (i.property.sobolevChart hp).source :=
    SobolevPathSpace.lpBundleCore_localTriv_baseSet i
  exact VectorBundleCore.coordChange_bijective _ (by rwa [hbase]) (by rwa [hbase])

/-- **The constant trajectory at a hyperbolic zero is isolated.** Let `V` be a `C¹` vector field on
a manifold without boundary, vanishing at `x`, whose linearization at `x` has no complex eigenvalue
with real part zero. Near the constant path, in the topology of the space of Sobolev paths from `x`
to `x`, the constant path is the only integral curve of `V`. -/
theorem SobolevPathSpace.eventually_isMIntegralCurve_iff_eq_const :
    ∀ᶠ β : SobolevPathSpace J hp x x in 𝓝 (SobolevPathSpace.const J hp x),
      IsMIntegralCurve β V ↔ β = SobolevPathSpace.const J hp x := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have h := isPathTube_constPathTube J x
  have hc : const J hp x ∈ (h.sobolevChart hp).source := h.core_mem_sobolevChart_source
  have hconst : IsMIntegralCurve (const J hp x) V := by simpa using hx
  have hbij := h.bijective_fderiv_trajectorySection_comp_symm_const hV hx hhyp hc
  have hC := (h.contDiffOn_trajectorySection_comp_symm (hp := hp) (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl) hx hx le_rfl (hV.comp contMDiff_snd)).contDiffAt
      (h.isOpen_sobolevChart_target.mem_nhds ((h.sobolevChart hp).map_source hc))
  -- By the inverse function theorem the section is injective near the constant path.
  let D := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hd' : HasStrictFDerivAt (h.trajectorySection hp (fun _ ↦ V) ∘ (h.sobolevChart hp).symm)
      (D : SobolevPath p E →L[ℝ] _) (h.sobolevChart hp (const J hp x)) := by
    simpa only [D, ContinuousLinearEquiv.coe_ofBijective] using
      hC.hasStrictFDerivAt_fderiv one_ne_zero
  have hsrc := h.isOpen_sobolevChart_source.mem_nhds hc
  have hcont := ((h.contMDiffOn_sobolevChart (hp := hp)).contMDiffAt hsrc).continuousAt
  filter_upwards [hsrc, hcont.preimage_mem_nhds
    ((hd'.toOpenPartialHomeomorph _).open_source.mem_nhds
      hd'.mem_toOpenPartialHomeomorph_source)] with β hβ hβ'
  refine ⟨fun hβV ↦ (h.sobolevChart hp).injOn hβ hc ?_, fun hβc ↦ hβc ▸ hconst⟩
  refine (hd'.toOpenPartialHomeomorph _).injOn hβ' hd'.mem_toOpenPartialHomeomorph_source ?_
  rw [hd'.toOpenPartialHomeomorph_coe, comp_apply, comp_apply, (h.sobolevChart hp).left_inv hβ,
    (h.sobolevChart hp).left_inv hc, (h.trajectorySection_const_eq_zero_iff hV hx hx hβ).2 hβV,
    (h.trajectorySection_const_eq_zero_iff hV hx hx hc).2 hconst]

end Hyperbolic

/-! ### Negative gradient trajectories -/

section Gradient

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] [RiemannianBundle (fun n : N ↦ TangentSpace J n)]
  {x : N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ (⊤ : ℝ≥0∞)} {f : N → ℝ}

/-- **The constant path is the only negative gradient trajectory from a critical point to itself**,
among the Sobolev paths: `f` decreases strictly along every other trajectory. The critical point may
be degenerate. -/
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
