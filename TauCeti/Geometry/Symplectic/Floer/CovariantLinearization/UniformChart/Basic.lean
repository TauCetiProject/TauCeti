/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Frame.Chart
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.FiberCoordinate
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart.ZeroSection
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Charts along a map with uniform coefficients for the Floer equation

Let `(K, J)` be Floer data over an open set `U` of the plane, with values in a manifold `M` with a
two-form `σ`, and let `ρ` be a conformal weight on `U`, such as the cylindrical weight of a plane or
of a pair of pants. The maps near `u : U → M` are written as `z ↦ Φ z (ξ z)` in a chart
`Φ : U × F → M` along `u`, for functions `ξ : U → F` with values in a complex inner product space
`F`. To treat the Floer equation near `u` as an equation for `ξ` in the Sobolev space `W^{1,p}` of
the metric `ρ (ds² + dt²)`, the coefficients of the equation in the chart have to be `C¹` in the
fibre with bounds that are uniform over the noncompact domain `U`. This file defines charts with
this property and constructs them from exponential charts.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerChart`: a chart along `u`, on a ball of fixed radius in the fibre,
  with a uniform domain, frames with uniform bounds which are complex linear along `u`, and
  uniformly `C¹` coefficients.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerChart`:

* `congr`: only the values of `u` on `U` matter.
* `exists_pos_forall_norm_fiberChartFrame_bounds`: the derivatives along the fibres are uniformly
  bounded above and below for every continuous Riemannian metric.
* `contDiffOn_of_apply_eq`: the coordinate of a `Cⁿ` map in the chart is `Cⁿ` for `1 ≤ n ≤ ∞`.
* `orthonormalJet_add_eq_zero`: the coordinate of a solution of the Floer equation in the chart
  solves the equation in the chart.
* `fiberChartStructure_zero`, `norm_fiberChartStructure_zero_le_one`: along `u` the structure in the
  chart is multiplication by `i`, of norm at most `1`.
* `floerOperator_eq_zero`, `inv_sqrt_smul_fiberChartZerothOrder_zero`: if `u` solves the Floer
  equation, then so does the zero section, and the zeroth-order term vanishes there.
* `regularity`: for data with `K` of class `C²` and `J` of class `C¹` and a solution `u`, the chart
  satisfies the regularity hypotheses of the transversality theorems.
* `floerFrameConformalJetCoeff_eq`: if `σ` is nondegenerate, then along a solution `u` of the Floer
  equation the coefficients of the linearized operator are those of the linearization of the
  equation in the chart.

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_isFloerChart_of_forall_norm_iteratedFDeriv_le`: for smooth data `(K, J)`, nondegenerate
  `σ`, a smooth Riemannian metric on the compact manifold `M`, and a smooth complex linear frame `χ`
  along `u` which is uniformly bounded above and below, the exponential chart
  `Φ z y = exp_{u z} (χ z y)` is such a chart if in addition, on a ball `B(0, r)` whose radius does
  not depend on `z ∈ U`, the map `Φ z` is defined and injective, with invertible derivatives, and
  the coefficients of the equation are `C²` in the fibre, with fibre derivatives of order at most
  two bounded uniformly over `U`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.1 and 3.5, on the operator in exponential charts.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the operator in exponential charts along surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function Metric Set
  TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

section Definition

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Charts along a map with uniform coefficients for the Floer equation.** Let `U` be a subset of
the plane and `ρ` a weight on it. The family of maps `Φ z : F → M` is a chart along `u : U → M` on
the ball `B(0, r)` for the Floer data `(K, J)` if

* `Φ z 0 = u z`, and `Φ` is smooth on `U × B(0, r)`, injective with invertible derivatives on every
  fibre, and for every `ε > 0` the map `Φ z` reaches from `B(0, ε)` every `x` with `(u z, x) ∈ D`,
  for a neighbourhood `D` of the diagonal of `M` that does not depend on `z`;
* the derivatives of the maps `Φ z` on `B(0, r)` and their inverses are bounded, uniformly over `U`:
  they map the unit vectors of `F` into a compact set of nonzero tangent vectors of `M`;
* the derivative of `Φ z` at `0` is complex linear from `F` to `(T_{u z} M, J z)`;
* in the chart, the structure `J` (`TauCeti.Floer.fiberChartStructure`) and the zeroth-order term of
  the Floer equation (`TauCeti.SmoothTwoForm.fiberChartZerothOrder`), rescaled to the orthonormal
  frame of the metric `ρ (ds² + dt²)`, are `C¹` on `B(0, r)` uniformly over `U`
  (`TauCeti.IsUniformlyC1On`).

Only the values of `u` on `U` matter (`TauCeti.SmoothTwoForm.IsFloerChart.congr`). -/
structure IsFloerChart (σ : SmoothTwoForm I M) (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)) (u : ℝ × ℝ → M)
    (Φ : ℝ × ℝ → F → M) (r : ℝ) : Prop where
  /-- The radius of the chart is positive. -/
  pos : 0 < r
  /-- The chart is centred at `u`. -/
  apply_zero : ∀ z ∈ U, Φ z 0 = u z
  /-- The chart is jointly smooth over `U`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ) (U ×ˢ ball 0 r)
  /-- The derivatives of the chart along the fibres are isomorphisms. -/
  isInvertible : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible
  /-- The derivatives of the chart along the fibres and their inverses are uniformly bounded: the
  images of the unit vectors stay in a compact set of nonzero tangent vectors. For a Riemannian
  metric on `M` this says that `c⁻¹ ‖v‖ ≤ ‖Φ z'(y) v‖ ≤ c ‖v‖` for a constant `c`, if `M` is
  compact. -/
  exists_isCompact : ∃ 𝒦 : Set (TangentBundle I M), IsCompact 𝒦 ∧ (∀ w ∈ 𝒦, w.snd ≠ 0) ∧
    ∀ z ∈ U, ∀ y ∈ ball 0 r, ∀ v, ‖v‖ = 1 →
      (⟨Φ z y, fiberChartFrame I Φ z y v⟩ : TangentBundle I M) ∈ 𝒦
  /-- The chart is injective on every fibre. -/
  injOn : ∀ z ∈ U, InjOn (Φ z) (ball 0 r)
  /-- Every ball around the origin of the fibre reaches all points in a neighbourhood of `u` which
  is uniform over `U`. -/
  exists_isOpen : ∀ ε > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧
    ∀ z ∈ U, ∀ x, (u z, x) ∈ D → ∃ y ∈ ball 0 ε, Φ z y = x
  /-- The frame of the chart along `u` carries `i` to `J`. -/
  apply_I_smul : ∀ z ∈ U, ∀ v,
    J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v)
  /-- The structure `J` in the chart is uniformly `C¹`. -/
  isUniformlyC1On_structure : IsUniformlyC1On U (ball 0 r)
    (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ)
  /-- The zeroth-order term, rescaled by the weight, is uniformly `C¹`. -/
  isUniformlyC1On_zerothOrder : IsUniformlyC1On U (ball 0 r)
    fun z y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y

/-- A chart along `u` is a chart along every map which agrees with `u` on `U`. -/
theorem IsFloerChart.congr {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u u' : ℝ × ℝ → M}
    {Φ : ℝ × ℝ → F → M} {r : ℝ} (hΦ : IsFloerChart σ U ρ K J u Φ r)
    (h : EqOn u u' U) : IsFloerChart σ U ρ K J u' Φ r where
  __ := hΦ
  apply_zero z hz := (hΦ.apply_zero z hz).trans (h hz)
  exists_isOpen ε hε := by
    obtain ⟨D, hD, hdiag, hDΦ⟩ := hΦ.exists_isOpen ε hε
    exact ⟨D, hD, hdiag, fun z hz x hx ↦ hDΦ z hz x (by rwa [h hz])⟩

end Definition

section Basic

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {Φ : ℝ × ℝ → F → M} {r : ℝ}

/-- Over an open set `U`, the coordinate `ξ` of a `Cⁿ` map `v = Φ(·, ξ)` in a chart along `u`, with
values in the ball of the chart, is `Cⁿ`, for `1 ≤ n ≤ ∞`. -/
theorem IsFloerChart.contDiffOn_of_apply_eq
    (hΦ : IsFloerChart σ U ρ K J u Φ r) (hU : IsOpen U) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hn' : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n v U) {ξ : ℝ × ℝ → F}
    (hξ : ∀ z ∈ U, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z) :
    ContDiffOn ℝ n ξ U := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have := FiniteDimensional.completeSpace ℝ F
  have : IsManifold I n M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hn'
  intro z hz
  have hΦ₁ := hΦ.contMDiffOn.of_le hn'
  -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hΦ₁
  refine (contMDiffAt_of_eventually_apply_mk_eq hΦ₁ (hU.prod isOpen_ball)
    BoundarylessManifold.isInteriorPoint hn ?_ ?_ ?_
    (hv.contMDiffAt (hU.mem_nhds hz))).contDiffAt.contDiffWithinAt
  · simp only [uncurry_apply_pair]
    rw [← fiberChartFrame_def I Φ z (ξ z)]
    exact hΦ.isInvertible z hz _ (hξ z hz).1
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact (hΦ.injOn w hw).mono fun y hy ↦ hy.2
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact ⟨⟨hw, (hξ w hw).1⟩, (hξ w hw).2⟩

omit [FiniteDimensional ℂ F] in
/-- The coordinate `ξ` in a chart of a solution `v = Φ(·, ξ)` of the Floer equation, possibly for
other Hamiltonian terms than those of the chart, solves the equation in the chart, in the
orthonormal frame of the metric `ρ (ds² + dt²)`. -/
theorem IsFloerChart.orthonormalJet_add_eq_zero (hΦ : IsFloerChart σ U ρ K J u Φ r)
    (hρ : IsWeight U ρ) {Ks Kt : ℝ × ℝ → M → ℝ} {v : ℝ × ℝ → M} {ξ : ℝ × ℝ → F}
    (hξd : ContDiffOn ℝ 1 ξ U) (hξ : ∀ z ∈ U, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z) {z : ℝ × ℝ}
    (hz : z ∈ U)
    (hv : σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt v z = 0) :
    (orthonormalJet ρ ξ z).2.1 + fiberChartStructure
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z (ξ z)
          (orthonormalJet ρ ξ z).2.2 +
      (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt Φ z (ξ z) = 0 :=
  (σ.floerOperator_fiberChart_eq_zero_iff_orthonormalJet _ Ks Kt (hρ.pos z hz)
    ((hΦ.contMDiffOn.contMDiffAt ((hρ.isOpen.prod isOpen_ball).mem_nhds
      ⟨hz, (hξ z hz).1⟩)).mdifferentiableAt (by simp)) (hΦ.isInvertible z hz _ (hξ z hz).1)
    ((hξd.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero)).1 <|
  (σ.floerOperator_eq_zero_iff_of_eventuallyEq _ Ks Kt
    (eventually_of_mem (hρ.isOpen.mem_nhds hz) fun w hw ↦ (hξ w hw).2)).2 hv

omit [FiniteDimensional ℂ F] in
/-- For a continuous Riemannian metric on `M`, the derivatives of a chart with uniform coefficients
along the fibres are bounded above and below, uniformly over `U`. -/
theorem IsFloerChart.exists_pos_forall_norm_fiberChartFrame_bounds
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hΦ : IsFloerChart σ U ρ K J u Φ r) :
    ∃ a > 0, ∃ b > 0, ∀ z ∈ U, ∀ y ∈ ball 0 r, ∀ v,
      a * ‖v‖ ≤ ‖fiberChartFrame I Φ z y v‖ ∧ ‖fiberChartFrame I Φ z y v‖ ≤ b * ‖v‖ := by
  obtain ⟨𝒦, h𝒦, h0, hΦ𝒦⟩ := hΦ.exists_isCompact
  have hc : ContinuousOn (fun w : TangentBundle I M ↦ ‖w.snd‖) 𝒦 :=
    (continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).continuousOn
  obtain ⟨b, hb⟩ := h𝒦.exists_bound_of_continuousOn hc
  obtain ⟨a, ha⟩ := h𝒦.exists_bound_of_continuousOn (f := fun w ↦ ‖w.snd‖⁻¹)
    (hc.inv₀ fun w hw ↦ norm_ne_zero_iff.2 (h0 w hw))
  refine ⟨(|a| + 1)⁻¹, by positivity, |b| + 1, by positivity, fun z hz y hy v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- The bounds for the unit vector in the direction of `v` scale.
  have hw := hΦ𝒦 z hz y hy (‖v‖⁻¹ • v) (by simp [norm_smul, hv'.ne'])
  have hwn : ‖fiberChartFrame I Φ z y (‖v‖⁻¹ • v)‖ = ‖v‖⁻¹ * ‖fiberChartFrame I Φ z y v‖ := by
    rw [map_smul, norm_smul, norm_inv, norm_norm]
  have hpos : 0 < ‖fiberChartFrame I Φ z y v‖ :=
    norm_pos_iff.2 fun h ↦ h0 _ hw (by rw [map_smul, h, smul_zero])
  have h₁ := ha _ hw
  have h₂ := hb _ hw
  simp only [hwn, norm_inv, norm_mul, norm_norm, mul_inv, inv_inv] at h₁ h₂
  constructor
  · rw [inv_mul_le_iff₀ (by positivity), ← div_le_iff₀ hpos, div_eq_mul_inv]
    exact h₁.trans ((le_abs_self a).trans (by linarith))
  · rw [← div_le_iff₀ hv', div_eq_inv_mul]
    exact h₂.trans ((le_abs_self b).trans (by linarith))

/-- Along `u` the structure of the chart is multiplication by `i`. -/
theorem IsFloerChart.fiberChartStructure_zero
    (hΦ : IsFloerChart σ U ρ K J u Φ r) {z : ℝ × ℝ} (hz : z ∈ U) :
    fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0 =
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
  (fiberChartStructure_eq_iff _ (hΦ.isInvertible z hz 0 (mem_ball_self hΦ.pos))).2 fun v ↦
    (hΦ.apply_I_smul z hz v).trans (by simp)

omit [FiniteDimensional ℂ F] in
/-- Along `u` the structure of the chart has norm at most `1`. -/
theorem IsFloerChart.norm_fiberChartStructure_zero_le_one
    (hΦ : IsFloerChart σ U ρ K J u Φ r) {z : ℝ × ℝ} (hz : z ∈ U) :
    ‖fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0‖ ≤ 1 :=
  Floer.norm_fiberChartStructure_zero_le_one (hΦ.isInvertible z hz 0 (mem_ball_self hΦ.pos))
    (hΦ.apply_I_smul z hz)

omit [FiniteDimensional ℂ F] in
/-- The Floer operator vanishes at the zero section of a chart along a solution `u` of the Floer
equation on an open set `U`. That `u` is differentiable follows from the smoothness of the chart. -/
theorem IsFloerChart.floerOperator_eq_zero (hΦ : IsFloerChart σ U ρ K J u Φ r) (hU : IsOpen U)
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (z : ℝ × ℝ) (hz : z ∈ U) :
    σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0) z = 0 := by
  have hΦu : u =ᶠ[𝓝 z] fun z ↦ Φ z 0 :=
    eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (hΦ.apply_zero w hw).symm
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ Φ z 0) z :=
    ((hΦ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds
      ⟨hz, mem_ball_self hΦ.pos⟩)).mdifferentiableAt (by simp)).comp z
        (f := fun z : ℝ × ℝ ↦ (z, (0 : F))) (by fun_prop : DifferentiableAt ℝ
          (fun z : ℝ × ℝ ↦ (z, (0 : F))) z).mdifferentiableAt
  exact (σ.floerOperator_eq_zero_iff_of_eventuallyEq _ _ _ hΦu).1
    ((σ.floerOperator_eq_zero_iff J _ _ (hd.congr_of_eventuallyEq hΦu)).2 (hu z hz))

omit [FiniteDimensional ℂ F] in
/-- The rescaled zeroth-order term of the Floer equation vanishes at the zero section of a chart
along a solution `u` of the Floer equation on an open set `U`. -/
theorem IsFloerChart.inv_sqrt_smul_fiberChartZerothOrder_zero (hΦ : IsFloerChart σ U ρ K J u Φ r)
    (hU : IsOpen U)
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    (√(ρ z))⁻¹ • σ.fiberChartZerothOrder (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z 0 = 0 :=
  SmoothTwoForm.inv_sqrt_smul_fiberChartZerothOrder_zero
    (hΦ.isInvertible z hz 0 (mem_ball_self hΦ.pos)) (hΦ.floerOperator_eq_zero hU hu z hz)

omit [FiniteDimensional ℂ F] in
/-- **The data in a chart along a solution satisfy the regularity hypotheses of the transversality
theorems.** Let `σ` be nondegenerate, let `K` be of class `C²` and `J` of class `C¹` over the open
set `U`, and let `Φ` be a chart with uniform coefficients along a solution `u` of the Floer equation
on `U`. Then the structure `J` and the Hamiltonian fields of the components of `K` are
differentiable along the zero section, which solves the Floer equation; the chart is `C²` with
coefficients uniformly `C¹`; and the component `K_s` is differentiable at the points of the
chart. -/
theorem IsFloerChart.regularity (hΦ : IsFloerChart σ U ρ K J u Φ r) (hU : IsOpen U)
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target)) :
    let J' := fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap
    let Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1
    let Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I
    (∀ z ∈ U, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J' z x)) (Φ z 0)) ∧
    (∀ z ∈ U, MDiffAt (T% (σ.hamiltonianVectorField (Ks z))) (Φ z 0)) ∧
    (∀ z ∈ U, MDiffAt (T% (σ.hamiltonianVectorField (Kt z))) (Φ z 0)) ∧
    (∀ z ∈ U, σ.floerOperator J' Ks Kt (fun w ↦ Φ w 0) z = 0) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I ((1 : ℕ) + 1) (uncurry Φ) (U ×ˢ ball 0 r) ∧
    IsUniformlyContDiffOn 1 U (ball 0 r) (fiberChartStructure J' Φ) ∧
    IsUniformlyContDiffOn 1 U (ball 0 r)
      (fun z y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder J' Ks Kt Φ z y) ∧
    ∀ z ∈ U, ∀ y ∈ ball (0 : F) r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y) := by
  have hslice (z : ℝ × ℝ) (y : M) : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) 2
      (fun y : M ↦ (z, y)) y := contMDiffAt_const.prodMk contMDiffAt_id
  exact ⟨fun z hz ↦ (contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (n := 1)
      (hJ _) hz).mdifferentiableAt one_ne_zero,
    fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation (hK z hz _ 1),
    fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation (hK z hz _ Complex.I),
    hΦ.floerOperator_eq_zero hU hu, hΦ.contMDiffOn.of_le (by simp),
    isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_structure,
    isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_zerothOrder,
    fun z hz y _ ↦ ((hK z hz _ 1).comp _ (hslice z _)).mdifferentiableAt two_ne_zero⟩

/-- Let `σ` be nondegenerate, let `K` be of class `C²` and `J` of class `C¹` over the open set `U`,
and let `u` solve the Floer equation on `U`. Then the coefficients of the linearized Floer operator
along `u`, computed with a torsion-free connection in the frame of a chart along `u` with uniform
coefficients, are those of the linearization at the zero section of the Floer equation in the
chart. -/
theorem IsFloerChart.floerFrameConformalJetCoeff_eq
    (hΦ : IsFloerChart σ U ρ K J u Φ r) (hU : IsOpen U)
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    σ.floerFrameConformalJetCoeff cov ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
      (fun z ↦ fiberChartFrame I Φ z 0) z =
    firstOrderJetCoeff
      (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0)
      (fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y) 0) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hΦ.pos
  rw [floerFrameConformalJetCoeff_def, hΦ.fiberChartStructure_zero hz,
    fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff _ _ _ _ _ htor
      ((hΦ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds
        ⟨hz, h0⟩)).of_le (by simp))
      (eventually_of_mem (isOpen_ball.mem_nhds h0) (hΦ.isInvertible z hz))
      ((contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (n := 1)
        (hJ _) hz).mdifferentiableAt one_ne_zero)
      (hσ.mdifferentiableAt_hamiltonianVectorField_perturbation (hK z hz _ 1))
      (hσ.mdifferentiableAt_hamiltonianVectorField_perturbation (hK z hz _ Complex.I))
      (hΦ.floerOperator_eq_zero hU hu z hz)]

end Basic

/-- If a frame at `x` carries `i` to `J` and agrees in the tangent bundle with a frame at `x'`, then
so does the latter. -/
private theorem apply_eq_apply_I_smul_of_mk_eq {E G M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {J : ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {x x' : M}
    {χ : F →L[ℝ] TangentSpace I x} {χ' : F →L[ℝ] TangentSpace I x'}
    (h : ∀ v, (⟨x', χ' v⟩ : TangentBundle I M) = ⟨x, χ v⟩)
    (hJ : ∀ v, J x (χ v) = χ (Complex.I • v)) (v : F) : J x' (χ' v) = χ' (Complex.I • v) := by
  obtain rfl : x' = x := congrArg TotalSpace.proj (h 0)
  have h' (v : F) : χ' v = χ v := TotalSpace.mk_injective (F := E) x' (h v)
  rw [h', h', hJ]

section Coefficients

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {Φ : ℝ × ℝ → F → M} {r C : ℝ}

/-- For `J` smooth over an open set `U`, the structure `J` read in a smooth fibre chart with
invertible derivatives is uniformly `C¹` if it is `C²` in the fibre, with fibre derivatives of order
at most two bounded uniformly over `U`. -/
private theorem isUniformlyC1On_fiberChartStructure (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ) (U ×ˢ ball 0 r))
    (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (hA : ∀ z ∈ U, ∀ y ∈ ball 0 r, ContDiffAt ℝ 2
      (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z) y ∧
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k
        (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z) y‖ ≤ C) :
    IsUniformlyC1On U (ball 0 r)
      (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have h := IsUniformlyC1On.smul_of_norm_iteratedFDeriv_le (w := fun _ ↦ 1) (C := C)
    (H := fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ) hU
    isOpen_ball (convex_ball (0 : F) r) continuousOn_const
    (fun q hq ↦ (contDiffAt_uncurry_fiberChartStructure (m := 1) (n := 2) _
      ((hΦ.contMDiffAt ((hU.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
      one_add_one_eq_two.le (hi q.1 hq.1 q.2 hq.2)
      ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ _)
        (hU.mem_nhds hq.1)).of_le (by simp))).contDiffWithinAt)
    (by simpa only [one_smul] using fun z hz y hy ↦ (hA z hz y hy).1)
    (by simpa only [one_smul] using fun z hz y hy ↦ (hA z hz y hy).2 1 one_le_two)
    (by simpa only [one_smul] using fun z hz y hy ↦ (hA z hz y hy).2 2 le_rfl)
  simpa only [one_smul] using h

/-- For `σ` nondegenerate and `K` and `J` smooth over `U`, the zeroth-order term of the Floer
equation in a smooth fibre chart with invertible derivatives, rescaled by the weight, is uniformly
`C¹` if it is `C²` in the fibre, with fibre derivatives of order at most two bounded uniformly
over `U`. -/
private theorem isUniformlyC1On_fiberChartZerothOrder (hρ : IsWeight U ρ) (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ) (U ×ˢ ball 0 r))
    (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (hG : ∀ z ∈ U, ∀ y ∈ ball 0 r,
      let G := fun y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y
      ContDiffAt ℝ 2 G y ∧ ∀ k ≤ 2, ‖iteratedFDeriv ℝ k G y‖ ≤ C) :
    IsUniformlyC1On U (ball 0 r)
      fun z y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hX (v : ℂ) {z : ℝ × ℝ} (hz : z ∈ U) (x : M) :=
    hσ.contMDiffAt_hamiltonianVectorField_perturbation ((hK z hz x v).of_le (by simp))
  exact .smul_of_norm_iteratedFDeriv_le hρ.isOpen isOpen_ball (convex_ball (0 : F) r)
    (hρ.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne')
    (fun q hq ↦ (σ.contDiffAt_uncurry_fiberChartZerothOrder (m := 1) (n := 2) _ _ _
      ((hΦ.contMDiffAt ((hρ.isOpen.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
      one_add_one_eq_two.le (hi q.1 hq.1 q.2 hq.2)
      ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ _) (hρ.isOpen.mem_nhds hq.1)).of_le
        (by simp))
      (hX 1 hq.1 _) (hX Complex.I hq.1 _)).contDiffWithinAt)
    (fun z hz y hy ↦ (hG z hz y hy).1) (fun z hz y hy ↦ (hG z hz y hy).2 1 one_le_two)
    fun z hz y hy ↦ (hG z hz y hy).2 2 le_rfl

end Coefficients

section Existence

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

omit [FiniteDimensional ℂ F] [I.Boundaryless] [T2Space M] in
/-- For a continuous Riemannian metric on a compact manifold, bounds above and below for the
derivatives of a family of maps along the fibres confine the images of the unit vectors to a compact
set of nonzero tangent vectors. -/
private theorem exists_isCompact_of_norm_fiberChartFrame_bounds
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
    {Φ : ℝ × ℝ → F → M} {r a b : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ U, ∀ y ∈ ball 0 r, ∀ v, ‖v‖ = 1 →
      a ≤ ‖fiberChartFrame I Φ z y v‖ ∧ ‖fiberChartFrame I Φ z y v‖ ≤ b) :
    ∃ 𝒦 : Set (TangentBundle I M), IsCompact 𝒦 ∧ (∀ w ∈ 𝒦, w.snd ≠ 0) ∧
      ∀ z ∈ U, ∀ y ∈ ball 0 r, ∀ v, ‖v‖ = 1 →
        (⟨Φ z y, fiberChartFrame I Φ z y v⟩ : TangentBundle I M) ∈ 𝒦 := by
  refine ⟨_, (isCompact_setOf_norm_le_bundle (F := E) (V := fun x : M ↦ TangentSpace I x)
      (r := fun _ ↦ b) continuous_const).inter_left
    (isClosed_le (continuous_const (y := a)) (continuous_norm_bundle _ _)), fun w hw h0 ↦ ?_, h⟩
  have h' := hw.1
  rw [mem_ofPred_eq, h0, norm_zero] at h'
  linarith

/-- **Exponential charts have uniform coefficients.** Let `M` be a compact Hausdorff manifold
without boundary, with a smooth Riemannian metric and a nondegenerate two-form `σ`. Let `ρ` be a
weight on the open set `U`, and let `K` and `J` be smooth over `U`. Let `χ` be a smooth frame along
`u : U → M` which carries `i` to `J` and is bounded above and below, uniformly over `U`. Let
`Φ z v = exp_{u z} (χ z v)` be the exponential chart, and suppose that there are a radius `r > 0`
and a constant `C` such that for every `z ∈ U`

* `χ z v` is in the domain of the exponential map at `u z` for all `v ∈ B(0, r)`, and `Φ z` is
  injective on `B(0, r)` with invertible derivatives;
* in the chart, the structure `J` and the zeroth-order term of the Floer equation, rescaled by `ρ`,
  are `C²` in the fibre on `B(0, r)`, with fibre derivatives of order at most two bounded by `C`.

Then there is a chart along `u` with uniform coefficients whose frame along `u` is `χ`. -/
theorem exists_isFloerChart_of_forall_norm_iteratedFDeriv_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] (hρ : IsWeight U ρ) (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M)) (U ×ˢ univ))
    (hχJ : ∀ z ∈ U, ∀ v, J z (u z) (χ z v) = χ z (Complex.I • v))
    {a b : ℝ} (ha : 0 < a) (hχa : ∀ z ∈ U, ∀ v, a * ‖v‖ ≤ ‖χ z v‖ ∧ ‖χ z v‖ ≤ b * ‖v‖)
    (hb : let Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
      ∃ r > 0, ∃ C, ∀ z ∈ U, InjOn (Φ z) (ball 0 r) ∧
          ∀ v ∈ ball 0 r, χ z v ∈ expDomain I M (u z) ∧
            (mfderiv 𝓘(ℝ, F) I (Φ z) v).IsInvertible ∧
            ContDiffAt ℝ 2 (fun v ↦ ((mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
              (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
                mfderiv 𝓘(ℝ, F) I (Φ z) v : F →L[ℝ] F)) v ∧
            ContDiffAt ℝ 2 (fun v ↦ (√(ρ z))⁻¹ •
              (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
                (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I)
                  (fun w ↦ Φ w v) z)) v ∧ ∀ k : ℕ, k ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun v ↦ (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
                (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
                  mfderiv 𝓘(ℝ, F) I (Φ z) v) v‖ ≤ C ∧
              ‖iteratedFDeriv ℝ k (fun v ↦ (√(ρ z))⁻¹ •
                (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
                  (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                    (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                    (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I)
                    (fun w ↦ Φ w v) z)) v‖ ≤ C) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ U ρ K J u Φ r ∧
      ∀ z v, (⟨Φ z 0, fiberChartFrame I Φ z 0 v⟩ : TangentBundle I M) = ⟨u z, χ z v⟩ := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  obtain ⟨r₀, hr₀, C, hC⟩ := hb
  -- On a smaller ball the derivatives of the exponential charts are bounded above and below.
  obtain ⟨r₁, hr₁, _, _, _, hab⟩ :=
    isCompact_univ.exists_pos_forall_injOn_riemannianExp_frame (I := I) (M := M) F ha b
  set r := min r₀ r₁
  have hrr : ball (0 : F) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have h := fun z hz ↦ (⟨(hC z hz).1.mono hrr, fun v hv ↦ (hC z hz).2 v (hrr hv)⟩ : _ ∧ _)
  clear hC
  set Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
  have hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ) (U ×ˢ ball 0 r) := by
    -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_riemannianExpChart (hχs.mono (prod_mono_right (subset_univ _)))
      fun p hp ↦ ((h p.1 hp.1).2 p.2 hp.2).1
  have h0 (z : ℝ × ℝ) (v : F) :
      (⟨Φ z 0, fiberChartFrame I Φ z 0 v⟩ : TangentBundle I M) = ⟨u z, χ z v⟩ := by
    rw [fiberChartFrame_def]
    exact totalSpaceMk_mfderiv_riemannianExpChart_zero z v
  have hi : ∀ z ∈ U, ∀ y ∈ ball 0 r,
      (fiberChartFrame I Φ z y).IsInvertible := fun z hz y hy ↦ by
    rw [fiberChartFrame_def]
    exact ((h z hz).2 y hy).2.1
  refine ⟨Φ, r, ⟨lt_min hr₀ hr₁, fun z _ ↦ riemannianExpChart_zero z, hΦ, hi,
    exists_isCompact_of_norm_fiberChartFrame_bounds (half_pos ha) (b := 2 * b)
      fun z hz y hy v hv ↦ ?_, fun z hz ↦ (h z hz).1,
    fun ε hε ↦ ?_, fun z hz ↦ ?_,
    isUniformlyC1On_fiberChartStructure (C := C) hρ.isOpen hJ hΦ hi fun z hz y hy ↦ ?_,
    isUniformlyC1On_fiberChartZerothOrder (C := C) hρ hσ hK hJ hΦ hi fun z hz y hy ↦ ?_⟩, h0⟩
  · have h := ((hab _ (mem_univ _) (χ z) (hχa z hz)).2.1 y
      (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hy))).2.2 v
    rw [hv, mul_one, mul_one] at h
    have hΦz : Φ z = fun y ↦ riemannianExp I M (u z) (χ z y) := funext (riemannianExpChart_def z)
    rw [fiberChartFrame_def, hΦz]
    exact h
  · obtain ⟨D, hD, hdiag, hDε⟩ := isCompact_univ
      |>.exists_isOpen_forall_exists_mem_ball_riemannianExp_frame (I := I) (M := M) F ha hε
    exact ⟨D, hD, fun x ↦ hdiag x (mem_univ x), fun z hz x hx ↦
      (hDε _ (mem_univ _) (χ z) (fun v ↦ (hχa z hz v).1) x hx).imp fun y hy ↦
        ⟨hy.1, (riemannianExpChart_def z y).trans hy.2⟩⟩
  · exact apply_eq_apply_I_smul_of_mk_eq (J := J z)
      (χ := (χ z : F →L[ℝ] TangentSpace I (u z))) (h0 z) (hχJ z hz)
  · have h' := ((h z hz).2 y hy).2.2
    simp only [funext (fiberChartStructure_def _ Φ z), fiberChartFrame_def]
    exact ⟨h'.1, fun k hk ↦ (h'.2.2 k hk).1⟩
  · have h' := ((h z hz).2 y hy).2.2
    simp only [fiberChartZerothOrder_def, fiberChartFrame_def]
    exact ⟨h'.2.1, fun k hk ↦ (h'.2.2 k hk).2⟩

end Existence

end TauCeti.SmoothTwoForm
