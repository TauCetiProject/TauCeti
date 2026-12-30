/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index
import TauCeti.Geometry.Manifold.LocalDiffeomorph.FiberCoordinate
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.UnitaryFrame.Chart

/-!
# Charts along a Floer pair of pants with uniform coefficients

Let `(M, σ)` be a closed symplectic manifold and let `u` be a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) for smooth data `(K, J)` on `S = ℂ ∖ {0, 1}`, with
contractible nondegenerate asymptotic orbits. The maps near `u` are written as `z ↦ Φ z (ξ z)` in a
chart `Φ : S × F → M` along `u`, for functions `ξ : S → F` with values in a complex inner product
space `F`. To treat the Floer equation near `u` as an equation for `ξ` in the Sobolev space
`W^{1,p}` of the cylindrical metric of `S`, the coefficients of the equation in the chart have to be
`C¹` in the fibre with bounds that are uniform over the noncompact domain `S`, and the linearized
operator in the chart has to be Fredholm. This file shows that every such `u` has a chart with these
properties.

* `TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart`: a chart along `u`, on a ball of fixed radius in
  the fibre, with a uniform domain, complex linear frame along `u`, and uniformly `C¹` coefficients.
  Only the values of `u` on `S` matter (`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.congr`).
  Along `u` the structure in the chart is multiplication by `i`
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.fiberChartStructure_zero`), the zero section
  solves the Floer equation (`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.floerOperator_eq_zero`),
  and the coefficients of the linearized operator along `u` are those of the linearization of the
  equation in the chart
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.floerFrameConformalJetCoeff_eq`). The coordinate
  of a `Cⁿ` map in the chart is `Cⁿ` for `1 ≤ n ≤ ∞`
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.contDiffOn_of_apply_eq`).
* `TauCeti.Floer.mdifferentiableAt_mk_of_contDiffOn_thricePuncturedSphereReal`: if the structures
  `J` are `C¹` over `S` in the charts of `M`, then every `J z` is a differentiable section.
* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.exists_isFloerPairOfPantsChart`: every Floer pair of
  pants with nondegenerate contractible orbits has such a chart, in which the linearized Floer
  operator `W^{1,p}_0(S, F) → Lᵖ(S, F)` is Fredholm for `2 ≤ p < ∞`, with index the index of `u`
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`).

The chart is the exponential chart `Φ z y = exp_{u z} (χ z y)` of a Riemannian metric on `M` in a
unitary frame `χ` along `u` which, far out on every end, is a unitary frame near the orbit, and in
which the second derivatives of the coefficients in the fibre are bounded on `S`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_forall_norm_iteratedFDeriv_le`), so
the first derivatives are uniformly Lipschitz.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.1 and 3.5, on the operator in exponential charts.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the operator in exponential charts along surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Module Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Manifold
  TauCeti.SymplecticForm TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold Topology

/-- **The structures of a `C¹` family over the pair of pants are differentiable.** If the family `J`
of almost complex structures over `S` is `C¹` in the chart at `x`, then for every `z ∈ S` the
structure `J z` is differentiable at `x` as a section of the bundle of endomorphisms of the tangent
spaces. -/
theorem TauCeti.Floer.mdifferentiableAt_mk_of_contDiffOn_thricePuncturedSphereReal
    {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
    [IsManifold I (⊤ : ℕ∞) M] {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
    {x : M} (hJ : ContDiffOn ℝ 1 (almostComplexInChartAt I x J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I x).target))
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J z x).toLinearMap.toContinuousLinearMap) x :=
  ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (n := 1) hJ
    (isOpen_thricePuncturedSphereReal.mem_nhds hz)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

section Definition

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Charts along a Floer pair of pants with uniform coefficients.** The family of maps
`Φ z : F → M` is a chart along `u : S → M` on the ball `B(0, r)` for the Floer data `(K, J)` if

* `Φ z 0 = u z`, and `Φ` is smooth on `S × B(0, r)`, injective with invertible derivatives on every
  fibre, and for every `ε > 0` the map `Φ z` reaches from `B(0, ε)` every `x` with `(u z, x) ∈ D`,
  for a neighbourhood `D` of the diagonal of `M` that does not depend on `z`;
* the derivative of `Φ z` at `0` is complex linear from `F` to `(T_{u z} M, J z)`;
* in the chart, the structure `J` (`TauCeti.Floer.fiberChartStructure`) and the zeroth-order term of
  the Floer equation (`TauCeti.SmoothTwoForm.fiberChartZerothOrder`), rescaled to the orthonormal
  frame of the cylindrical metric, are `C¹` on `B(0, r)` uniformly over `S`
  (`TauCeti.IsUniformlyC1On`).

Only the values of `u` on `S` matter (`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.congr`). -/
structure IsFloerPairOfPantsChart (σ : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)) (u : ℝ × ℝ → M)
    (Φ : ℝ × ℝ → F → M) (r : ℝ) : Prop where
  /-- The radius of the chart is positive. -/
  pos : 0 < r
  /-- The chart is centred at `u`. -/
  apply_zero : ∀ z ∈ thricePuncturedSphereReal, Φ z 0 = u z
  /-- The chart is jointly smooth over the pair of pants. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ)
    (thricePuncturedSphereReal ×ˢ ball 0 r)
  /-- The derivatives of the chart along the fibres are isomorphisms. -/
  isInvertible : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ ball 0 r,
    (fiberChartFrame I Φ z y).IsInvertible
  /-- The chart is injective on every fibre. -/
  injOn : ∀ z ∈ thricePuncturedSphereReal, InjOn (Φ z) (ball 0 r)
  /-- Every ball around the origin of the fibre reaches all points in a neighbourhood of `u` which
  is uniform over `S`. -/
  exists_isOpen : ∀ ε > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x, x) ∈ D) ∧
    ∀ z ∈ thricePuncturedSphereReal, ∀ x, (u z, x) ∈ D → ∃ y ∈ ball 0 ε, Φ z y = x
  /-- The frame of the chart along `u` carries `i` to `J`. -/
  apply_I_smul : ∀ z ∈ thricePuncturedSphereReal, ∀ v,
    J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v)
  /-- The structure `J` in the chart is uniformly `C¹`. -/
  isUniformlyC1On_structure : IsUniformlyC1On thricePuncturedSphereReal (ball 0 r)
    (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ)
  /-- The zeroth-order term, rescaled by the cylindrical weight, is uniformly `C¹`. -/
  isUniformlyC1On_zerothOrder : IsUniformlyC1On thricePuncturedSphereReal (ball 0 r)
    fun z y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y

/-- A chart along `u` is a chart along every map which agrees with `u` on `S`. -/
theorem IsFloerPairOfPantsChart.congr {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u u' : ℝ × ℝ → M}
    {Φ : ℝ × ℝ → F → M} {r : ℝ} (hΦ : IsFloerPairOfPantsChart σ K J u Φ r)
    (h : EqOn u u' thricePuncturedSphereReal) : IsFloerPairOfPantsChart σ K J u' Φ r where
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
  [FiniteDimensional ℂ F] {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {Φ : ℝ × ℝ → F → M} {r : ℝ}

/-- The coordinate `ξ` of a `Cⁿ` map `v = Φ(·, ξ)` in a chart along `u` is `Cⁿ`, for
`1 ≤ n ≤ ∞`. -/
theorem IsFloerPairOfPantsChart.contDiffOn_of_apply_eq
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hn' : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n v thricePuncturedSphereReal) {ξ : ℝ × ℝ → F}
    (hξ : ∀ z ∈ thricePuncturedSphereReal, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z) :
    ContDiffOn ℝ n ξ thricePuncturedSphereReal := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have := FiniteDimensional.completeSpace ℝ F
  have : IsManifold I n M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hn'
  have hS := isOpen_thricePuncturedSphereReal
  intro z hz
  have hΦ₁ := hΦ.contMDiffOn.of_le hn'
  -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hΦ₁
  refine (contMDiffAt_of_eventually_apply_mk_eq hΦ₁ (hS.prod isOpen_ball)
    BoundarylessManifold.isInteriorPoint hn ?_ ?_ ?_
    (hv.contMDiffAt (hS.mem_nhds hz))).contDiffAt.contDiffWithinAt
  · simp only [uncurry_apply_pair]
    rw [← fiberChartFrame_def I Φ z (ξ z)]
    exact hΦ.isInvertible z hz _ (hξ z hz).1
  · filter_upwards [hS.mem_nhds hz] with w hw
    exact (hΦ.injOn w hw).mono fun y hy ↦ hy.2
  · filter_upwards [hS.mem_nhds hz] with w hw
    exact ⟨⟨hw, (hξ w hw).1⟩, (hξ w hw).2⟩

/-- Along `u` the structure of the chart is multiplication by `i`. -/
theorem IsFloerPairOfPantsChart.fiberChartStructure_zero
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0 =
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
  (fiberChartStructure_eq_iff _ (hΦ.isInvertible z hz 0 (mem_ball_self hΦ.pos))).2 fun v ↦
    (hΦ.apply_I_smul z hz v).trans (by simp)

omit [FiniteDimensional ℂ F] in
/-- The Floer operator vanishes at a Floer pair of pants written as the zero section of a chart. -/
theorem IsFloerPairOfPantsChart.floerOperator_eq_zero
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {x : Puncture → ℝ → M}
    (hu : IsFloerPairOfPants σ K J x u) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
    σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0) z = 0 :=
  have hu0 := hu.congr (u' := fun z ↦ Φ z 0) fun z hz ↦ (hΦ.apply_zero z hz).symm
  (σ.floerOperator_eq_zero_iff J _ _ ((hu0.contMDiffOn_one.contMDiffAt
    (isOpen_thricePuncturedSphereReal.mem_nhds hz)).mdifferentiableAt one_ne_zero)).2
      (hu0.isComplexLinearMap z hz)

/-- The coefficients of the linearized Floer operator along `u`, computed with a torsion-free
connection, are those of the linearization at the zero section of the Floer equation in a chart. -/
theorem IsFloerPairOfPantsChart.floerFrameConformalJetCoeff_eq
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {x : Puncture → ℝ → M}
    (hu : IsFloerPairOfPants σ K J x u) (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    σ.floerFrameConformalJetCoeff cov cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
      (fun z ↦ fiberChartFrame I Φ z 0) z =
    firstOrderJetCoeff
      (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0)
      (fderiv ℝ (fun y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y) 0) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hΦ.pos
  rw [floerFrameConformalJetCoeff_def, hΦ.fiberChartStructure_zero hz,
    fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff _ _ _ _ _ htor
      ((hΦ.contMDiffOn.contMDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_ball).mem_nhds
        ⟨hz, h0⟩)).of_le (by simp))
      (eventually_of_mem (isOpen_ball.mem_nhds h0) (hΦ.isInvertible z hz))
      (mdifferentiableAt_mk_of_contDiffOn_thricePuncturedSphereReal ((hJ _).of_le (by simp)) hz)
      (hσ.mdifferentiableAt_hamiltonianVectorField_perturbation ((hK z hz _ 1).of_le (by simp)))
      (hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK z hz _ Complex.I).of_le (by simp))) (hΦ.floerOperator_eq_zero hu z hz)]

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
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {Φ : ℝ × ℝ → F → M} {r C : ℝ}

/-- The structure `J` read in a smooth fibre chart over the pair of pants is uniformly `C¹` if its
fibre derivatives of order at most two are bounded. -/
private theorem isUniformlyC1On_fiberChartStructure
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ)
      (thricePuncturedSphereReal ×ˢ ball 0 r))
    (hi : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (hA : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ ball 0 r, ContDiffAt ℝ 2
      (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z) y ∧
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k
        (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z) y‖ ≤ C) :
    IsUniformlyC1On thricePuncturedSphereReal (ball 0 r)
      (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hS := isOpen_thricePuncturedSphereReal
  have h := IsUniformlyC1On.smul_of_norm_iteratedFDeriv_le (w := fun _ ↦ 1) (C := C)
    (H := fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ) hS
    isOpen_ball (convex_ball (0 : F) r) continuousOn_const
    (fun q hq ↦ (contDiffAt_uncurry_fiberChartStructure (m := 1) (n := 2) _
      ((hΦ.contMDiffAt ((hS.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
      one_add_one_eq_two.le (hi q.1 hq.1 q.2 hq.2)
      ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ _)
        (hS.mem_nhds hq.1)).of_le (by simp))).contDiffWithinAt)
    (by simpa only [one_smul] using fun z hz y hy ↦ (hA z hz y hy).1)
    (by simpa only [one_smul] using fun z hz y hy ↦ (hA z hz y hy).2 1 one_le_two)
    (by simpa only [one_smul] using fun z hz y hy ↦ (hA z hz y hy).2 2 le_rfl)
  simpa only [one_smul] using h

/-- The zeroth-order term of the Floer equation in a smooth fibre chart over the pair of pants,
rescaled by the cylindrical weight, is uniformly `C¹` if its fibre derivatives of order at most two
are bounded. -/
private theorem isUniformlyC1On_fiberChartZerothOrder (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ)
      (thricePuncturedSphereReal ×ˢ ball 0 r))
    (hi : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (hG : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ ball 0 r,
      let G := fun y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y
      ContDiffAt ℝ 2 G y ∧ ∀ k ≤ 2, ‖iteratedFDeriv ℝ k G y‖ ≤ C) :
    IsUniformlyC1On thricePuncturedSphereReal (ball 0 r)
      fun z y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hS := isOpen_thricePuncturedSphereReal
  have hw : IsWeight thricePuncturedSphereReal cylindricalWeight :=
    hasBoundedGeometry_cylindricalWeight.isWeight
  have hX (v : ℂ) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) :=
    hσ.contMDiffAt_hamiltonianVectorField_perturbation ((hK z hz x v).of_le (by simp))
  exact .smul_of_norm_iteratedFDeriv_le hS isOpen_ball (convex_ball (0 : F) r)
    (hw.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hw.pos z hz)).ne')
    (fun q hq ↦ (σ.contDiffAt_uncurry_fiberChartZerothOrder (m := 1) (n := 2) _ _ _
      ((hΦ.contMDiffAt ((hS.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
      one_add_one_eq_two.le (hi q.1 hq.1 q.2 hq.2)
      ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ _) (hS.mem_nhds hq.1)).of_le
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
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

/-- The exponential chart along `u` in a smooth complex linear frame `χ`, in which the structure `J`
and the zeroth-order term of the Floer equation have fibre derivatives of order at most two bounded
on a ball uniformly over `S`, has uniform coefficients, if the frame is bounded below. Its frame
along `u` is `χ`. -/
private theorem exists_isFloerPairOfPantsChart_of_forall_norm_iteratedFDeriv_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ))
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {a : ℝ} (ha : 0 < a) (hχa : ∀ z ∈ thricePuncturedSphereReal, ∀ v, a * ‖v‖ ≤ ‖χ z v‖)
    (hb : let Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
      ∃ r > 0, ∃ C, ∀ z ∈ thricePuncturedSphereReal, InjOn (Φ z) (ball 0 r) ∧
          ∀ v ∈ ball 0 r, χ z v ∈ expDomain I M (u z) ∧
            (mfderiv 𝓘(ℝ, F) I (Φ z) v).IsInvertible ∧
            ContDiffAt ℝ 2 (fun v ↦ ((mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
              (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
                mfderiv 𝓘(ℝ, F) I (Φ z) v : F →L[ℝ] F)) v ∧
            ContDiffAt ℝ 2 (fun v ↦ (√(cylindricalWeight z))⁻¹ •
              (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
                (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I)
                  (fun w ↦ Φ w v) z)) v ∧ ∀ k : ℕ, k ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun v ↦ (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
                (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
                  mfderiv 𝓘(ℝ, F) I (Φ z) v) v‖ ≤ C ∧
              ‖iteratedFDeriv ℝ k (fun v ↦ (√(cylindricalWeight z))⁻¹ •
                (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
                  (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                    (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                    (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I)
                    (fun w ↦ Φ w v) z)) v‖ ≤ C) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerPairOfPantsChart σ K J u Φ r ∧
      ∀ z v, (⟨Φ z 0, fiberChartFrame I Φ z 0 v⟩ : TangentBundle I M) = ⟨u z, χ z v⟩ := by
  obtain ⟨r, hr, C, h⟩ := hb
  set Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
  have hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ)
      (thricePuncturedSphereReal ×ˢ ball 0 r) := by
    -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_riemannianExpChart (hχs.mono (prod_mono_right (subset_univ _)))
      fun p hp ↦ ((h p.1 hp.1).2 p.2 hp.2).1
  have h0 (z : ℝ × ℝ) (v : F) :
      (⟨Φ z 0, fiberChartFrame I Φ z 0 v⟩ : TangentBundle I M) = ⟨u z, χ z v⟩ := by
    rw [fiberChartFrame_def]
    exact totalSpaceMk_mfderiv_riemannianExpChart_zero z v
  have hi : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ ball 0 r,
      (fiberChartFrame I Φ z y).IsInvertible := fun z hz y hy ↦ by
    rw [fiberChartFrame_def]
    exact ((h z hz).2 y hy).2.1
  refine ⟨Φ, r, ⟨hr, fun z _ ↦ riemannianExpChart_zero z, hΦ, hi, fun z hz ↦ (h z hz).1,
    fun ε hε ↦ ?_, fun z hz ↦ ?_,
    isUniformlyC1On_fiberChartStructure (C := C) hJ hΦ hi fun z hz y hy ↦ ?_,
    isUniformlyC1On_fiberChartZerothOrder (C := C) hσ hK hJ hΦ hi fun z hz y hy ↦ ?_⟩, h0⟩
  · obtain ⟨D, hD, hdiag, hDε⟩ := isCompact_univ
      |>.exists_isOpen_forall_exists_mem_ball_riemannianExp_frame (I := I) (M := M) F ha hε
    exact ⟨D, hD, fun x ↦ hdiag x (mem_univ x), fun z hz x hx ↦
      (hDε _ (mem_univ _) (χ z) (hχa z hz) x hx).imp fun y hy ↦
        ⟨hy.1, (riemannianExpChart_def z y).trans hy.2⟩⟩
  · exact apply_eq_apply_I_smul_of_mk_eq (J := J z) (h0 z) (hχJ.apply_I_smul z hz)
  · have h' := ((h z hz).2 y hy).2.2
    simp only [funext (fiberChartStructure_def _ Φ z), fiberChartFrame_def]
    exact ⟨h'.1, fun k hk ↦ (h'.2.2 k hk).1⟩
  · have h' := ((h z hz).2 y hy).2.2
    simp only [fiberChartZerothOrder_def, fiberChartFrame_def]
    exact ⟨h'.2.1, fun k hk ↦ (h'.2.2 k hk).2⟩

end Existence

namespace IsFloerPairOfPants

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Every Floer pair of pants has a chart with uniform coefficients and Fredholm linearization.**
Let `(M, σ)` be a closed symplectic manifold and `F` a complex inner product space of the real
dimension of `M`. Let `K` and `J` be smooth Floer data on the pair of pants `S`, equal beyond the
height `T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic Hamiltonians `H_q` and, in the
positive end chart, to `J_q(t)`, with `J` compatible with `σ`. Let `u` be a Floer pair of pants
whose asymptotic orbits `x_q` are contractible, and nondegenerate as fixed points of the time-one
maps.

Then there is a chart `Φ` along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart`) such that, for every smooth torsion-free
connection and `2 ≤ p < ∞`, the linearized Floer operator `W^{1,p}_0(S, F) → Lᵖ(S, F)` along `u`,
read in the frame of the chart and in the cylindrical metric of `S`, is Fredholm of index the index
of `u` (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`), for all cap classes `κ_q` of the
orbits. -/
theorem exists_isFloerPairOfPantsChart
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hF : finrank ℝ F = finrank ℝ E)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerPairOfPantsChart σ K J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 ≤ p → p ≠ ∞ →
        let D := (jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
            (σ.floerFrameConformalJetCoeff cov cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL
        D.IsFredholm ∧ D.index = hu.index hσ hc hHs κ := by
  have hS := isOpen_thricePuncturedSphereReal
  have hJt := fun z hz x ↦ (hJc z hz x).tames
  have hus := hu.contMDiffOn hσ.isNondegenerate hK hJ
  have hs : 0 < max T₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨T, χ, ρ, Θ, Ψ, hT, hχs, hχ, hχJ, hΘ, -, hχe, hb⟩ :=
    hσ.exists_isPairOfPantsFrame_forall_norm_iteratedFDeriv_le (F := F) (m := 2) (n := ⊤) hF
      le_top (ENat.natCast_lt_top 2) hH (fun q ↦ (hHs q).of_le (by simp)) hKH hJe
      (fun q t y ↦ by
        rw [← hJe q (max T₀ 1) t y (le_max_left _ _)]
        exact hJc _ (positiveEndChart_mem_thricePuncturedSphereReal hs) y)
      (fun z hz y ↦ contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ y) (hS.mem_nhds hz))
      (fun z hz ↦ hJc z hz (u z)) (fun v z hz y ↦ (hK z hz y v).of_le (by simp)) hus
      (fun q t _ v ↦ ⟨_, (hu.tendsto_tangentBundle_mfderiv hσ.isNondegenerate hK hKH hH hHs hJ hJt
        hJe q t v).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)⟩)
  have hKH' : ∀ q w y, T ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w :=
    fun q w y h ↦ hKH q w y (hT.trans h)
  have hJe' : ∀ q s t x, T ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x :=
    fun q s t x h ↦ hJe q s t x (hT.trans h)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  obtain ⟨a₀, ha₀, _, hχa⟩ := hχ.exists_pos_forall_norm_bounds
  obtain ⟨r₀, hr₀, _, _, _, C, hC⟩ := hb
  obtain ⟨Φ, r, hΦ, h0⟩ :=
    exists_isFloerPairOfPantsChart_of_forall_norm_iteratedFDeriv_le hσ.isNondegenerate hK hJ hχs
      hχJ ha₀ (fun z hz v ↦ (hχa z hz v).1) ⟨r₀, hr₀, C, fun z hz ↦ ⟨(hC z hz).1, (hC z hz).2.2⟩⟩
  refine ⟨Φ, r, hΦ, fun cov _ htor p _ hp hpt ↦ ?_⟩
  have h := hu.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_index
    hσ.isNondegenerate cov htor hK hKH' hH hHs hJ hJt hJe' hx hχ hχJ hΘ hχe hp hpt
  have h₂ := hu.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_index hσ hc hHs cov
    htor hK hKH' hH hJ hJt hJe' hx hχ hχJ hΘ hχe κ
  rw [σ.floerFrameConformalJetCoeff_congr cov cylindricalWeight _ _ _
    (Φ := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) h0]
  exact ⟨h.1, h.2.trans h₂.2⟩

end Index

end IsFloerPairOfPants

end TauCeti.SmoothTwoForm
