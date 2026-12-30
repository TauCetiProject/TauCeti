/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Chart
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Sobolev.Conformal.Vanishing
import TauCeti.Geometry.Manifold.LocalDiffeomorph.FiberCoordinate
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Parametric
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Regular rigid Floer pairs of pants are isolated

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on the pair
of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with `J`
tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`. A Floer pair of pants `u` is
**nondegenerate** (`TauCeti.SmoothTwoForm.IsNondegenerateFloerPairOfPants`) if the linearized Floer
operator at `u` is an isomorphism `W^{1,p}_0(S, F) → Lᵖ(S, F)` for the cylindrical metric of `S`,
in a chart along `u` with uniform coefficients. If `J` is compatible with `σ`, the operator is
Fredholm with index the index of `u`, so for solutions of index `0` this is the regularity of `u`:
the operator is onto.

This file shows that a nondegenerate Floer pair of pants is isolated in the space `C(S, M)`, with
the topology of locally uniform convergence, among the Floer pairs of pants with the same
contractible asymptotic orbits and the same class
(`TauCeti.SmoothTwoForm.IsNondegenerateFloerPairOfPants.eventually_nhds_eq`). So the solutions
counted by the pair-of-pants product are isolated for regular data.

## The proof

* **Uniformly near solutions are equal to `u`.** In the chart a solution near `u` is a small section
  `ξ` with values in `F` which solves a quasilinear first-order equation with solution `0`, whose
  linearization at `0` is the operator above. By
  `TauCeti.ConformalSobolev.IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On` a uniformly
  small solution vanishes. This does not need the exponential decay of `ξ` along the ends.
* **No energy escapes.** Let solutions `u k` converge locally uniformly to `u`. The energy is lower
  semicontinuous on compact subsets of `S`. If the energies of the `u k` tend to that of `u`, then
  the energy of `u k` far out on the ends is small uniformly in `k`. As the orbits of the `H_q` are
  isolated, `u k` is then near an orbit far out on every end, and tends to `u` uniformly on `S`.
* **The energies converge.** The energy is determined by the orbits, the class and the integrated
  curvature of `K`, which has compact support in `S`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerateFloerPairOfPants`: nondegenerate Floer pairs of pants.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPantsChart.exists_isOpen_forall_eqOn`: solutions uniformly near `u` are equal to `u`
  if the linearized operator is injective with closed range.
* `eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity`: locally uniform convergence of
  solutions is uniform on `S` if the energies converge.
* `IsFloerPairOfPants.exists_chart_isNondegenerate_of_index_eq_zero`: a solution of index `0` with
  surjective linearized operator is nondegenerate.
* `IsNondegenerateFloerPairOfPants.eventually_nhds_eq`: nondegenerate solutions are isolated.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves, and
  Section 8.1, on perturbed pseudoholomorphic curves.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, on the convergence of solutions without loss of energy.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

section Chart

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {Φ : ℝ × ℝ → F → M} {r : ℝ}

/-- The coordinate `ξ` of a `C¹` map `v = Φ(·, ξ)` in a chart along `u` is `C¹`. -/
private theorem IsFloerPairOfPantsChart.contDiffOn_of_apply_eq
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal) {ξ : ℝ × ℝ → F}
    (hξ : ∀ z ∈ thricePuncturedSphereReal, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z) :
    ContDiffOn ℝ 1 ξ thricePuncturedSphereReal := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have := FiniteDimensional.completeSpace ℝ F
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hS := isOpen_thricePuncturedSphereReal
  intro z hz
  have hΦ₁ := hΦ.contMDiffOn.of_le (m := 1) (by simp)
  -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hΦ₁
  refine (contMDiffAt_of_eventually_apply_mk_eq hΦ₁ (hS.prod isOpen_ball)
    BoundarylessManifold.isInteriorPoint le_rfl ?_ ?_ ?_
    (hv.contMDiffAt (hS.mem_nhds hz))).contDiffAt.contDiffWithinAt
  · simp only [uncurry_apply_pair]
    rw [← fiberChartFrame_def I Φ z (ξ z)]
    exact hΦ.isInvertible z hz _ (hξ z hz).1
  · filter_upwards [hS.mem_nhds hz] with w hw
    exact (hΦ.injOn w hw).mono fun y hy ↦ hy.2
  · filter_upwards [hS.mem_nhds hz] with w hw
    exact ⟨⟨hw, (hξ w hw).1⟩, (hξ w hw).2⟩

/-- Along `u` the structure of the chart is multiplication by `i`. -/
private theorem IsFloerPairOfPantsChart.fiberChartStructure_zero
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0 =
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
  (fiberChartStructure_eq_iff _ (hΦ.isInvertible z hz 0 (mem_ball_self hΦ.pos))).2 fun v ↦
    (hΦ.apply_I_smul z hz v).trans (by simp)

omit [FiniteDimensional ℂ F] in
/-- The Floer operator vanishes at a Floer pair of pants written as the zero section of a chart. -/
private theorem IsFloerPairOfPantsChart.floerOperator_eq_zero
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
private theorem IsFloerPairOfPantsChart.floerFrameConformalJetCoeff_eq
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
  have hslice (z : ℝ × ℝ) (y : M) : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) (⊤ : ℕ∞)
      (fun y : M ↦ (z, y)) y := contMDiffAt_const.prodMk contMDiffAt_id
  rw [floerFrameConformalJetCoeff_def, hΦ.fiberChartStructure_zero hz,
    fderiv_inv_sqrt_smul_fiberChartZerothOrder_eq_floerFrameCoeff htor
      hasBoundedGeometry_cylindricalWeight hΦ.pos hΦ.isInvertible
      (fun z hz ↦ ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ _)
        (isOpen_thricePuncturedSphereReal.mem_nhds hz)).comp _
          (hslice z _)).mdifferentiableAt (by simp))
      (fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK z hz _ 1).of_le (by simp)))
      (fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK z hz _ Complex.I).of_le (by simp))) (hΦ.floerOperator_eq_zero hu)
      (hΦ.contMDiffOn.of_le (by simp)) hz]

/-- **A nondegenerate Floer pair of pants is isolated in `C⁰`, uniformly over `S`.** Let `Φ` be a
chart with uniform coefficients along a Floer pair of pants `u`, for smooth data `(K, J)`, and
suppose that for a torsion-free connection and some `1 < p < ∞` the linearized operator in the chart
is injective with closed range on `W^{1,p}_0(S, F)`. Then there is a neighbourhood `D` of the
diagonal of `M` such that every Floer pair of pants `v`, with any asymptotic loops, for which
`(u z, v z) ∈ D` for all `z ∈ S`, is equal to `u` on `S`. -/
theorem IsFloerPairOfPantsChart.exists_isOpen_forall_eqOn
    (hΦ : IsFloerPairOfPantsChart σ K J u Φ r) {x : Puncture → ℝ → M}
    (hu : IsFloerPairOfPants σ K J x u) (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (hD :
      let D := (jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
          (σ.floerFrameConformalJetCoeff cov cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
            fun z ↦ fiberChartFrame I Φ z 0)).comp
        (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL
      Injective D ∧ IsClosed (range D)) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∀ {x' : Puncture → ℝ → M} {v : ℝ × ℝ → M}, IsFloerPairOfPants σ K J x' v →
        (∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D) → EqOn u v thricePuncturedSphereReal := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hS := isOpen_thricePuncturedSphereReal
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hΦ.pos
  have hfl := hΦ.floerOperator_eq_zero hu
  rw [jetOperator_congr_ae ((ae_areaMeasure_mem hS.measurableSet).mono
    fun z hz ↦ hΦ.floerFrameConformalJetCoeff_eq hu hσ hK hJ htor hz)] at hD
  obtain ⟨ε, hε, h⟩ := isHeight_cylindricalHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On
    (C := 1) isWeight_cylindricalWeight hp hpt hΦ.pos hΦ.isUniformlyC1On_structure (fun z hz ↦ by
      rw [hΦ.fiberChartStructure_zero hz]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [norm_smul])
    hΦ.isUniformlyC1On_zerothOrder (fun z hz ↦ by
      rw [(σ.fiberChartZerothOrder_eq_zero_iff _ _ _ (hΦ.isInvertible z hz 0 h0)).2 (hfl z hz),
        smul_zero]) hD.1 hD.2
  obtain ⟨D, hDo, hDd, hDr⟩ := hΦ.exists_isOpen (min ε r) (lt_min hε hΦ.pos)
  refine ⟨D, hDo, hDd, fun {x' v} hv hvD ↦ ?_⟩
  choose! ξ hξ using fun z hz ↦ hDr z hz (v z) (hvD z hz)
  have hξr (z) (hz : z ∈ thricePuncturedSphereReal) : ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z :=
    ⟨ball_subset_ball (min_le_right _ _) (hξ z hz).1, (hξ z hz).2⟩
  have hξc := hΦ.contDiffOn_of_apply_eq hv.contMDiffOn_one hξr
  have hv' := hv.congr (u' := fun z ↦ Φ z (ξ z)) fun z hz ↦ (hξr z hz).2.symm
  have hξ0 := h hξc (fun z hz ↦ mem_ball_zero_iff.1 (ball_subset_ball (min_le_left _ _)
    (hξ z hz).1)) fun z hz ↦ (σ.floerOperator_fiberChart_eq_zero_iff_orthonormalJet _ _ _
      (isWeight_cylindricalWeight.pos z hz)
      ((hΦ.contMDiffOn.contMDiffAt ((hS.prod isOpen_ball).mem_nhds
        ⟨hz, (hξr z hz).1⟩)).mdifferentiableAt (by simp)) (hΦ.isInvertible z hz _ (hξr z hz).1)
      ((hξc.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero)).1
        ((σ.floerOperator_eq_zero_iff J _ _ ((hv'.contMDiffOn_one.contMDiffAt
          (hS.mem_nhds hz)).mdifferentiableAt one_ne_zero)).2 (hv'.isComplexLinearMap z hz))
  intro z hz
  rw [← hΦ.apply_zero z hz, ← (hξr z hz).2, hξ0 hz, Pi.zero_apply]

end Chart

section Escape

/-- The interiors of the truncations exhaust `S`. -/
private theorem iUnion_interior_preimage_truncation :
    ⋃ n : ℕ, interior (equivRealProdCLM.symm ⁻¹' truncation n) = thricePuncturedSphereReal := by
  refine (iUnion_subset fun n : ℕ ↦ interior_subset.trans
    (preimage_truncation_subset_thricePuncturedSphereReal n)).antisymm fun z hz ↦ ?_
  obtain ⟨n, hn⟩ := (eventually_subset_interior_truncation tendsto_natCast_atTop_atTop
    (isCompact_singleton (x := equivRealProdCLM.symm z)) (singleton_subset_iff.2 hz)).exists
  exact mem_iUnion.2 ⟨n, preimage_interior_subset_interior_preimage
    equivRealProdCLM.symm.continuous (mem_preimage.2 (singleton_subset_iff.1 hn))⟩

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {v : ℝ × ℝ → M} {y : Puncture → ℝ → M}
  (hω : ω.IsNondegenerate)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hu : ∀ k, IsFloerPairOfPants ω K J (x k) (u k)) (hv : IsFloerPairOfPants ω K J y v)
  (hlim : ∀ z ∈ thricePuncturedSphereReal,
    Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)))
  (hE : Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) atTop
    (𝓝 (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z)))

include hω hK hJ hJt hu hv hlim in
/-- The energy of `v`, up to `δ`, is carried for almost all `k` by `u k` over a fixed compact
truncation of `S`. -/
private theorem exists_eventually_lt_setIntegral_interior_truncation {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ᶠ k in atTop, (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) - δ <
      ∫ z in interior (equivRealProdCLM.symm ⁻¹' truncation n), ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z := by
  have hS := isOpen_thricePuncturedSphereReal
  set D : ℕ → Set (ℝ × ℝ) := fun n ↦ equivRealProdCLM.symm ⁻¹' truncation n
  have hDS (n) : D n ⊆ thricePuncturedSphereReal :=
    preimage_truncation_subset_thricePuncturedSphereReal n
  have hmono : Monotone fun n ↦ interior (D n) := fun m n hmn ↦
    interior_mono (preimage_mono (truncation_mono (Nat.cast_le.2 hmn)))
  have h := tendsto_setIntegral_of_monotone (fun n ↦ isOpen_interior.measurableSet) hmono
    (hv.integrableOn.mono_set (iUnion_subset fun n ↦ interior_subset.trans (hDS n)))
  rw [iUnion_interior_preimage_truncation] at h
  obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ)
    (T := (univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
      (U := thricePuncturedSphereReal) (K := fun z x ↦ K (equivRealProdCLM.symm z) x w)
      (fun z hz x ↦ (hK z hz x w).of_le (by norm_num)) α) fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  exact ⟨n, hω.eventually_lt_setIntegral_floerEnergyDensity (P := ℝ) (C := {0})
    (W := univ ×ˢ thricePuncturedSphereReal) (D := D n) (Ω := interior (D n)) (J := fun _ ↦ J)
    (isOpen_univ.prod hS) isCompact_singleton (isCompact_preimage_truncation n)
    (prod_mono (subset_univ _) (hDS n))
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const ((hJ α).of_le (by norm_num))
      fun _ hq ↦ ⟨hq.1.2, hq.2⟩) (hX 1) (hX Complex.I) (fun _ _ z hz ↦ hJt z (hDS n hz))
    (he.of_le (by simp)) hemb.injective isOpen_interior interior_subset (p := fun _ ↦ 0)
    (fun _ ↦ rfl) tendsto_const_nhds
    (fun k ↦ ((hu k).contMDiffOn hω hK hJ).mono (interior_subset.trans (hDS n)))
    (fun k z hz ↦ (hu k).isComplexLinearMap z (hDS n (interior_subset hz)))
    (fun k ↦ (hu k).integrableOn.mono_set (interior_subset.trans (hDS n))) (Z := ∅) (m := 0)
    (v := v) (by simp) (fun z hz ↦ (hemb.continuous.tendsto _).comp
      ((hlim z (hDS n (interior_subset hz.1))).comp (tendsto_id.prodMk tendsto_const_nhds)))
    (by simp) (by simpa using hn)⟩

include hω hK hJ hJt hu hv hlim hE

/-- **No energy escapes along the ends if none is lost in the limit.** -/
private theorem exists_eventually_setLIntegral_end_lt (q : Puncture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ᶠ k in atTop, ∫⁻ z in thricePuncturedSphereReal ∩ {z | R < (positiveEndCoord q z).1},
      ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ := by
  have hS := isOpen_thricePuncturedSphereReal
  set ρ : (ℝ × ℝ → M) → ℝ × ℝ → ℝ := ω.floerEnergyDensity
    (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
  have hρ (k) (z) (hz : z ∈ thricePuncturedSphereReal) : 0 ≤ ρ (u k) z :=
    floerEnergyDensity_nonneg hω (hJt z hz _) ((hu k).isComplexLinearMap z hz)
  set D : ℕ → Set (ℝ × ℝ) := fun n ↦ equivRealProdCLM.symm ⁻¹' truncation n
  have hDS (n) : D n ⊆ thricePuncturedSphereReal :=
    preimage_truncation_subset_thricePuncturedSphereReal n
  obtain ⟨n, hlow⟩ := exists_eventually_lt_setIntegral_interior_truncation hω hK hJ hJt hu hv hlim
    (half_pos hδ)
  refine ⟨n, ?_⟩
  filter_upwards [hlow, hE.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))]
    with k hk₁ hk₂
  set B := thricePuncturedSphereReal ∩ {z | (n : ℝ) < (positiveEndCoord q z).1}
  have hBm : MeasurableSet B := hS.measurableSet.inter
    (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)
  have hdisj : Disjoint (interior (D n)) B := Set.disjoint_left.2 fun z hz hzB ↦
    hzB.2.not_ge ((mem_preimage_truncation_iff.1 (interior_subset hz)).2 q)
  have hint := (hu k).integrableOn
  have hBi : IntegrableOn (ρ (u k)) B := hint.mono_set inter_subset_left
  have hDi := hint.mono_set (interior_subset.trans (hDS n))
  have hle : (∫ z in interior (D n), ρ (u k) z) + ∫ z in B, ρ (u k) z ≤
      ∫ z in thricePuncturedSphereReal, ρ (u k) z := by
    rw [← setIntegral_union hdisj hBm hDi hBi]
    exact setIntegral_mono_set hint (ae_restrict_of_forall_mem hS.measurableSet (hρ k))
      (union_subset (interior_subset.trans (hDS n)) inter_subset_left).eventuallySubset
  rw [← ofReal_integral_eq_lintegral_ofReal hBi
    (ae_restrict_of_forall_mem hBm fun z hz ↦ hρ k z hz.1)]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)

variable (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))

include hKH hH hHs hJe hnd

open IsNondegenerate in
/-- **Uniform convergence along the ends.** On every end `u k` tends to `v` uniformly beyond the
height `1`, measured by an embedding `e` of `M` in a Euclidean space. -/
private theorem tendstoUniformlyOn_comp_positiveEndChart_of_tendsto_energy {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} (he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e)
    (hinj : Injective e) (hde' : ∀ x, Injective (mvfderiv I e x))
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      thricePuncturedSphereReal) (q : Puncture) :
    TendstoUniformlyOn (fun k z ↦ e (u k (positiveEndChart q z)))
      (fun z ↦ e (v (positiveEndChart q z))) atTop (Ici 1 ×ˢ Icc 0 1) := by
  have hS := isOpen_thricePuncturedSphereReal
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  obtain ⟨hJ', -, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt
      (H := H q) ((hHs q).of_le (by norm_num)) (fun α ↦ (hJq q α).of_le (by norm_num)) (hJqt q)
      (hJqp q) he₁ hinj (hnd q)
  have hJeq (s t : ℝ) (x : M) (hs : T₀ ≤ s) :
      J (endChart q (q.endSign * s, t)) x = Jq q (q.endSign * t) x := by
    rw [endChart_eq_positiveEndChart, hJe q s _ x hs]
  have hJ'' := fun α ↦ contDiffOn_almostComplexInChartAt_endSign_mul q (hJ' α)
  have hSq (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) := positiveEndChart_mem_thricePuncturedSphereReal
    (q := q) hζ
  have h3 {w : ℝ × ℝ → M} {x : Puncture → ℝ → M} (hw : IsFloerPairOfPants ω K J x w) :
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w thricePuncturedSphereReal :=
    (hw.contMDiffOn hω hK hJ).of_le (by simp)
  obtain ⟨y', -, hy', -⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen
      hω q (hKH q) (hH q) ((hHs q).of_le (by simp)) hJeq hJ'' he₁ hinj hde' hc
      (fun t ↦ hJc (q.endSign * t)) (hnd q) hS (h3 hv) hv.isComplexLinearMap
      hv.integrableOn.setLIntegral_lt_top.ne hSq
  exact hω.tendstoUniformlyOn_Ici_comp_positiveEndChart_of_floer q (hKH q) (hH q)
    ((hHs q).of_le (by simp)) hJeq hJ'' he₁ hinj hde' hc
    (fun t ↦ hJc (q.endSign * t)) hiso hS (fun k ↦ h3 (hu k))
    (fun k ↦ (hu k).isComplexLinearMap) hSq
    (fun δ hδ ↦ exists_eventually_setLIntegral_end_lt hω hK hJ hJt hu hv hlim hE q hδ) hloc hSq
    hy' one_pos

/-- **Uniform convergence without loss of energy.** Let `(M, ω)` be a closed manifold with a
nondegenerate two-form, and let `K` and `J` be smooth Floer data on the pair of pants, equal beyond
the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `ω` and
nondegenerate one-periodic orbits of the `H_q`. Let the Floer pairs of pants `u k` converge locally
uniformly on `S` to a Floer pair of pants `v`, and their energies to the energy of `v`. Then `u k`
tends to `v` uniformly on `S`, also along the ends: for every neighbourhood `D` of the diagonal of
`M`, almost all `u k` satisfy `(v z, u k z) ∈ D` for all `z ∈ S`. -/
theorem eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity {D : Set (M × M)}
    (hD : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) :
    ∀ᶠ k in atTop, ∀ z ∈ thricePuncturedSphereReal, (v z, u k z) ∈ D := by
  have hS := isOpen_thricePuncturedSphereReal
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hde' (x : M) : Injective (mvfderiv I e x) := injective_mvfderiv_iff.2 (hde x)
  have hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      thricePuncturedSphereReal :=
    (hS.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      (hemb.continuous.comp_continuousOn hv.contMDiffOn_one.continuousOn)).2 fun z hz ↦
        (hemb.continuous.tendsto _).comp (hlim z hz)
  have hend (q : Puncture) := tendstoUniformlyOn_comp_positiveEndChart_of_tendsto_energy hω hK hKH
    hH hHs hJ hJt hJe hu hv hlim hE hnd he₁ hemb.injective hde' hloc q
  -- On the compact truncation at the height `1` it is uniform too.
  have hcore := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_preimage_truncation 1)).1
      (hloc.mono (preimage_truncation_subset_thricePuncturedSphereReal 1))
  obtain ⟨ε, hε, hεD⟩ := hD.isClosed_compl.isCompact.exists_forall_le'
    (f := fun p : M × M ↦ dist (e p.1) (e p.2)) (a := 0)
    ((hemb.continuous.comp continuous_fst).dist (hemb.continuous.comp continuous_snd)).continuousOn
    fun p hp ↦ dist_pos.2 fun h ↦ hp <| by
      rw [← Prod.mk.eta (p := p), hemb.injective h]
      exact hdiag _
  have hclose {x y : M} (h : dist (e x) (e y) < ε) : (x, y) ∈ D := by
    by_contra hxy
    exact (hεD _ hxy).not_gt h
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcore ε hε,
    eventually_all.2 fun q ↦ Metric.tendstoUniformlyOn_iff.1 (hend q) ε hε] with k hk₁ hk₂ z hz
  by_cases hzR : equivRealProdCLM.symm z ∈ truncation 1
  · exact hclose (hk₁ z hzR)
  · obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzR
    set ζ := positiveEndCoord q z
    have hper : Periodic (fun t ↦ positiveEndChart q (ζ.1, t)) 1 := positiveEndChart_add_one q ζ.1
    have hζ : positiveEndChart q (ζ.1, Int.fract ζ.2) = z := by
      have h := hper.sub_int_mul_eq (x := ζ.2) ⌊ζ.2⌋
      rw [mul_one, ← Int.fract] at h
      exact h.trans
        (positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (one_pos.trans hq))
    have h := hk₂ q (ζ.1, Int.fract ζ.2) ⟨hq.le, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [hζ] at h
    exact hclose h

end Escape

section Nondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- **Nondegenerate Floer pairs of pants.** A Floer pair of pants `u : S → M` for the data `(K, J)`
is nondegenerate if for a chart `Φ` along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart`), a torsion-free connection on `TM` and some
`1 < p < ∞` the linearized Floer operator in the chart is an isomorphism from `W^{1,p}_0(S, F)` to
`Lᵖ(S, F)`, for the cylindrical metric of `S`. The complex inner product space `F` is the model of
the fibres of `u^* TM`. The definition constrains the linearization only: that `u` solves the Floer
equation is stated separately, by `TauCeti.SmoothTwoForm.IsFloerPairOfPants`.

If `u` has index `0`, the operator is an isomorphism as soon as it is onto, as for regular data: see
`TauCeti.SmoothTwoForm.IsFloerPairOfPants.exists_chart_isNondegenerate_of_index_eq_zero`. -/
def IsNondegenerateFloerPairOfPants (σ : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)) (u : ℝ × ℝ → M) : Prop :=
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerPairOfPantsChart σ K J u Φ r ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p ≠ ∞ ∧
        Bijective ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
            (σ.floerFrameConformalJetCoeff cov cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u u' : ℝ × ℝ → M}

/-- The defining property of nondegenerate Floer pairs of pants. -/
theorem isNondegenerateFloerPairOfPants_iff : IsNondegenerateFloerPairOfPants F σ K J u ↔
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerPairOfPantsChart σ K J u Φ r ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p ≠ ∞ ∧
        Bijective ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
            (σ.floerFrameConformalJetCoeff cov cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL) :=
  Iff.rfl

/-- Nondegeneracy of a Floer pair of pants depends only on its values on `S`. -/
theorem IsNondegenerateFloerPairOfPants.congr (hu : IsNondegenerateFloerPairOfPants F σ K J u)
    (h : EqOn u u' thricePuncturedSphereReal) : IsNondegenerateFloerPairOfPants F σ K J u' :=
  let ⟨Φ, r, hΦ, h'⟩ := hu
  ⟨Φ, r, hΦ.congr h, h'⟩

end Nondegenerate

section Isolated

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

/-- **Regular Floer pairs of pants of index `0` are nondegenerate.** Let `(M, σ)` be a closed
symplectic manifold and `F` a complex inner product space of the real dimension of `M`. Let `K` and
`J` be smooth Floer data, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`,
with `J` compatible with `σ`. Then every Floer pair of pants `u` of index `0` with nondegenerate
contractible orbits has a chart with uniform coefficients such that `u` is nondegenerate as soon as
the linearized operator in this chart, for some smooth torsion-free connection and some
`2 ≤ p < ∞`, is onto. -/
theorem IsFloerPairOfPants.exists_chart_isNondegenerate_of_index_eq_zero
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E)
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
    (κ : ∀ q, OrbitCapClass a c (x q)) (hind : hu.index hσ hc hHs κ = 0) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerPairOfPantsChart σ K J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 ≤ p → p ≠ ∞ →
        Surjective ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
              (σ.floerFrameConformalJetCoeff cov cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
                fun z ↦ fiberChartFrame I Φ z 0)).comp
            (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL) →
        IsNondegenerateFloerPairOfPants F σ K J u := by
  obtain ⟨Φ, r, hΦ, h⟩ :=
    hu.exists_isFloerPairOfPantsChart hσ hc hF hK hKH hH hHs hJ hJc hJe hx κ
  refine ⟨Φ, r, hΦ, fun cov _ htor p hp hp₂ hpt hs ↦ ?_⟩
  obtain ⟨hDf, hDi⟩ := h cov htor hp₂ hpt
  exact ⟨Φ, r, hΦ, cov, htor, p, hp, ENNReal.one_lt_two.trans_le hp₂, hpt,
    ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hDf.finite_ker hs
      (hDi.trans hind)⟩

/-- Floer pairs of pants with the same orbits and the same class which converge pointwise have
convergent energies. -/
private theorem tendsto_setIntegral_floerEnergyDensity_of_productClass_eq
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) {v : ℕ → ℝ × ℝ → M}
    (hv : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (v k))
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hvu : ∀ k, (hv k).productClass κ = hu.productClass κ)
    (hlim : ∀ z ∈ thricePuncturedSphereReal, Tendsto (fun k ↦ v k z) atTop (𝓝 (u z))) :
    Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (v k) z) atTop
      (𝓝 (∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)) := by
  have hE {w : ℝ × ℝ → M}
      (hw : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) w) :=
    hw.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ ha hK hKH hH hHs hJ hJt
      hJe κ
  simp only [fun k ↦ hE (hv k), hE hu, hvu]
  -- The data are the values at `0` of a constant family over the real line.
  exact tendsto_const_nhds.sub <|
    hσ.tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm (I' := 𝓘(ℝ))
      (K := fun _ : ℝ ↦ K) (H := fun _ ↦ H) (A := {0}) (p := fun _ ↦ 0) (p₀ := 0)
      (fun p z hz x w ↦ ((hK z hz x w).of_le (by simp)).comp ((p, z), x)
        (contMDiff_fst.snd.prodMk contMDiff_snd).contMDiffAt) (fun _ _ ↦ hKH) (fun _ _ ↦ hH)
      (fun _ _ q ↦ (hHs q).of_le (by simp)) (fun _ ↦ rfl) rfl tendsto_const_nhds
      (fun k ↦ (hv k).contMDiffOn_one.continuousOn)
      (ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet hlim)

/-- **Nondegenerate Floer pairs of pants are isolated.** Let `σ` be a closed nondegenerate two-form
on a closed manifold `M`, whose integral over spheres is `a` of their Hurewicz classes. Let `K` and
`J` be smooth Floer data on the pair of pants, equal beyond the height `T₀` on every end `q` to
`H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`.
Let `u` be a nondegenerate Floer pair of pants with contractible orbits `x_q`, and `f` its
restriction to `S`. Then no other Floer pair of pants with the orbits `x_q` and the class of `u`
lies in a small neighbourhood of `f` in `C(S, M)`, that is, near `f` locally uniformly on `S`. -/
theorem IsNondegenerateFloerPairOfPants.eventually_nhds_eq
    (hnu : IsNondegenerateFloerPairOfPants F σ K J u)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) {f : C(thricePuncturedSphereReal, M)}
    (hf : ∀ z, f z = u z) :
    ∀ᶠ g in 𝓝 f, ∀ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.productClass κ = hu.productClass κ →
        (∀ z : thricePuncturedSphereReal, g z = v z) → g = f := by
  have hS := isOpen_thricePuncturedSphereReal
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have : LocallyCompactSpace thricePuncturedSphereReal := hS.locallyCompactSpace
  obtain ⟨Φ, r, hΦ, cov, htor, p, _, hp, hpt, hD⟩ := hnu
  obtain ⟨D, hDo, hdiag, hDu⟩ := hΦ.exists_isOpen_forall_eqOn hu hσ hK hJ htor hp hpt
    ⟨hD.1, by rw [hD.2.range_eq]; exact isClosed_univ⟩
  -- Otherwise there is a sequence of such solutions converging to `u` locally uniformly on `S`.
  by_contra hcon
  obtain ⟨g, hg, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h
  choose v hv hvu hgv hgf using h
  have hlim (z) (hz : z ∈ thricePuncturedSphereReal) :
      Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ v p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u z)) := by
    have h : Tendsto (fun p : ℕ × thricePuncturedSphereReal ↦ g p.1 p.2)
        (atTop ×ˢ 𝓝 ⟨z, hz⟩) (𝓝 (f ⟨z, hz⟩)) :=
      (continuous_eval.tendsto (f, (⟨z, hz⟩ : thricePuncturedSphereReal))).comp
        ((hg.comp tendsto_fst).prodMk_nhds tendsto_snd)
    rw [← hS.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hz⟩, ← map_id (f := atTop),
      prod_map_map_eq, tendsto_map'_iff, ← hf ⟨z, hz⟩]
    exact h.congr fun p ↦ hgv p.1 p.2
  obtain ⟨k, hk⟩ := (eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity hσ hK hKH hH
    hHs hJ hJt hJe hv hu hlim (tendsto_setIntegral_floerEnergyDensity_of_productClass_eq hσ ha hK
      hKH hH hHs hJ hJt hJe κ hv hu hvu fun z hz ↦
        (hlim z hz).comp (tendsto_id.prodMk tendsto_const_nhds)) hnd hDo hdiag).exists
  exact hgf k <| ContinuousMap.ext fun z ↦
    (hgv k z).trans ((hDu (hv k) hk z.property).symm.trans (hf z).symm)

end Isolated

end TauCeti.SmoothTwoForm
