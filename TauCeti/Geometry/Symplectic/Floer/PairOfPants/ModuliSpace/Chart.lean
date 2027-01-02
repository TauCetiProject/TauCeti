/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.UnitaryFrame.Chart

/-!
# Charts along a Floer pair of pants with uniform coefficients

Let `(M, σ)` be a closed symplectic manifold and let `u` be a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) for smooth data `(K, J)` on `S = ℂ ∖ {0, 1}`, equal to
`H_q(t) dt` and `J_q(t)` far out on every end `q`, with `J` compatible with `σ`, and with
contractible nondegenerate asymptotic orbits. This file shows that `u` has a chart
`Φ : S × F → M` with uniform coefficients for the cylindrical weight of `S`
(`TauCeti.SmoothTwoForm.IsFloerChart`), in which the linearized Floer operator is Fredholm. In such
a chart the Floer equation near `u` is an equation for sections `ξ : S → F` in the Sobolev space
`W^{1,p}` of the cylindrical metric.

* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.exists_isFloerChart`: every Floer pair of pants with
  nondegenerate contractible orbits has such a chart, in which the linearized Floer operator
  `W^{1,p}_0(S, F) → Lᵖ(S, F)` is Fredholm for `2 ≤ p < ∞`, with index the index of `u`
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`).
* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.floerOperator_eq_zero`: the Floer operator vanishes at
  a Floer pair of pants.

The chart is the exponential chart `Φ z y = exp_{u z} (χ z y)` of a Riemannian metric on `M` in a
unitary frame `χ` along `u` which, far out on every end, is a unitary frame near the orbit, and in
which the second derivatives of the coefficients in the fibre are bounded on `S`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_forall_norm_iteratedFDeriv_le`), so
that `TauCeti.SmoothTwoForm.exists_isFloerChart_of_forall_norm_iteratedFDeriv_le` applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.1 and 3.5, on the operator in exponential charts.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the operator in exponential charts along surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function Module Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Manifold
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

/-- The Floer operator vanishes on `S` at a Floer pair of pants. -/
theorem IsFloerPairOfPants.floerOperator_eq_zero {E G M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M}
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
    {x : Puncture → ℝ → M} {v : ℝ × ℝ → M} (hv : IsFloerPairOfPants σ K J x v) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) v z = 0 :=
  (σ.floerOperator_eq_zero_iff J _ _ ((hv.contMDiffOn_one.contMDiffAt
    (isOpen_thricePuncturedSphereReal.mem_nhds hz)).mdifferentiableAt one_ne_zero)).2
      (hv.isComplexLinearMap z hz)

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
(`TauCeti.SmoothTwoForm.IsFloerChart`) such that, for every smooth torsion-free
connection and `2 ≤ p < ∞`, the linearized Floer operator `W^{1,p}_0(S, F) → Lᵖ(S, F)` along `u`,
read in the frame of the chart and in the cylindrical metric of `S`, is Fredholm of index the index
of `u` (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`), for all cap classes `κ_q` of the
orbits. -/
theorem exists_isFloerChart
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
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r ∧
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
  obtain ⟨r, hΦ⟩ :=
    exists_isFloerChart_of_forall_norm_iteratedFDeriv_le isWeight_cylindricalWeight
      hσ.isNondegenerate hK hJ hχs hχJ.apply_I_smul ha₀ (fun z hz v ↦ (hχa z hz v).1)
      ⟨r₀, hr₀, C, fun z hz ↦ ⟨(hC z hz).1, (hC z hz).2.2⟩⟩
  refine ⟨_, r, hΦ, fun cov _ htor p _ hp hpt ↦ ?_⟩
  have h := hu.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_index
    hσ.isNondegenerate cov htor hK hKH' hH hHs hJ hJt hJe' hx hχ hχJ hΘ hχe hp hpt
  have h₂ := hu.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_index hσ hc hHs cov
    htor hK hKH' hH hJ hJt hJe' hx hχ hχJ hΘ hχe κ
  rw [σ.floerFrameConformalJetCoeff_congr cov cylindricalWeight _ _ _
    (Φ := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    (totalSpaceMk_fiberChartFrame_riemannianExpChart_zero χ)]
  exact ⟨h.1, h.2.trans h₂.2⟩

end Index

end IsFloerPairOfPants

end TauCeti.SmoothTwoForm
