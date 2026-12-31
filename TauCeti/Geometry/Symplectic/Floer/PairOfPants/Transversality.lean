/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Linearization.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Evaluation
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Hamiltonian variations make the operator of a pair of pants in a closed manifold onto

Let `M` be a closed manifold with a nondegenerate two-form `σ`, for example a closed symplectic
manifold, and let `u` be a solution of the Floer equation `(du - X_K)^{0,1} = 0` on the pair of
pants `S = ℂ ∖ {0, 1}` whose ends converge to contractible nondegenerate one-periodic orbits. The
linearized Floer operator along `u`, read in a unitary frame, is a Fredholm operator
`D_u : W^{1,2}_0(S, F) → L²(S, F)` for the cylindrical metric of `S`
(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff`). It need not
be onto. The core of the pair of pants is an inhomogeneous region, where the Hamiltonian
perturbation is free, and transversality for the moduli spaces of pairs of pants is achieved by
varying it there.

This file proves that finitely many such variations suffice for a given `u`: for any nonempty open
set `O ⊆ S` and any neighbourhood `W` of the graph of `u` over `O`, there are Hamiltonian variations
`y₁, …, y_N` supported in `W` (`TauCeti.SmoothTwoForm.frameHamiltonianVariationsOn`) for which

`(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ`

maps `W^{1,2}_0(S, F) × ℝᴺ` onto `L²(S, F)`
(`exists_surjective_coprod_frameHamiltonianVariationsOn`, in the namespace
`TauCeti.Floer.IsPairOfPantsFrame`). This is the linearization at `(u, 0)` of the Floer operator of
the family of perturbations `K_s + ∑ cᵢ δKᵢ`. The map `u` may be constant on `O`. For a symplectic
vector space in place of `M` this is
`TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_pairOfPants`; there
an arbitrarily small perturbation makes the operators of all solutions in a compact set onto
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Existence`).

The proof applies the detection of the cokernel by Hamiltonian variations,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_surjective_coprod_frameHamiltonianVariationsOn`, to
the connected open set `S`.

**Evaluation at marked points.** Products with incidence conditions, and spheres attached at
interior points, also involve the values of the solutions at points of `S`. On `W^{1,p}_0(S, F)`,
`2 < p < ∞`, where sections are continuous, the range of `D_u` together with evaluation at finitely
many points of `S`, and the Hamiltonian variations supported in `W`, span a dense subspace of the
pairs of an element of `Lᵖ` and a tuple of values which agree at coinciding points
(`TauCeti.Floer.IsComplexPairOfPantsFrame.topologicalClosure_range_prod_pointEval_sup_eq`). Here the
asymptotic orbits may be degenerate, since no Fredholm property is used.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
open scoped Topology Manifold ENNReal

namespace TauCeti.Floer

open SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Finitely many Hamiltonian variations make the linearized operator of a pair of pants in a
closed manifold onto.** Let `M` be a closed manifold with a nondegenerate two-form `σ`. Let `K` be a
perturbation on the pair of pants `S`, equal to `H_q(t) dt` beyond the height `T₀` on every end `q`
for smooth one-periodic Hamiltonians `H_q`, let `J` be almost complex structures which there are
`J_q(t)` in the positive end chart, and suppose that near the graph of `u` the `J` are `C¹` and `K`
is `C²`. Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on `S`, and let its derivative
`∂_s (u ∘ φ'_q)` in every positive end chart tend to `0` over a contractible one-periodic orbit
`x_q` of `H_q`, nondegenerate as a fixed point of the time-one map.

Let `χ` be a frame along `u` modelled on a complex inner product space `F`, which is `C¹` on `S`,
carries `i` to `J` and `Im ⟪·, ·⟫` to `σ`, and converges along the ends to frames along the loops of
the `x_q`. Suppose that beyond `T₀` on the end `q` it is `Θ_q(t)(u)` for a unitary frame `Θ_q` near
the orbit `x_q` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Let `D_u : W^{1,2}_0(S, F) → L²(S, F)` be the linearized Floer operator along `u` for a torsion-free
connection, read in the frame `χ` on conformal jets for the cylindrical weight of `S`. Then for
every nonempty open set `O ⊆ S` and every neighbourhood `W` of the graph of `u` over `O` there are
finitely many Hamiltonian variations `y₁, …, y_N` supported in `W`, the classes of the fields
`-X_{δKᵢ}(u)` read in the frame for smooth `δKᵢ` with compact support in `W`, such that
`(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` maps `W^{1,2}_0(S, F) × ℝᴺ` onto `L²(S, F)`. -/
theorem IsPairOfPantsFrame.exists_surjective_coprod_frameHamiltonianVariationsOn
    (hσ : σ.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (hus : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal)
    {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp F 2 (volume.restrict thricePuncturedSphereReal)),
      (∀ i, y i ∈ σ.frameHamiltonianVariationsOn thricePuncturedSphereReal 2
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
      Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
            (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              (Fintype.linearCombination ℝ y).toContinuousLinearMap) :=
  hσ.exists_surjective_coprod_frameHamiltonianVariationsOn isWeight_cylindricalWeight
    isConnected_thricePuncturedSphereReal.isPreconnected
    (hχJ.memLp_top_floerFrameConformalJetCoeff hσ hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK hfl hus)
    hO hOne hOS (fun v z hz ↦ (hχJ.contMDiffAt v z (hOS hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hχJ.isInvertible z (hOS hz)) hW
    (hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ hΘ hχe cov htor hH hHs hKH hJe hJq hJ
      hK hfl hus hχJ hx)

/-- **Hamiltonian variations and evaluation at marked points of a pair of pants in a closed
manifold.** Let `M` be a closed manifold with a nondegenerate two-form `σ`, and let the data
`(J, K)`, equal to `J_q(t)` and `H_q(t) dt` beyond the height `T₀` on every end `q` of the pair of
pants `S`, and the solution `u` of the Floer equation be as in
`TauCeti.Floer.IsPairOfPantsFrame.exists_surjective_coprod_frameHamiltonianVariationsOn`, except
that the one-periodic orbits `x_q` to which the ends converge may be degenerate. Let `χ` be a frame
along `u`, `C¹` on `S`, which carries `i` to `J` and is a unitary frame `Θ_q(t)(u)` near the orbit
`x_q` beyond `T₀` on the end `q`.

Let `2 < p < ∞`, and let `D_u : W^{1,p}_0(S, F) → Lᵖ(S, F)` be the linearized Floer operator along
`u` read in the frame, for the cylindrical metric of `S`. Let `O ⊆ S` be open and nonempty, `W` a
neighbourhood of the graph of `u` over `O`, and `z i` finitely many points of `S`, possibly with
repetitions. Then the pairs `(D_u ξ + d, (ξ (z i))ᵢ)`, with `d` in the span of the Hamiltonian
variations supported in `W`, are dense in the pairs `(g, a)` for which `a` agrees at coinciding
points. -/
theorem IsComplexPairOfPantsFrame.topologicalClosure_range_prod_pointEval_sup_eq
    (hσ : σ.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hus : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal)
    {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞) {κ : Type*} [Finite κ] {z : κ → ℝ × ℝ}
    (hz : ∀ i, z i ∈ thricePuncturedSphereReal) :
    ((((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
            (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL).prod
              (pointEval p hasBoundedGeometry_cylindricalWeight z)).range ⊔
      (Submodule.span ℝ (σ.conformalFrameHamiltonianVariationsOn thricePuncturedSphereReal
        cylindricalWeight p (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W)).prod
          ⊥).topologicalClosure =
      (⊤ : Submodule ℝ (Lp F p (areaMeasure thricePuncturedSphereReal cylindricalWeight))).prod
        (LinearMap.funLeft ℝ F z).range := by
  have hM := MemLp.mono_ac_top (E := F × F × F →L[ℝ] F)
    (hχJ.memLp_top_floerFrameConformalJetCoeff hσ hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK hfl hus)
    (areaMeasure_absolutelyContinuous (ρ := cylindricalWeight))
  have hc : ∀ v, ContinuousOn (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) O :=
    fun v z hz ↦ (hχJ.contMDiffAt v z (hOS hz)).continuousAt.continuousWithinAt
  have hi : ∀ z ∈ O, (χ z : F →L[ℝ] TangentSpace I (u z)).IsInvertible :=
    fun z hz ↦ hχJ.isInvertible z (hOS hz)
  exact hσ.topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq
    hM hO hOne hOS hc hi hW hasBoundedGeometry_cylindricalWeight hp hpt
    isConnected_thricePuncturedSphereReal.isPreconnected hz

end TauCeti.Floer
