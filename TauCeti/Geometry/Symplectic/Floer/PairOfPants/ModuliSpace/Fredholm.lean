/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.Chart

/-!
# The linearized operator at a point of the moduli space of Floer pairs of pants

Let `σ` be a nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be smooth Floer
data on the pair of pants `S = ℂ ∖ {0, 1}`, cylindrical far out on the ends, with `J` tamed by `σ`.
Let `u` be a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) whose asymptotic loops
are contractible nondegenerate one-periodic orbits `x_q` of the Hamiltonians `H_q` at the ends. This
file proves that the linearized Floer operator along `u`, read in a unitary frame along `u` which
far out on every end is a unitary frame near the orbit, is Fredholm
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff`), and
that in a closed symplectic manifold its index is

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`

(`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the
namespace `TauCeti.SmoothTwoForm`), the virtual dimension of the moduli space at `u`.

The Fredholm and index theorems for the linearized operator along a solution `u`
(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff` and
`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`)
assume that `∂_s u → 0` in the tangent bundle along the ends. The points of the moduli space are
only known to have finite energy and `C⁰`-convergent ends. That `∂_s u → 0` for them is
`TauCeti.SmoothTwoForm.IsFloerPairOfPants.tendsto_curveVelocity_fst`, so no condition on the
derivatives of `u` is left.

The Floer equation near `u` is a smooth equation in the Sobolev space `W^{1,p}` of sections for
`p > 2`, and its linearization is the operator above from `W^{1,p}_0` to `Lᵖ`, for the norms of the
cylindrical metric of `S`. In the frame its principal part is `∂s + i ∂t`, so by the exponent
independence of the Fredholm index on `S`
(`TauCeti.Floer.isFredholm_and_index_eq_of_ae_apply_eq_pairOfPants`) it is Fredholm for every
`2 ≤ p < ∞`, with the index of the operator on `W^{1,2}`
(`isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_index` and
`isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 2.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Spectral invariants with bulk, quasi-morphisms and
  Lagrangian Floer theory*, arXiv:1105.5123v3 (2017), Proposition 11.6 (4), on the dimension of the
  moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Function Set Filter MeasureTheory CategoryTheory
  AlgebraicTopology TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold HomotopyGroup
open scoped Topology Manifold ENNReal

namespace TauCeti.SmoothTwoForm

open Floer

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The regularity of the data and of the ends -/

section Data

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I (⊤ : ℕ∞) M] {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}

/-- A family `J` over the pair of pants which is smooth in the charts of `M` is a smooth section of
the bundle of endomorphisms of the tangent spaces. -/
private theorem contMDiffAt_mk_structure
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x) :=
  contMDiffAt_mk_of_contDiffWithinAt_almostComplexInChartAt
    ((hJ x).contDiffAt (prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz)
      (extChartAt_target_mem_nhds x))).contDiffWithinAt

/-- End structures `J_q(t)` of a family `J` which is smooth in the charts of `M` form a `C¹` section
of the bundle of endomorphisms of the tangent spaces, since they are the structures of `J` along a
circle far out on the end `q`. -/
private theorem contMDiff_mk_endStructure
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) (q : Puncture) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap) := by
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) 1
      fun p : ℝ × M ↦ (positiveEndChart q (max T₀ 1, p.1), p.2) :=
    (((contDiff_positiveEndChart q 1).comp
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine fun p ↦ ContMDiffAt.congr_of_eventuallyEq
    (((contMDiffAt_mk_structure hJ
      (positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos)) p.2).of_le
      (by simp)).comp p (hmap p)) (.of_forall fun p ↦ ?_)
  simp only [comp_apply, hJe q _ p.1 p.2 (le_max_left T₀ 1)]

end Data

/-! ### The Fredholm property -/

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **The linearized Floer operator at a Floer pair of pants is Fredholm.** Let `M` be a closed
manifold with a nondegenerate two-form `σ`, and let `K` and `J` be smooth Floer data on the pair of
pants `S`, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic
Hamiltonians `H_q` and, in the positive end chart, to `J_q(t)`, with `J` tamed by `σ`. Let `u` be a
Floer pair of pants whose asymptotic loops are contractible one-periodic orbits `x_q` of the `H_q`,
read in the positive end charts, nondegenerate as fixed points of the time-one maps.

Let `χ` be a frame along `u` modelled on a complex inner product space `F`, which is `C¹` on `S`,
carries `i` to `J` and `Im ⟪·, ·⟫` to `σ`, converges along the ends to frames along the loops of the
`x_q`, and beyond `T₀` on the end `q` is `Θ_q(t)(u)` for a unitary frame `Θ_q` near the orbit `x_q`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). Then the linearized Floer operator along `u` for a
torsion-free connection, read in the frame `χ` on conformal jets for the cylindrical weight of `S`,
is a Fredholm operator `W^{1,2}_0(S, F) → L²(S, F)`. Nothing is assumed about the derivatives of `u`
along the ends. -/
theorem IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v) :
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm :=
  hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ hΘ hχe cov htor hH hHs hKH hJe
    (contMDiff_mk_endStructure hJ hJe)
    (fun _ hz ↦ (contMDiffAt_mk_structure hJ hz _).of_le (by simp))
    (fun v z hz ↦ (hK z hz (u z) v).of_le (by simp)) hu.isComplexLinearMap
    (fun q t _ ↦ (hu.tendsto_curveVelocity_fst hσ hK hKH hH hHs hJ hJt hJe q t).mono_left
      (prod_mono le_rfl nhdsWithin_le_nhds)) hχJ hx

/-- **The linearized Floer operator at a Floer pair of pants is Fredholm on `W^{1,p}`**, with an
index that does not depend on `p`. Let the data `σ`, `K`, `H_q`, `J`, `J_q`, the Floer pair of pants
`u` with nondegenerate asymptotic orbits and the frame `χ` along `u` be as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff`. Then for every `2 ≤ p < ∞` the linearized
Floer operator along `u`, read in the frame `χ`, is a Fredholm operator
`W^{1,p}_0(S, F) → Lᵖ(S, F)` for the norms of the cylindrical metric of `S`, and its index is that
of the operator `W^{1,2}_0(S, F) → L²(S, F)`. -/
theorem IsFloerPairOfPants.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_index
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)] :
    let C := σ.floerFrameConformalJetCoeff cov cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u
      fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
    let D := (jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight) C).comp
      (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL
    D.IsFredholm ∧ D.index =
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) C).comp
        (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).index :=
  isFredholm_and_index_eq_of_ae_apply_eq_pairOfPants
    (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self
    (hχJ.memLp_top_floerFrameConformalJetCoeff hσ hΘ hχe cov htor hH hHs hKH hJe
      (contMDiff_mk_endStructure hJ hJe)
      (fun _ hz ↦ (contMDiffAt_mk_structure hJ hz _).of_le (by simp))
      (fun v z hz ↦ (hK z hz (u z) v).of_le (by simp)) hu.isComplexLinearMap
      fun q t _ ↦ (hu.tendsto_curveVelocity_fst hσ hK hKH hH hHs hJ hJt hJe q t).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds))
    (.of_forall fun z b d ↦ by simp [floerFrameConformalJetCoeff_apply]) hp hpt
    (hu.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ cov htor hK hKH hH hHs hJ hJt hJe hx
      hχ hχJ hΘ hχe)

end Fredholm

/-! ### The index -/

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **The virtual dimension of the moduli space of Floer pairs of pants.** Let `(M, σ)` be a closed
symplectic manifold, and let the data `K`, `J`, the Floer pair of pants `u` with nondegenerate
asymptotic orbits `x_q` and the frame `χ` along `u`, modelled on a complex inner product space `F`
of dimension `n`, be as in `isFredholm_jetOperator_floerFrameConformalJetCoeff`. Then the linearized
Floer operator `W^{1,2}_0(S, F) → L²(S, F)` along `u` is Fredholm, and for all cap classes `κ_q` of
the orbits its index is

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

where `A` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along
`u` (`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`, `c₁(A)` is the value on
`A` of a homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical classes
(the hypothesis `hc`), and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.grading`). -/
theorem IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    (κ : ∀ q, OrbitCapClass ω c (x q)) :
    let D := (jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL
    let μ (q : Puncture) : ℤ := CappedOrbit.grading
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
      (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
      (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
      hc ⟨x q, κ q⟩
    D.IsFredholm ∧
      D.index = 2 * PeriodGroup.chern _ _ (SphericalCapClass.pairOfPantsGlue hχ.continuousOn_map
          (hχ.tendsto_map_input (by decide)) (hχ.tendsto_map_input (by decide))
          hχ.tendsto_map_output (OrbitCapClass.toSphericalCapClass (κ .zero))
          (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
            OrbitCapClass.toSphericalCapClass (κ .inf)) +
        μ .zero + μ .one - μ .inf - Module.finrank ℂ F :=
  hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq hσ hc cov htor hH hHs hKH hJe
    (contMDiff_mk_endStructure hJ hJe)
    (fun _ hz ↦ (contMDiffAt_mk_structure hJ hz _).of_le (by simp))
    (fun v z hz ↦ (hK z hz (u z) v).of_le (by simp)) hu.isComplexLinearMap hx
    (fun q t _ ↦ (hu.tendsto_curveVelocity_fst hσ.isNondegenerate hK hKH hH hHs hJ hJt hJe q
      t).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)) hχJ hΘ hχe κ

/-- **The virtual dimension of the moduli space of Floer pairs of pants, on `W^{1,p}`.** In the
situation of `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, for every
`2 ≤ p < ∞` the linearized Floer operator `W^{1,p}_0(S, F) → Lᵖ(S, F)` along `u`, for the norms of
the cylindrical metric of `S`, is Fredholm, and for all cap classes `κ_q` of the orbits its index is

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`. -/
theorem IsFloerPairOfPants.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    (κ : ∀ q, OrbitCapClass ω c (x q))
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)] :
    let D := (jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL
    let μ (q : Puncture) : ℤ := CappedOrbit.grading
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
      (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
      (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
      hc ⟨x q, κ q⟩
    D.IsFredholm ∧
      D.index = 2 * PeriodGroup.chern _ _ (SphericalCapClass.pairOfPantsGlue hχ.continuousOn_map
          (hχ.tendsto_map_input (by decide)) (hχ.tendsto_map_input (by decide))
          hχ.tendsto_map_output (OrbitCapClass.toSphericalCapClass (κ .zero))
          (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
            OrbitCapClass.toSphericalCapClass (κ .inf)) +
        μ .zero + μ .one - μ .inf - Module.finrank ℂ F := by
  have h := hu.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_index
    hσ.isNondegenerate cov htor hK hKH hH hHs hJ hJt hJe hx hχ hχJ hΘ hχe hp hpt
  exact ⟨h.1, h.2.trans (hu.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq hσ hc
    cov htor hK hKH hH hHs hJ hJt hJe hx hχ hχJ hΘ hχe κ).2⟩

end Index

end TauCeti.SmoothTwoForm
