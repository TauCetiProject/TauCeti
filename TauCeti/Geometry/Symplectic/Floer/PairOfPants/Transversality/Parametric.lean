/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Existence
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Parametric

/-!
# Local parametric transversality for Floer pairs of pants in a closed manifold

Let `(M, σ)` be a closed symplectic manifold, and let `u` be a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) for smooth data `(K, J)` on `S = ℂ ∖ {0, 1}`, with `J`
compatible with `σ`, whose asymptotic loops are contractible nondegenerate orbits. The linearized
Floer operator at `u` need not be onto. This file shows that if the index of `u` is at most `0`,
then for a generic small perturbation of `K` it is onto at every solution near `u`.

* `exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsFloerPairOfPants`: for every nonempty open set `O ⊆ S` and every
  neighbourhood `W` of the graph of `u` over `O` there are finitely many smooth Hamiltonians `δKᵢ`
  with compact support in `W` such that, for small `c` outside a nowhere dense subset of `ℝⁿ`, all
  solutions near `u` of the Floer equation of the data `(K + (∑ cᵢ δKᵢ) ds, J)` are regular.
* `TauCeti.SmoothTwoForm.IsFloerChart.ae_equation_of_isFloerPairOfPants`: the solutions
  in the theorem include the Floer pairs of pants for the perturbed data which are near `u`.

The solutions near `u` are written as `z ↦ Φ z (ξ z)` in a chart `Φ` along `u` with uniform
coefficients (`TauCeti.SmoothTwoForm.IsFloerChart`), for `ξ` near `0` in the space
`W^{1,p}_0(S, F)` of the cylindrical metric of `S`, with `2 < p < ∞`. Regular means that the
linearized equation at `ξ` has a solution in `W^{1,p}_0(S, F)` for every right-hand side in `Lᵖ`.

Nothing is assumed about the chart, the coefficients or the Fredholm property: such a chart exists
and the linearized operator in it is Fredholm with index the index of `u`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.exists_isFloerChart`), so the theorem for
general domains
(`exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) applies on `S`, which is connected. Since the variations
have compact support in `W`, taking `W ⊆ O × M` for a bounded `O` away from the punctures keeps the
perturbed data equal to `(K, J)` on the ends.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (transversality) and Section 8.1 (perturbed
  pseudoholomorphic curves).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Function MeasureTheory Metric Module Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

section Solutions

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {Φ : ℝ × ℝ → F → M} {r : ℝ}

/-- **Floer pairs of pants near `u` solve the weak equation in a chart along `u`.** Let `Φ` be a
chart along `u` with uniform coefficients for the data `(K, J)`, and let `v` be a Floer pair of
pants, with any asymptotic loops, for the perturbed data `(K + f ds, J)`. If `v z = Φ z (ξ z)` on
`S` for a differentiable `ξ` with values in the ball of the chart, whose orthonormal jet for the
cylindrical metric represents `ξ' ∈ W^{1,p}_0(S, F)`, `2 < p < ∞`, then `ξ'` satisfies the Floer
equation of the data `(J, K_s + f, K_t)` in the chart almost everywhere. -/
theorem IsFloerChart.ae_equation_of_isFloerPairOfPants
    (hΦ : IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r)
    {f : ℝ × ℝ → M → ℝ} {y : Puncture → ℝ → M}
    {v : ℝ × ℝ → M} (hv : IsFloerPairOfPants σ
      (fun w x ↦ K w x + f (equivRealProdCLM w) x • Complex.reCLM) J y v)
    {ξ : ℝ × ℝ → F} (hvξ : ∀ z ∈ thricePuncturedSphereReal, v z = Φ z (ξ z))
    (hξr : ∀ z ∈ thricePuncturedSphereReal, ξ z ∈ ball 0 r)
    (hξ : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ ξ z) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞)
    {ξ' : ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p}
    (hξ' : (ξ' : Lp (F × F × F) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
      =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
        orthonormalJet cylindricalWeight ξ) :
    let x := (ξ' : Lp (F × F × F) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight, (x z).2.1 +
      fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z
        (continuousValue p hasBoundedGeometry_cylindricalWeight ξ' z) (x z).2.2 +
      (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1 + f z x)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z
        (continuousValue p hasBoundedGeometry_cylindricalWeight ξ' z) = 0 := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hS := isOpen_thricePuncturedSphereReal
  have hΦd (z) (hz : z ∈ thricePuncturedSphereReal) :
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, ξ z) :=
    (hΦ.contMDiffOn.contMDiffAt ((hS.prod isOpen_ball).mem_nhds ⟨hz, hξr z hz⟩)).mdifferentiableAt
      (by simp)
  refine σ.ae_fiberChart_equation_of_floerOperator_eq_zero _ _ _
    hasBoundedGeometry_cylindricalWeight hp hpt hΦd
    (fun z hz ↦ hΦ.isInvertible z hz _ (hξr z hz)) hξ hξ' fun z hz ↦ ?_
  simpa using (hv.congr (u' := fun z ↦ Φ z (ξ z)) hvξ).floerOperator_eq_zero hz

omit [FiniteDimensional ℂ F] in
/-- **The data in a chart along `u` satisfy the regularity hypotheses of the general theorems.** For
a chart along `u` with uniform coefficients for smooth data `(K, J)`, at a Floer pair of pants `u`:
the structure `J` and the Hamiltonian fields of the components of `K` are differentiable along the
zero section, which solves the Floer equation; the chart is `C²` with coefficients uniformly `C¹`;
and the component `K_s` is differentiable at the points of the chart. -/
private theorem IsFloerChart.regularity
    (hΦ : IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r)
    {y : Puncture → ℝ → M}
    (hu : IsFloerPairOfPants σ K J y u) (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) :
    let S := thricePuncturedSphereReal
    let J' := fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap
    let Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1
    let Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I
    (∀ z ∈ S, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J' z x)) (Φ z 0)) ∧
    (∀ z ∈ S, MDiffAt (T% (σ.hamiltonianVectorField (Ks z))) (Φ z 0)) ∧
    (∀ z ∈ S, MDiffAt (T% (σ.hamiltonianVectorField (Kt z))) (Φ z 0)) ∧
    (∀ z ∈ S, σ.floerOperator J' Ks Kt (fun w ↦ Φ w 0) z = 0) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I ((1 : ℕ) + 1) (uncurry Φ) (S ×ˢ ball 0 r) ∧
    IsUniformlyContDiffOn 1 S (ball 0 r) (fiberChartStructure J' Φ) ∧
    IsUniformlyContDiffOn 1 S (ball 0 r)
      (fun z y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder J' Ks Kt Φ z y) ∧
    ∀ z ∈ S, ∀ y ∈ ball (0 : F) r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y) := by
  have hslice (z : ℝ × ℝ) (y : M) : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) (⊤ : ℕ∞)
      (fun y : M ↦ (z, y)) y := contMDiffAt_const.prodMk contMDiffAt_id
  exact ⟨fun z hz ↦ (contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (n := 1)
      ((hJ _).of_le (by simp)) hz).mdifferentiableAt one_ne_zero,
    fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
      ((hK z hz _ 1).of_le (by simp)),
    fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
      ((hK z hz _ Complex.I).of_le (by simp)),
    hΦ.floerOperator_eq_zero isOpen_thricePuncturedSphereReal hu.isComplexLinearMap,
    hΦ.contMDiffOn.of_le (by simp),
    isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_structure,
    isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_zerothOrder,
    fun z hz y _ ↦ ((hK z hz _ 1).comp _ (hslice z _)).mdifferentiableAt (by simp)⟩

end Solutions

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

/-- **Local parametric transversality for Floer pairs of pants in a closed symplectic manifold.**
Let `(M, σ)` be a closed symplectic manifold, `F` a complex inner product space of the real
dimension of `M`, and `2 < p < ∞`. Let `K` and `J` be smooth Floer data on the pair of pants `S`,
equal beyond the height `T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic Hamiltonians
`H_q` and, in the positive end chart, to `J_q(t)`, with `J` compatible with `σ`. Let `u` be a Floer
pair of pants with contractible asymptotic orbits `x_q`, nondegenerate as fixed points of the
time-one maps, whose index (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`) is at most `0`. Let
`W` be a neighbourhood of the graph of `u` over a nonempty open set `O ⊆ S`.

Then there are a chart `Φ` along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.IsFloerChart`), finitely many smooth families `δK₁, …, δK_n` of
Hamiltonians with compact support in `W`, a neighbourhood `U'` of `(0, 0)` in `W^{1,p}_0(S, F) × ℝⁿ`
and a nowhere dense set `N ⊆ ℝⁿ` with the following property. For `(ξ, b) ∈ U'` the values of `ξ`
lie in the ball of the chart, and if `ξ` solves the Floer equation of the data `(J, K_s + ∑ bᵢ δKᵢ,
K_t)` in the chart and `b ∉ N`, then the linearization of this equation at `ξ` is onto: for every `φ
∈ Lᵖ` there is `h ∈ W^{1,p}_0(S, F)` with `h_s + A(z, ξ) h_t + (∂_y A(z, ξ) h) ξ_t + ρ^(-1/2) ∂_y
G_b(z, ξ) h = φ`, where `A` is the structure `J` in the chart, `G_b` the zeroth-order term of the
perturbed data and `ρ` the cylindrical weight.

The equations are stated almost everywhere, for the weak derivatives of `ξ` and `h` in the
orthonormal frame of the cylindrical metric. By
`TauCeti.SmoothTwoForm.IsFloerChart.ae_equation_of_isFloerPairOfPants` they hold for the
Floer pairs of pants `z ↦ Φ z (ξ z)` of the perturbed data. -/
theorem
    IsFloerPairOfPants.exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq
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
    (κ : ∀ q, OrbitCapClass a c (x q)) (hind : hu.index hσ hc hHs κ ≤ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) {W : Set ((ℝ × ℝ) × M)}
    (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r ∧
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → M → ℝ),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (δK i)) ∧
        HasCompactSupport (uncurry (δK i)) ∧ tsupport (uncurry (δK i)) ⊆ W) ∧
      ∃ U' ∈ 𝓝 (0 :
        ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p × (Fin n → ℝ)),
      ∃ N : Set (Fin n → ℝ), IsNowhereDense N ∧ ∀ ξ b, (ξ, b) ∈ U' →
        let e := continuousValue p hasBoundedGeometry_cylindricalWeight
        let μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
        let A := fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ
        let G := fun z y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1 + ∑ i, b i * δK i z x)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y
        let x := (ξ : Lp (F × F × F) p μ)
        (∀ z, ‖e ξ z‖ < r) ∧
          ((∀ᵐ z ∂μ, (x z).2.1 + A z (e ξ z) (x z).2.2 + G z (e ξ z) = 0) →
            b ∉ N → ∀ φ : Lp F p μ,
            ∃ h : ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p,
              ∀ᵐ z ∂μ, ((h : Lp (F × F × F) p μ) z).2.1 +
                A z (e ξ z) ((h : Lp (F × F × F) p μ) z).2.2 +
                fderiv ℝ (A z) (e ξ z) (e h z) (x z).2.2 +
                fderiv ℝ (G z) (e ξ z) (e h z) = φ z) := by
  obtain ⟨Φ, r, hΦ, hfred⟩ :=
    hu.exists_isFloerChart (F := F) hσ hc hF hK hKH hH hHs hJ hJc hJe hx κ
  refine ⟨Φ, r, hΦ, ?_⟩
  obtain ⟨cov, _, htor⟩ := exists_contMDiffCovariantDerivative_isTorsionFree I M
  obtain ⟨hD, hDind⟩ := hfred cov htor hp.le hpt
  have hσ' := hσ.isNondegenerate
  obtain ⟨hJd, hXs, hXt, hF₀, hΦ₂, hA, hG, hKs⟩ := hΦ.regularity hu hσ' hK hJ
  exact hσ'.exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq
    htor hasBoundedGeometry_cylindricalWeight hΦ.pos hΦ.isInvertible hJd hXs hXt hF₀ hp hpt
    isConnected_thricePuncturedSphereReal.isPreconnected (m := 1) hΦ₂ hA hG hΦ.apply_I_smul hKs hD
    ((Int.toNat_eq_zero.2 (hDind.trans_le hind)).trans_lt one_pos) hO hOne hOS
    fun z hz ↦ by simpa only [hΦ.apply_zero z (hOS hz)] using hW z hz

end TauCeti.SmoothTwoForm
