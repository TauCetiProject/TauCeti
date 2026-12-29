/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Class
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone

/-!
# The index of a Floer pair of pants

Let `u` be a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) in a closed symplectic
manifold `(M, σ)` of dimension `2n`, whose asymptotic loops are contractible one-periodic orbits
`x_q` of the end Hamiltonians `H_q`. Its **index** is

`ind(u) = 2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

read at cap classes `κ_q` of the orbits, where `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`) and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.hamiltonianGrading`). If the orbits are nondegenerate it is the Fredholm
index of the linearized operator at `u`, the virtual dimension of the moduli space of pairs of pants
near `u` (`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in
the namespace `TauCeti.SmoothTwoForm`, which is restated through the index here).

The index does not depend on the cap classes, and its parity depends only on the orbits. In a
spherically monotone manifold it determines the energy of `u`, up to the integrated curvature of the
perturbation and the augmented actions of the orbits (`TauCeti.Floer.augmentedAction`):

`E(u) = (τ / 2) (ind(u) + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(u)`.

This is the counterpart for pairs of pants of the index of a Floer trajectory
(`TauCeti.SmoothTwoForm.IsFloerTrajectory.index`).

The index and its independence of the caps do not involve the Floer equation, so they are stated for
every continuous map of `S` whose loops along the ends converge to the orbits
(`TauCeti.Floer.pairOfPantsIndex`).

## Main definitions

* `TauCeti.Floer.pairOfPantsIndex`: the index of a map of the pair of pants with contractible
  asymptotic orbits.
* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`: the index of a Floer pair of pants.

## Main results

* `TauCeti.Floer.pairOfPantsIndex_congr`, `TauCeti.Floer.pairOfPantsIndex_eq_pairOfPantsIndex`: the
  index of a map of the pair of pants depends only on its values on `S`, and not on the cap classes.

In the namespace `TauCeti.SmoothTwoForm.IsFloerPairOfPants`:

* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_index`: the index is the Fredholm
  index of the linearized Floer operator.
* `index_congr`: the index depends only on the values of the map on `S`.
* `index_eq_index`: the index does not depend on the cap classes.
* `even_index_sub`: the parity of the index.
* `setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub`: the energy of a Floer
  pair of pants in a spherically monotone manifold.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on the monotone case.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
  TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.Floer

/-! ### The index of a map of the pair of pants -/

section Map

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {u u' : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

variable (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hu : ContinuousOn u thricePuncturedSphereReal)
  (hin : ∀ q ≠ .inf, ∀ t : unitInterval,
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
  (hout : ∀ t : unitInterval,
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))

/-- The **index** `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n` of a map `u` of the pair
of pants, continuous on `S`, whose loops along the ends converge to contractible orbits `x_q` of the
Hamiltonians `H_q`, read at cap classes `κ_q` of the orbits. Here `A_u` is the class of `u` relative
to the `κ_q` (`TauCeti.Floer.pairOfPantsClass`) and `2n` is the dimension of the manifold. -/
def pairOfPantsIndex (κ : ∀ q, OrbitCapClass a c (x q)) : ℤ :=
  2 * PeriodGroup.chern _ _ (pairOfPantsClass hu hin hout κ) +
    CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
    CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
    (Module.finrank ℝ E / 2 : ℕ)

/-- The defining equation of `TauCeti.Floer.pairOfPantsIndex`. -/
theorem pairOfPantsIndex_def (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout κ =
      2 * PeriodGroup.chern _ _ (pairOfPantsClass hu hin hout κ) +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
        (Module.finrank ℝ E / 2 : ℕ) :=
  (rfl)

/-- **The index of a map of the pair of pants depends only on its values on `S`.** -/
theorem pairOfPantsIndex_congr (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (hin' : ∀ q ≠ .inf, ∀ t : unitInterval,
      Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
    (hout' : ∀ t : unitInterval,
      Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout κ = pairOfPantsIndex hσ hc hHs hu' hin' hout' κ := by
  rw [pairOfPantsIndex_def, pairOfPantsIndex_def,
    pairOfPantsClass_congr hu hin hout κ hu' hin' hout' h]

variable [PathConnectedSpace M]

/-- Changing one of the cap classes does not change the index. -/
private theorem pairOfPantsIndex_update (κ : ∀ q, OrbitCapClass a c (x q)) (q : Puncture)
    (k : OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout (Function.update κ q k) =
      pairOfPantsIndex hσ hc hHs hu hin hout κ := by
  obtain ⟨B, rfl⟩ : ∃ B : SphericalPeriodGroup a c, B +ᵥ κ q = k := ⟨k -ᵥ κ q, vsub_vadd _ _⟩
  rw [pairOfPantsIndex_def, pairOfPantsIndex_def]
  cases q <;>
  · simp only [pairOfPantsClass_update_zero, pairOfPantsClass_update_one,
      pairOfPantsClass_update_inf, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne, CappedOrbit.hamiltonianGrading, CappedOrbit.grading_vadd,
      PeriodGroup.degree_apply, map_sub, map_add]
    ring

/-- **The index of a map of the pair of pants does not depend on the cap classes.** Recapping an
orbit changes its grading by twice the first Chern number of the sphere glued in, and the class of
the map accordingly. -/
theorem pairOfPantsIndex_eq_pairOfPantsIndex (κ κ' : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout κ = pairOfPantsIndex hσ hc hHs hu hin hout κ' := by
  have h : κ = Function.update (Function.update (Function.update κ' .zero (κ .zero))
      .one (κ .one)) .inf (κ .inf) := by
    funext q
    cases q <;> simp
  rw [h, pairOfPantsIndex_update, pairOfPantsIndex_update, pairOfPantsIndex_update]

end Map

end TauCeti.Floer

/-! ### The index of a Floer pair of pants -/

namespace TauCeti.SmoothTwoForm.IsFloerPairOfPants

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

variable (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))

/-- The **index** `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n` of a Floer pair of pants
`u` with contractible asymptotic orbits `x_q`, read at cap classes `κ_q` of the orbits, where `A_u`
is the class of `u` relative to the `κ_q` and `2n` is the dimension of the manifold. For
nondegenerate orbits it is the index of the linearized Floer operator at `u`
(`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_index` in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`). -/
def index (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) : ℤ :=
  pairOfPantsIndex hσ hc hHs hu.contMDiffOn_one.continuousOn (fun _ ↦ hu.tendsto_input)
    hu.tendsto_output κ

/-- The index of a Floer pair of pants is the index `TauCeti.Floer.pairOfPantsIndex` of the map. -/
theorem index_eq_pairOfPantsIndex
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs κ = pairOfPantsIndex hσ hc hHs hu.contMDiffOn_one.continuousOn
      (fun _ ↦ hu.tendsto_input) hu.tendsto_output κ :=
  (rfl)

/-- The index of a Floer pair of pants in terms of its class relative to the cap classes. -/
theorem index_def (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs κ = 2 * PeriodGroup.chern _ _ (hu.productClass κ) +
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
      CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
      CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
      (Module.finrank ℝ E / 2 : ℕ) := by
  rw [index_eq_pairOfPantsIndex, pairOfPantsIndex_def, productClass_eq_pairOfPantsClass]

/-- **The index of a Floer pair of pants depends only on its values on `S`.** -/
theorem index_congr {u' : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hu' : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u')
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs κ = hu'.index hσ hc hHs κ :=
  pairOfPantsIndex_congr hσ hc hHs _ _ _ _ _ _ h κ

section Fredholm

open CovariantDerivative TauCeti.ConformalSobolev

attribute [local instance] InnerProductSpace.complexToReal

/-- **The index is the Fredholm index of the linearized Floer operator.** Under the assumptions of
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq` in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`, for a frame `χ` along `u` modelled on a complex inner
product space `F`, the linearized Floer operator `W^{1,2}_0(S, F) → L²(S, F)` along `u` is Fredholm
of index `ind(u)`, for all cap classes `κ_q` of the orbits. The complex dimension of `F` is half the
dimension of `M`, since `χ` identifies `F` with the tangent spaces of `M`. -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_index
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {T₀ : ℝ}
    {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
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
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    let D := (jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL
    D.IsFredholm ∧ D.index = hu.index hσ hc hHs κ := by
  intro D
  obtain ⟨hD, hDind⟩ := hu.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq hσ hc
    cov htor hK hKH hH hHs hJ hJt hJe hx hχ hχJ hΘ hχe κ
  have hF : Module.finrank ℝ F = Module.finrank ℝ E := (χ 0).toLinearEquiv.finrank_eq
  have hn : Module.finrank ℂ F = Module.finrank ℝ E / 2 := by
    rw [← hF, finrank_real_of_complex]
    lia
  refine ⟨hD, hDind.trans ?_⟩
  rw [index_def, hn]
  -- The gradings differ from `CappedOrbit.hamiltonianGrading` only in the proofs of smoothness of
  -- the slices `H_q(t)` that they take, whose statements agree after unfolding.
  rfl

end Fredholm

/-- **The parity of the index** of a Floer pair of pants is that of `μ(x_0) + μ(x_1) - μ(x_∞) - n`,
whatever the cap classes at which the gradings are read. -/
theorem even_index_sub (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ κ' : ∀ q, OrbitCapClass a c (x q)) :
    Even (hu.index hσ hc hHs κ -
      (CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ' .zero⟩ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ' .one⟩ -
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ' .inf⟩ -
        (Module.finrank ℝ E / 2 : ℕ))) := by
  have h (q : Puncture) :=
    CappedOrbit.even_hamiltonianGrading_sub hσ hc (hHs q) (κ q) (κ' q)
  have h₀ := h .zero
  have h₁ := h .one
  have h₂ := h .inf
  rw [index_def]
  rw [Int.even_iff] at *
  lia

variable [PathConnectedSpace M]

/-- **The index does not depend on the cap classes.** Recapping an orbit changes its grading by
twice the first Chern number of the sphere glued in, and the class of the pair of pants
accordingly. -/
theorem index_eq_index (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ κ' : ∀ q, OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs κ = hu.index hσ hc hHs κ' :=
  pairOfPantsIndex_eq_pairOfPantsIndex hσ hc hHs _ _ _ κ κ'

/-- **The energy of a Floer pair of pants in a spherically monotone manifold.** Let `(M, σ)` be a
closed connected symplectic manifold of dimension `2n` in which the area of every spherical class is
`τ` times its first Chern number. Let `K` and `J` be smooth Floer data on the pair of pants, equal
beyond the height `T₀` on every end `q` to `H_q(t) dt` and, in the positive end chart, to `J_q(t)`,
with `J` tamed by `σ`. The energy of a Floer pair of pants `u` with contractible orbits `x_q` is
`(τ / 2) (ind(u) + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(u)`, with the augmented actions `Â` of
the orbits (`TauCeti.Floer.augmentedAction`) and the curvature `R_K` of `K`. -/
theorem setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub {T₀ τ : ℝ}
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      τ / 2 * (hu.index hσ hc hHs κ + (Module.finrank ℝ E / 2 : ℕ)) +
        ∑ q, q.endSign * augmentedAction τ hσ ha hc (hHs q) (x q) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have h := hu.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc
    (fun y b ↦ by rw [← ha, ← hc, hmon _ (hurewiczIntHom_mem_sphericalClasses y b)])
    hK hKH hH hHs hJ hJt hJe κ κ
  -- `h` is stated with `CappedOrbit.action` and `CappedOrbit.grading`, of which
  -- `CappedOrbit.hamiltonianAction` and `CappedOrbit.hamiltonianGrading` are abbreviations.
  simp only [fun q ↦ augmentedAction_eq hσ ha hc (hHs q) hmon ⟨x q, κ q⟩, index_def,
    CappedOrbit.hamiltonianAction, CappedOrbit.hamiltonianGrading]
  dsimp only at h
  rw [h]
  generalize (Module.finrank ℝ E / 2 : ℕ) = n
  push_cast
  -- The gradings on the two sides take proofs of the smoothness of the slices `H_q(t)` whose
  -- statements differ by unfolding `Function.uncurry` and composition, so `ring` matches them only
  -- at default transparency.
  ring!

end TauCeti.SmoothTwoForm.IsFloerPairOfPants
