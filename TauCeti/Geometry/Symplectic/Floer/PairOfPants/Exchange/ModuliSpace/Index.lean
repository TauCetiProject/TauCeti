/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Energy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index

/-!
# The index of a recentred Floer pair of pants

Let `u` be a Floer pair of pants with the output end recentred at `c`, `|c| ≤ 1`
(`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`), with contractible asymptotic orbits `x_q`.
For cap classes `κ_q` of the orbits, its **index** is

`ind(u) = 2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

where `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.productClass`), `μ` is the grading of capped
orbits and `2n` is the dimension of the manifold. It does not depend on the `κ_q`, and for `c = 0`
it is the index of a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`), which
for nondegenerate orbits is the index of the linearized Floer operator.

In a closed symplectic manifold in which the area of every spherical class is `τ` times its first
Chern number the index determines the energy up to the curvature term:

`E(u) = (τ / 2) (ind(u) + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(u)`,

with the augmented actions `Â` of the orbits (`TauCeti.Floer.augmentedAction`), which do not depend
on any cap.

## Main definitions

* `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.index`: the index.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`:

* `index_eq_index`: the index does not depend on the cap classes.
* `index_congr`: the index depends only on the values of the map on `S`.
* `index_zero`: at `c = 0` the index is that of a Floer pair of pants.
* `setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub`: the energy in terms of
  the index in a spherically monotone manifold.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of a pair of pants and the graded commutativity of its product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on the monotone case.
-/

public section

noncomputable section

open Complex Function MeasureTheory Set AlgebraicTopology HomotopyGroup
  TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {c : ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

variable (hσ : σ.IsSymplectic)
  (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))

/-- The **index** `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n` of a Floer pair of pants
`u` with the output end recentred at `c`, `|c| ≤ 1`, and with contractible asymptotic orbits `x_q`,
read at cap classes `κ_q` of the orbits. Here `A_u` is the class of `u` relative to the `κ_q` and
`2n` is the dimension of the manifold. -/
def index (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) : ℤ :=
  pairOfPantsIndex hσ hch hHs (continuousOn_comp_exchangeMap hc hu.contMDiffOn_one.continuousOn)
    (fun _ ↦ hu.tendsto_comp_exchangeMap_input) hu.tendsto_comp_exchangeMap_output κ

/-- The index of a recentred Floer pair of pants is the index `TauCeti.Floer.pairOfPantsIndex` of
`u ∘ Φ_c`. -/
theorem index_eq_pairOfPantsIndex
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu.index hσ hch hHs hc κ = pairOfPantsIndex hσ hch hHs
      (continuousOn_comp_exchangeMap hc hu.contMDiffOn_one.continuousOn)
      (fun _ ↦ hu.tendsto_comp_exchangeMap_input) hu.tendsto_comp_exchangeMap_output κ :=
  (rfl)

/-- The index of a recentred Floer pair of pants in terms of its class relative to the cap
classes. -/
theorem index_def (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u)
    (hc : |c| ≤ 1) (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu.index hσ hch hHs hc κ = 2 * PeriodGroup.chern _ _ (hu.productClass hc κ) +
      CappedOrbit.hamiltonianGrading hσ hch (hHs .zero) ⟨x .zero, κ .zero⟩ +
      CappedOrbit.hamiltonianGrading hσ hch (hHs .one) ⟨x .one, κ .one⟩ -
      CappedOrbit.hamiltonianGrading hσ hch (hHs .inf) ⟨x .inf, κ .inf⟩ -
      (Module.finrank ℝ E / 2 : ℕ) := by
  rw [index_eq_pairOfPantsIndex, pairOfPantsIndex_def, productClass_eq_pairOfPantsClass]

/-- **The index of a recentred Floer pair of pants depends only on its values on `S`.** -/
theorem index_congr {u' : ℝ × ℝ → M}
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u)
    (hu' : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u') (hc : |c| ≤ 1)
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu.index hσ hch hHs hc κ = hu'.index hσ hch hHs hc κ := by
  rw [index_def, index_def, hu.productClass_congr hu' hc h]

/-- **Without recentring the index is that of a Floer pair of pants.** -/
theorem index_zero (hu : IsRecenteredFloerPairOfPants σ 0 K J (fun q ↦ (x q).val) u)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu.index hσ hch hHs (by simp) κ =
      (isRecenteredFloerPairOfPants_zero_iff.1 hu).index hσ hch hHs κ := by
  rw [index_def, IsFloerPairOfPants.index_def, productClass_zero]

/-- **The energy of a recentred Floer pair of pants in a spherically monotone manifold.** Let
`(M, σ)` be a closed symplectic manifold of dimension `2n` in which the area of every
spherical class is `τ` times its first Chern number, and let `|c| ≤ 1`. Let `K` and `J` be smooth
Floer data on the pair of pants, with `J` tamed by `σ`, which on the input ends and on the output
end recentred at `c` are `H_q(t) dt` beyond the height `T₀` and `J_q(t)` beyond the height `T₁`. The
energy of a Floer pair of pants `u` recentred at `c` with contractible orbits `x_q` is
`(τ / 2) (ind(u) + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(u)`, with the augmented actions `Â` of
the orbits (`TauCeti.Floer.augmentedAction`) and the curvature `R_K` of `K`. -/
theorem setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub {T₀ T₁ τ : ℝ}
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * ch s)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q ≠ .inf, ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q ≠ .inf, ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      τ / 2 * (hu.index hσ hch hHs hc κ + (Module.finrank ℝ E / 2 : ℕ)) +
        ∑ q, q.endSign * augmentedAction τ hσ ha hch (hHs q) (x q) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have harea : PeriodGroup.area _ _ (hu.productClass hc κ) =
      τ * PeriodGroup.chern _ _ (hu.productClass hc κ) :=
    PeriodGroup.area_eq_mul_chern (ω := a.comp (sphericalClasses M 1).subtype)
      (c := ch.comp (sphericalClasses M 1).subtype) (fun s ↦ hmon _ s.property) _
  rw [hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hc hσ ha hK hKH hKH' hH hHs
    hJ hJt hJe hJe' κ, harea, index_def, Puncture.sum_univ, endSign_zero, endSign_one, endSign_inf,
    augmentedAction_eq hσ ha hch (hHs .zero) hmon ⟨x .zero, κ .zero⟩,
    augmentedAction_eq hσ ha hch (hHs .one) hmon ⟨x .one, κ .one⟩,
    augmentedAction_eq hσ ha hch (hHs .inf) hmon ⟨x .inf, κ .inf⟩]
  generalize (Module.finrank ℝ E / 2 : ℕ) = n
  push_cast
  ring

/-- **The index does not depend on the cap classes.** Recapping an orbit changes its grading by
twice the first Chern number of the sphere glued in, and the class of the pair of pants
accordingly. -/
theorem index_eq_index (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u)
    (hc : |c| ≤ 1) (κ κ' : ∀ q, OrbitCapClass a ch (x q)) :
    hu.index hσ hch hHs hc κ = hu.index hσ hch hHs hc κ' :=
  pairOfPantsIndex_eq_pairOfPantsIndex hσ hch hHs _ _ _ κ κ'

end TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants
