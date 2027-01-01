/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Isolation

/-!
# Finiteness of the counts of rigid Floer pairs of pants

Let `(M, σ)` be a closed symplectic manifold and `K`, `J` smooth Floer data on the pair of pants
`S = ℂ ∖ {0, 1}`, with `J` tamed by `σ` and nondegenerate one-periodic orbits on the ends. The
coefficients of the pair-of-pants product count the Floer pairs of pants of index `0` in a class
`A`. This file shows that for regular data the solutions counted are isolated, and that in a
positively spherically monotone manifold they are finite in number, if moreover all Floer pairs of
pants and all Floer trajectories along the ends have nonnegative index and the trajectories of index
`0` have equal ends.

Regular means here that every Floer pair of pants of index `0` and class `A` is nondegenerate: its
linearized operator in a chart with uniform coefficients is an isomorphism
(`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`). For `J` compatible with `σ`, such a
solution with nondegenerate contractible orbits has a chart in which, for a smooth torsion-free
connection and `2 ≤ p < ∞`, it is enough that the operator is onto
(`exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero`
in the namespace `TauCeti.SmoothTwoForm.IsFloerPairOfPants`). The solutions of class `A` then form
a discrete subset of `C(S, M)`, in every closed symplectic manifold. In the monotone case, under the
hypotheses on the indices above, the solutions of index `0` with given orbits all have the same
class, and form a compact set, so there are finitely many.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isDiscrete_rigidFloerPairOfPantsSpace`: the space of rigid solutions of class `A` is discrete if
  they are nondegenerate.
* `finite_rigidFloerPairOfPantsSpace_of_forall_hasBijectiveFloerLinearization`: in a positively
  spherically monotone manifold there are finitely many rigid solutions, for regular data, if Floer
  pairs of pants and end trajectories have nonnegative index and the trajectories of index `0` have
  equal ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants of dimension zero.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on Floer homology of monotone manifolds.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c)
  (hreg : ∀ ⦃u : ℝ × ℝ → M⦄
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
    hu.index hσ hc hHs κ = 0 → hu.productClass κ = A →
      HasBijectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K J u)

include ha hK hKH hH hJ hJt hJe hnd hreg

/-- **Regular rigid Floer pairs of pants are isolated.** Let `σ` be a symplectic form on a closed
manifold `M`, and `a` its integral on spherical classes. Let `K` and `J` be smooth Floer data on the
pair of pants, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J`
tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`. If the Floer pairs of pants of
index `0` with the contractible orbits `x_q` and a given class `A` are nondegenerate, then they
form a discrete subset of `C(S, M)`. -/
theorem isDiscrete_rigidFloerPairOfPantsSpace :
    IsDiscrete (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro f hfA
  obtain ⟨u, hu, hu₀, huA, hf⟩ := mem_rigidFloerPairOfPantsSpace.1 hfA
  obtain ⟨U, hU, hUo, hfU⟩ := eventually_nhds_iff.1 ((hreg hu hu₀ huA)
    |>.eventually_nhds_isFloerPairOfPants_eq hu hσ.isNondegenerate ha hK hKH hH hHs hJ hJt hJe
      hnd κ hf)
  refine ⟨U, hUo, subset_antisymm ?_ (singleton_subset_iff.2 ⟨hfU, hfA⟩)⟩
  rintro g ⟨hgU, hgA⟩
  obtain ⟨v, hv, -, hvA, hg⟩ := mem_rigidFloerPairOfPantsSpace.1 hgA
  exact hU g hgU v hv (hvA.trans huA.symm) hg

/-- **Finiteness of the rigid Floer pairs of pants for regular data in a monotone manifold.** Let
`σ` be positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the
one-periodic orbits of the `H_q` be nondegenerate, and suppose that Floer pairs of pants and Floer
trajectories have nonnegative index and that trajectories of index `0` have equal ends. If the
Floer pairs of pants of index `0` with the orbits `x_q` and class `A` are nondegenerate, then there
are finitely many of class `A`, so `TauCeti.SmoothTwoForm.pairOfPantsCount` is their number. -/
theorem finite_rigidFloerPairOfPantsSpace_of_forall_hasBijectiveFloerLinearization
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hpants : ∀ ⦃y : ∀ q, contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄ ⦃v : ℝ × ℝ → M⦄
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
      (κ : ∀ q, OrbitCapClass a c (y q)), 0 ≤ hv.index hσ hc hHs κ)
    (hind : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      0 ≤ hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁)
    (hind_eq : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 0 → y₀ = y₁) :
    (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).Finite := by
  obtain hA | hA := (rigidFloerPairOfPantsSpace hσ hc hHs K J κ A).eq_empty_or_nonempty
  · exact hA ▸ finite_empty
  -- All rigid solutions with the orbits `x_q` have the class `A`.
  have hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ) :=
    PeriodGroup.chern_injective_of_area_eq_mul_chern (τ := τ) fun s ↦ hmon s s.property
  have hU : ⋃ A', rigidFloerPairOfPantsSpace hσ hc hHs K J κ A' =
      rigidFloerPairOfPantsSpace hσ hc hHs K J κ A :=
    (iUnion_subset fun A' f hf ↦ by
      rwa [eq_of_nonempty_rigidFloerPairOfPantsSpace hinj hA ⟨f, hf⟩]).antisymm
        (subset_iUnion _ A)
  refine finite_rigidFloerPairOfPantsSpace hσ ha hc hK hKH hH hHs hJ hJt hJe hnd hτ hmon hpants
    hind hind_eq κ ?_ A
  rw [← iUnion_rigidFloerPairOfPantsSpace, hU]
  exact isDiscrete_rigidFloerPairOfPantsSpace hσ ha hc hK hKH hH hHs hJ hJt hJe hnd κ A hreg

end TauCeti.SmoothTwoForm
