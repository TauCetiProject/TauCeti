/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Isolation
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Finiteness of the counts of rigid Floer planes

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on a PSS
plane, equal to `H(t) dt` and `J_e(t)` far out on the end, with `J` tamed by `σ` and nondegenerate
one-periodic orbits of `H`. The coefficient of a capped orbit `(x, κ)` in the unit chain of Floer
homology (`TauCeti.SmoothTwoForm.planeUnitChain`) counts the Floer planes of index `0` on the
negative plane with the orbit `x` which sweep out the cap class `κ`. This file shows, for a plane of
either sign, that for regular data the planes counted are isolated, and that in a positively
spherically monotone manifold they are finite in number, if moreover all Floer planes and all Floer
trajectories along the end have nonnegative index and the trajectories of index `0` have equal ends.

Regular means here that every Floer plane of index `0` with the capped orbit `(x, κ)` is
nondegenerate: its linearized operator in a chart with uniform coefficients is an isomorphism
(`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`). For `J` compatible with `σ`, such a plane
has a chart in which, for a smooth torsion-free connection and `2 ≤ q < ∞`, it is enough that the
operator is onto
(`exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero` in the
namespace `TauCeti.SmoothTwoForm.IsFloerPlane`).

This is the plane counterpart of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Finite`, whose statements and
proofs are adapted here.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isDiscrete_rigidFloerPlaneSpace`: the space of rigid Floer planes with a given capped orbit is
  discrete if they are nondegenerate. The manifold need not be monotone, and the one-periodic orbits
  of `H` need only be isolated.
* `finite_rigidFloerPlaneSpace_of_forall_hasBijectiveFloerLinearization`: in a positively
  spherically monotone manifold there are finitely many rigid planes with a given capped orbit, for
  regular data, if Floer planes and end trajectories have nonnegative index and the trajectories of
  index `0` have equal ends.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  counts of planes in the PSS maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on Floer homology of monotone manifolds.
-/

public section

open Complex Function Set AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y
    (σ.isSmoothForm.of_le (by simp)) ((SmoothForm.isClosed_def σ).1 hσ.isClosed) b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (κ : OrbitCapClass a c x)
  (hreg : ∀ ⦃u : ℝ × ℝ → M⦄ (hu : IsFloerPlane σ p K J x.val u),
    hu.index a hσ hc hHs = 0 → hu.capClass a c = κ →
      HasBijectiveFloerLinearization F σ univ cylindricalWeight K J u)

include ha hK hKH hH hJ hJt hJe hreg

/-- **Regular rigid Floer planes are isolated.** Let `σ` be a symplectic form on a closed manifold
`M`, and `a` its integral on spherical classes. Let `K` and `J` be smooth Floer data on the PSS
plane `p`, equal beyond the height `T₀` of its end to `H(t) dt` and `J_e(t)`, with `J` tamed by
`σ`. Let every one-periodic orbit of `H` be isolated at `t = 0` among these orbits, as nondegenerate
orbits are. If the Floer planes of index `0` with the contractible orbit `x` which sweep out the cap
class `κ` are nondegenerate, then they form a discrete subset of `C(ℂ, M)`. -/
theorem isDiscrete_rigidFloerPlaneSpace
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      ∀ᶠ m in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
        y' 0 = m → y' = y) :
    IsDiscrete (rigidFloerPlaneSpace hσ hc hHs p K J κ) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro f hfκ
  obtain ⟨hf, hf₀, hκ⟩ := mem_rigidFloerPlaneSpace.1 hfκ
  obtain ⟨U, hU, hUo, hfU⟩ := eventually_nhds_iff.1 <|
    (hreg hf hf₀ hκ).eventually_nhds_isFloerPlane_eq (a := a) (c := c) hσ.isNondegenerate ha hK hKH
      hH hHs hJ hJt hJe hiso hf
  refine ⟨U, hUo, subset_antisymm ?_ (singleton_subset_iff.2 ⟨hfU, hfκ⟩)⟩
  rintro g ⟨hgU, hgκ⟩
  obtain ⟨hg, -, hκ'⟩ := mem_rigidFloerPlaneSpace.1 hgκ
  exact hU g hgU hg (hκ'.trans hκ.symm)

/-- **Finiteness of the rigid Floer planes for regular data in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic
orbits of `H` be nondegenerate, and suppose that Floer planes and Floer trajectories of `ε H(ε t)`,
for the end sign `ε` of the plane, have nonnegative index and that trajectories of index `0` have
equal ends. If the Floer planes of index `0` with the orbit `x` which sweep out the cap class `κ`
are nondegenerate, then there are finitely many, so `TauCeti.SmoothTwoForm.floerPlaneCount` is their
number. -/
theorem finite_rigidFloerPlaneSpace_of_forall_hasBijectiveFloerLinearization
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hplane : ∀ ⦃y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1⦄
      ⦃v : ℝ × ℝ → M⦄ (hv : IsFloerPlane σ p K J y.val v), 0 ≤ hv.index a hσ hc hHs)
    (hind : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1⦄
      ⦃w : ℝ × ℝ → M⦄ (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
        (fun t ↦ Jₑ (p.endSign * t)) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      0 ≤ hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ ∧
        (hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ = 0 →
          y₀ = y₁)) :
    (rigidFloerPlaneSpace hσ hc hHs p K J κ).Finite := by
  obtain h | ⟨f₀, hf₀κ⟩ := (rigidFloerPlaneSpace hσ hc hHs p K J κ).eq_empty_or_nonempty
  · exact h ▸ finite_empty
  obtain ⟨hf₀, h₀, hκ₀⟩ := mem_rigidFloerPlaneSpace.1 hf₀κ
  -- All planes of index `0` with the orbit `x` sweep out the class `κ`.
  have hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ) :=
    PeriodGroup.chern_injective_of_area_eq_mul_chern (τ := τ) fun s ↦ hmon s s.property
  have heq : {f : C(ℝ × ℝ, M) | ∃ hu : IsFloerPlane σ p K J x.val f, hu.index a hσ hc hHs = 0} =
      rigidFloerPlaneSpace hσ hc hHs p K J κ := by
    ext f
    rw [mem_rigidFloerPlaneSpace]
    exact ⟨fun ⟨hf, h⟩ ↦ ⟨hf, h, (hf₀.capClass_eq_of_index_eq hσ hc hHs hinj hf
      (h.trans h₀.symm)).trans hκ₀⟩, fun ⟨hf, h, _⟩ ↦ ⟨hf, h⟩⟩
  refine finite_rigidFloerPlaneSpace hσ ha hc hH hHs hnd hτ hmon hK hKH hJ hJt hJe hplane hind ?_ κ
  rw [heq]
  -- Nondegenerate orbits are isolated.
  exact isDiscrete_rigidFloerPlaneSpace hσ ha hc hK hKH hH hHs hJ hJt hJe κ hreg fun y hy ↦
    hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hHs.of_le (by simp)) hy (hnd y hy)

end TauCeti.SmoothTwoForm
