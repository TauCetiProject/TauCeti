/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Isolation
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Monotone.SmallIndex

/-!
# Finiteness of the rigid Floer planes in monotone manifolds

Let `(M, σ)` be a closed symplectic manifold that is positively spherically monotone, and let `K`
and `J` be smooth Floer data on a PSS plane, equal to `H(t) dt` and `J_e(t)` far out on the end,
with `J` tamed by `σ` and nondegenerate one-periodic orbits of `H`. This file shows that for regular
data there are finitely many Floer planes of index `0` with a given orbit. These are the planes
which the Piunikhin–Salamon–Schwarz chains count, among them the unit of the pair-of-pants product
for the negative plane.

Regular means here that the planes of index `0` are nondegenerate, that is, their linearized
operator in a chart with uniform coefficients is an isomorphism
(`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`), and that Floer planes and the Floer
trajectories at the end have nonnegative index, with equal ends if a trajectory has index `0`. For
`J` compatible with `σ`, the first condition holds as soon as the linearized operators are onto
(`exists_isFloerChart_hasBijectiveFloerLinearization_of_surjective_of_index_eq_zero`, in the
namespace `TauCeti.SmoothTwoForm.IsFloerPlane`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isDiscrete_setOf_isFloerPlane_index_eq_zero`: the nondegenerate planes of index `0` are isolated,
  in every manifold in which spherical classes have area proportional to their first Chern number.
* `finite_setOf_isFloerPlane_index_eq_zero`: in a positively spherically monotone manifold there are
  finitely many planes of index `0`, for regular data.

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
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))
  (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (hreg : ∀ ⦃f : C(ℝ × ℝ, M)⦄ (hf : IsFloerPlane σ p K J x.val f), hf.index a hσ hc hHs = 0 →
    HasBijectiveFloerLinearization F σ univ cylindricalWeight K J f)

include ha hH hnd hmon hK hKH hJ hJt hJe hreg

/-- **Regular rigid Floer planes are isolated in a monotone manifold.** Let `σ` be a symplectic form
on a closed manifold `M` with `σ = τ c₁` on spherical classes, of any sign of `τ`. Let `K` and `J`
be smooth Floer data on the PSS plane `p`, equal beyond the height `T₀` of its end to `H(t) dt` and
`J_e(t)`, with `J` tamed by `σ` and nondegenerate one-periodic orbits of `H`. If the Floer planes of
index `0` with the contractible orbit `x` are nondegenerate, then they form a discrete subset of
`C(ℂ, M)`. -/
theorem isDiscrete_setOf_isFloerPlane_index_eq_zero :
    IsDiscrete {f : C(ℝ × ℝ, M) | ∃ hf : IsFloerPlane σ p K J x.val f,
      hf.index a hσ hc hHs = 0} := by
  obtain h | ⟨f₀, hf₀, h₀⟩ := {f : C(ℝ × ℝ, M) | ∃ hf : IsFloerPlane σ p K J x.val f,
    hf.index a hσ hc hHs = 0}.eq_empty_or_nonempty
  · rw [h]
    exact Set.subsingleton_empty.isDiscrete
  have hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ) :=
    PeriodGroup.chern_injective_of_area_eq_mul_chern (τ := τ) fun s ↦ hmon s s.property
  -- All planes of index `0` with the orbit `x` have the cap class of one of them, and conversely.
  have key {f : C(ℝ × ℝ, M)} (hf : IsFloerPlane σ p K J x.val f) :
      hf.index a hσ hc hHs = 0 ↔ hf.capClass a c = hf₀.capClass a c := by
    refine ⟨fun h ↦ hf₀.capClass_eq_of_index_eq hσ hc hHs hinj hf (h.trans h₀.symm), fun h ↦ ?_⟩
    rw [← Int.cast_inj (α := ℝ), hf.cast_index a hσ hc hHs, h, ← hf₀.cast_index a hσ hc hHs, h₀]
  simp only [key]
  exact isDiscrete_setOf_isFloerPlane_capClass_eq hσ.isNondegenerate ha hK hKH hH hHs hJ hJt hJe hnd
    _ fun f hf h ↦ hreg hf ((key hf).2 h)

/-- **Finiteness of the rigid Floer planes for regular data in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic
orbits of `H` be nondegenerate, and suppose that Floer planes and the Floer trajectories of
`ε H(ε t)` have nonnegative index and that trajectories of index `0` have equal ends. If the Floer
planes of index `0` with the orbit `x` are nondegenerate, then there are finitely many. -/
theorem finite_setOf_isFloerPlane_index_eq_zero (hτ : 0 < τ)
    (hplane : ∀ ⦃y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1⦄
      ⦃v : ℝ × ℝ → M⦄ (hv : IsFloerPlane σ p K J y.val v), 0 ≤ hv.index a hσ hc hHs)
    (hind : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1⦄
      ⦃w : ℝ × ℝ → M⦄ (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
        (fun t ↦ Jₑ (p.endSign * t)) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      0 ≤ hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁)
    (hind_eq : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1⦄
      ⦃w : ℝ × ℝ → M⦄ (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
        (fun t ↦ Jₑ (p.endSign * t)) y₀.val y₁.val w)
      (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
      hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ = 0 →
        y₀ = y₁) :
    {f : C(ℝ × ℝ, M) | ∃ hf : IsFloerPlane σ p K J x.val f, hf.index a hσ hc hHs = 0}.Finite :=
  (isCompact_setOf_isFloerPlane_index_eq_zero hσ ha hc hH hHs hnd hτ hmon hK hKH hJ hJt hJe hplane
    hind hind_eq).finite (isDiscrete_setOf_isFloerPlane_index_eq_zero hσ ha hc hH hHs hnd hmon hK
      hKH hJ hJt hJe hreg)

end TauCeti.SmoothTwoForm
