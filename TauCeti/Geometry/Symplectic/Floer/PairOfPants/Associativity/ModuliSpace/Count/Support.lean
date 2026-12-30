/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace
import TauCeti.Data.Set.Finite.Range
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.FormIntegral
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The classes of the solutions of the associativity family in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold. Fix a neck length `L > 4`, and for `τ ∈ ℝ` let `S_τ`
be the sphere with three moving input ends of the member `(L, τ)` of the associativity family, with
Floer data `K_τ` and `J_τ` on `S_τ`, smooth jointly in `τ`, in the point of `S_τ` and in the point
of `M`. For `τ` in a compact set `P` let these data be, far out on the ends, `H_i(t) dt` and
`Jin i t` on the input end `i` and `Hout(t) dt` and `Jout t` on the output end, and let `J_τ` be
tamed by `σ`. The homotopy between the two products `(x₁ x₂) x₃` and `x₁ (x₂ x₃)` counts pairs
`(τ, u)` of a parameter `τ ∈ P` and a Floer solution `u` on `S_τ`, class by class, for the classes
of `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityClass`.

This file proves the two properties of the set of these classes which make such a count a series in
the completed coefficient ring of Floer homology, uniformly in `τ ∈ P`:

* the areas of the classes are bounded below, since the energy is nonnegative and the integrated
  curvatures of the `K_τ` are bounded by one constant for all `τ ∈ P`;
* if the one-periodic orbits of the `H_i` and of `Hout` are nondegenerate, only finitely many
  classes have area less than a given `Λ`.

The perturbation `K_τ` over the core of `S_τ` is arbitrary, so that it may carry the data of a neck
and a perturbation chosen for transversality. No monotonicity is assumed, and nothing is assumed of
the bubbling of spheres or of the regularity of the data.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_abs_setIntegral_hamiltonianCurvature_associativity_le`: the uniform bound on the
  integrated curvatures.
* `IsFloerPuncturedSphere.hamiltonianAction_le_sum_add_area_associativityClass_add`: the action of
  the output orbit is bounded by those of the inputs and the area of the class.
* `finite_setOf_associativityClass_eq_and_setIntegral_floerEnergyDensity_le`: solutions of bounded
  energy represent finitely many classes.
* `finite_setOf_associativityClass_eq_and_area_lt`: finitely many classes below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  associativity of the pair-of-pants product over the Novikov ring.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Action

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {L T₀ : ℝ} {P : Set ℝ}
  {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- **The integrated curvatures of data on the associativity family are uniformly bounded.** Let
`σ` be a nondegenerate two-form on a closed manifold `M`, and let `K_τ`, `τ ∈ ℝ`, be perturbations
on the spheres of the members `(L, τ)`, smooth jointly in `τ`, in the point of the sphere and in the
point of `M`. Suppose that for `τ` in a compact set `P` they are, beyond the height `T₀`,
`H_i(t) dt` on the input end `i` and `Hout(t) dt` on the output end, for smooth Hamiltonians of
period one. Then the integral over the sphere of the curvature of `K_τ` along a map into `M` is
bounded by a constant which depends neither on `τ ∈ P` nor on the map. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_associativity_le (hω : σ.IsNondegenerate)
    (hL : 0 ≤ L) (hP : IsCompact P) {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ}
    (hK : ∀ τ, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((τ, z), x))
    (hKin : ∀ τ ∈ P, ∀ i z x v, T₀ ≤ z.re →
      K τ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
        (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
          (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ τ ∈ P, ∀ z x v, z.re ≤ -T₀ →
      K τ (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
    (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ P, ∀ u : ℝ × ℝ → M,
      |∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.hamiltonianCurvature (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C :=
  have h (τ : ℝ) := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hL τ
  hω.exists_abs_setIntegral_hamiltonianCurvature_le_of_cylindricalEndLift_of_isCompact isOpen_univ
    hP (subset_univ P) (contDiff_associativityCenter (n := 0) _).continuous.continuousOn
    (contDiff_associativityScale (n := 0) _).continuous.continuousOn
    (fun τ _ z hz x v ↦ (hK τ z hz x v).of_le (by simp)) (fun τ _ ↦ (h τ).1) (fun τ _ ↦ (h τ).2.1)
    (fun τ _ ↦ (h τ).2.2) hKin hKout hH (fun i ↦ (hHs i).of_le (by simp)) hHout
    (hHouts.of_le (by simp))

variable {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {τ C : ℝ}
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  {u : ℝ × ℝ → M}

/-- **The action estimate for a solution of the associativity family.** Let `u` be a Floer solution
on the sphere of the member `(L, τ)`, `L > 4`, in a closed symplectic manifold, with contractible
asymptotic orbits `x i` and `y`, for smooth data which are cylindrical on the ends, with `J` tamed.
If the integrated curvature of `K` along `u` is at least `-C`, then for all cap classes `κ i` and
`κ'` of the orbits the action of `(y, κ')` is at most the sum of the actions of the `(x i, κ i)`,
plus the area of the class of `u`, plus `C`. -/
theorem IsFloerPuncturedSphere.hamiltonianAction_le_sum_add_area_associativityClass_add
    (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val) y.val u)
    (hL : 4 < L) (hσ : σ.IsSymplectic)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hK : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
    (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJin : ∀ i s t x, T₀ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) x = Jin i t x)
    (hJout : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t)) x = Jout t x)
    (hC : -C ≤ ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    CappedOrbit.hamiltonianAction hσ ha hHouts ⟨y, κ'⟩ ≤
      (∑ i, CappedOrbit.hamiltonianAction hσ ha (hHs i) ⟨x i, κ i⟩) +
        PeriodGroup.area _ _ (hu.associativityClass hL κ κ') + C := by
  have h := hu.setIntegral_floerEnergyDensity_eq_sum_action_sub_action hL hσ ha hK hKin hKout hH hHs
    hHout hHouts hJ hJt hJin hJout κ κ'
  linarith [hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt]

end Action

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L T₀ : ℝ} {P : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ} {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  (hω : σ.IsNondegenerate) (hL : 4 < L) (hP : IsCompact P)
  (hK : ∀ τ, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
    ∀ (x : M) (v : ℂ), ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((τ, z), x))
  (hKin : ∀ τ ∈ P, ∀ i z x v, T₀ ≤ z.re →
    K τ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
  (hKout : ∀ τ ∈ P, ∀ z x v, z.re ≤ -T₀ →
    K τ (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
  (hH : ∀ i, Periodic (H i) 1)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHout : Periodic Hout 1)
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ({q : ℝ × (ℝ × ℝ) | q.2 ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) q.1)} ×ˢ (extChartAt I α).target))
  (hJt : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
    (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ x,
      (hω.symplecticFormAt x).Tames (J τ z x))
  (hJin : ∀ τ ∈ P, ∀ i s t x, T₀ ≤ s →
    J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
        (s, t)) x = Jin i t x)
  (hJout : ∀ τ ∈ P, ∀ s t x, T₀ ≤ s → J τ (endChart inf (-s, t)) x = Jout t x)
  (hnd : ∀ i, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H i t)) 0 1) (p 0))
  (hndout : ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hout t)) 0 1) (p 0))

include hω hL hP hK hKin hKout hH hHs hHout hHouts hJ hJt hJin hJout hnd hndout

omit hω hP hK hKin hKout hH hHs hHout hHouts hJt hnd hndout [I.Boundaryless] [CompactSpace M]
  [T2Space M] in
/-- The end structures of a family of structures over the associativity family are as regular as the
structures. -/
private theorem contDiffOn_almostComplexInChartAt_input_and_output {τ : ℝ} (hτ : τ ∈ P) (α : M) :
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin i z.2)
      (univ ×ˢ (extChartAt I α).target)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  have hJτ (α : M) : ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J τ))
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩
  have hs := (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
    (L := L) (by linarith) τ).1
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .zero (hs i)
      (c' := associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i)
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ∅
    refine contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart hJτ (q := .zero)
      (T := max T₀ b) (fun ζ hζ ↦ (hb ζ ((le_max_right _ _).trans_lt hζ)).1)
      (fun s t x hs ↦ ?_) α
    rw [endSign_zero, one_mul, realChart_add_mul_endChart_zero]
    exact hJin τ hτ i s t x ((le_max_left _ _).trans hs)
  · refine contDiffOn_almostComplexInChartAt_of_contDiff_comp hJτ
      (g := fun t ↦ endChart inf (-(max T₀ 0 + 1), t))
      ((contDiff_endChart inf _).comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ ?_)
      (fun t x ↦ hJout τ hτ _ t x (by linarith [le_max_left T₀ 0])) α
    have := equivRealProdCLM_symm_positiveEndChart_inf_ne_associativityCenter (L := L)
      (by linarith) τ (ζ := (max T₀ 0 + 1, -t)) (by positivity)
    rwa [positiveEndChart_inf, neg_neg] at this

/-- Every closed two-form has bounded integrals over the solutions of the associativity family of
bounded energy, uniformly in the parameter. -/
private theorem exists_forall_norm_setIntegral_associativity_le {φ : RoughForm I M ℝ 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (E₀ : ℝ) :
    ∃ C, ∀ τ ∈ P, ∀ ⦃u : ℝ × ℝ → M⦄, ∀ _ : IsFloerPuncturedSphere σ
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
      (fun i ↦ (x i).val) y.val u,
      ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.floerEnergyDensity (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀ →
      ∀ R, ‖∫ z in equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, fun _ h ↦ h.elim⟩
  have hs (τ : ℝ) := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
    (L := L) (by linarith) τ
  have hJe := contDiffOn_almostComplexInChartAt_input_and_output hL hJ hJin hJout hτ₀
  have hsub (α : M) : {q : ℝ × (ℝ × ℝ) | q.1 ∈ P ∧ q.2 ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) q.1)} ×ˢ (extChartAt I α).target ⊆
      {q : ℝ × (ℝ × ℝ) | q.2 ∈ movingEndsDomain
        (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) q.1)} ×ˢ (extChartAt I α).target :=
    prod_mono_left fun _ hq ↦ hq.2
  have hX (v : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (K := uncurry fun τ z x ↦ K τ (equivRealProdCLM.symm z) x v)
    (fun q hq x ↦ contMDiffAt_prod_prod_modelWithCornersSelf_iff.1 (hK q.1 q.2 hq x v))
    α).continuousOn.mono (hsub α)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_puncturedSphereTruncation_le_of_floer hφ hdφ
    hP (contDiff_associativityCenter (n := 0) _).continuous.continuousOn
    (contDiff_associativityScale (n := 0) _).continuous.continuousOn (fun τ _ ↦ (hs τ).1)
    (fun τ _ ↦ (hs τ).2.1) (fun τ _ ↦ (hs τ).2.2) (hX 1) (hX Complex.I)
    (fun α ↦ (hJ α).continuousOn.mono (hsub α)) hJt hKin hKout hH
    (fun i ↦ (hHs i).of_le (by simp)) hHout (hHouts.of_le (by simp))
    (fun i α ↦ ((hJe α).1 i).of_le (by simp)) (fun α ↦ (hJe α).2.of_le (by simp)) hJin hJout
    (fun i p hp ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs i).of_le (by simp)) hp (hnd i p hp))
    (fun p hp ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hHouts.of_le (by simp)) hp (hndout p hp)) E₀
  refine ⟨C, fun τ hτ u hu hE ↦ hC τ hτ ?_ hu.isComplexLinearMap ?_⟩
  · exact (hu.contMDiffOn hω (fun z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right)
      fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩).of_le
        (by simp)
  · exact hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
      (isOpen_movingEndsDomain _).measurableSet (K := fun _ ↦ K τ) (J := fun _ ↦ J τ)
      (u := fun _ ↦ u) (fun _ ↦ hJt τ hτ) (fun _ ↦ hu.isComplexLinearMap) (fun _ ↦ hu.integrableOn)
      (fun _ ↦ hE) |>.2.2 0

/-- **Solutions of the associativity family of bounded energy represent finitely many classes.** Let
`σ` be a nondegenerate two-form on a closed manifold, not necessarily closed, and let the
one-periodic orbits of the `H_i` and of `Hout` be nondegenerate. For contractible orbits `x i` and
`y` with cap classes `κ i` and `κ'`, a compact set `P` of parameters and every `E₀`, only finitely
many classes in the period group are the class of a Floer solution with these orbits and energy at
most `E₀` on the sphere of a member `(L, τ)` with `τ ∈ P`. The homomorphisms `a` and `ch` that
define the cap classes are arbitrary. -/
theorem finite_setOf_associativityClass_eq_and_setIntegral_floerEnergyDensity_le
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a ch | ∃ τ ∈ P, ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
        (fun i ↦ (x i).val) y.val u),
      hu.associativityClass hL κ κ' = A ∧
        ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
          σ.floerEnergyDensity (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}.Finite := by
  -- The classes are determined by the glued cap classes, of which there are finitely many.
  let ι := {p : ℝ × (ℝ × ℝ → M) // p.1 ∈ P ∧ ∃ _ : IsFloerPuncturedSphere σ
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) p.1)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) p.1) (K p.1) (J p.1)
      (fun i ↦ (x i).val) y.val p.2,
    ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) p.1),
      σ.floerEnergyDensity (fun z x ↦ K p.1 (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p.1 (equivRealProdCLM.symm z) x Complex.I) p.2 z ≤ E₀}
  have hu (j : ι) := j.property.2.choose
  have hKτ (τ : ℝ) := fun z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right
  have hJτ (τ : ℝ) (α : M) := contDiffOn_almostComplexInChartAt_of_uncurry (p := τ)
    (S := movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
      (extChartAt I α).target) (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩
  have hs (τ : ℝ) := (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
    (L := L) (by linarith) τ).1
  have hin (j : ι) (i : Fin 3) := ((hu j).mem_periodicSolutions_and_hasLoopLimit_input hω (hKτ _)
    (hJτ _) (hJt _ j.property.1) (hs _ i) (fun z x v ↦ hKin _ j.property.1 i z x v) (hH i) (hHs i)
    (hJin _ j.property.1 i)).2
  have hout (j : ι) := ((hu j).mem_periodicSolutions_and_hasLoopLimit_output hω (hKτ _) (hJτ _)
    (hJt _ j.property.1) (hKout _ j.property.1) hHout hHouts (hJout _ j.property.1)).2
  have hcap (i : Fin 3) := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs i)) (x i)
  have hcapout := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHouts) y
  choose C hC using fun φ : closedForms I M 2 ↦ exists_forall_norm_setIntegral_associativity_le
    (x := x) (y := y) hω hL hP hK hKin hKout hH hHs hHout hHouts hJ hJt hJin hJout hnd hndout
    (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) E₀
  have hfin := SphericalCapClass.finite_range_associativityGlue_of_forall_norm_setIntegral_le
    (fun _ : ι ↦ hL) (fun j ↦ (hu j).contMDiffOn hω (hKτ _) (hJτ _))
    (fun j ↦ (hu j).tendsto_input_orbitLoop 0) (fun j ↦ (hu j).tendsto_input_orbitLoop 1)
    (fun j ↦ (hu j).tendsto_input_orbitLoop 2) (fun j ↦ (hu j).tendsto_output_orbitLoop)
    (fun j i ↦ ⟨_, hin j i⟩) (fun j ↦ ⟨_, hout j⟩) (hcap 0) (hcap 1) (hcap 2) hcapout C
    (fun φ j ↦ (Eventually.of_forall
      (hC φ _ j.property.1 (hu j) j.property.2.choose_spec)).frequently)
    (OrbitCapClass.toSphericalCapClass (κ 0)) (OrbitCapClass.toSphericalCapClass (κ 1))
    (OrbitCapClass.toSphericalCapClass (κ 2))
  refine (hfin.image (· -ᵥ OrbitCapClass.toSphericalCapClass κ')).subset ?_
  rintro _ ⟨τ, hτ, u, hu', rfl, hE⟩
  exact ⟨_, ⟨⟨(τ, u), hτ, hu', hE⟩, rfl⟩, (hu'.associativityClass_def hL κ κ').symm⟩

omit hω hJt in
/-- **Finitely many classes of the associativity family below every area level.** Let `σ` be a
symplectic form on a closed manifold and `a` its integral on spherical classes, and let the
one-periodic orbits of the `H_i` and of `Hout` be nondegenerate. For contractible orbits `x i` and
`y` with cap classes `κ i` and `κ'`, a compact set `P` of parameters and every `Λ`, only finitely
many classes of area less than `Λ` in the period group are the class of a Floer solution with these
orbits on the sphere of a member `(L, τ)` with `τ ∈ P`. The areas of the spherical classes may be
dense in `ℝ`. -/
theorem finite_setOf_associativityClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (hJt : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J τ z x))
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ τ ∈ P, ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
        (fun i ↦ (x i).val) y.val u),
      hu.associativityClass hL κ κ' = A) ∧ PeriodGroup.area _ _ A < Λ}.Finite := by
  obtain ⟨C, -, hC⟩ := exists_abs_setIntegral_hamiltonianCurvature_associativity_le
    hσ.isNondegenerate (by linarith) hP hK hKin hKout hH hHs hHout hHouts
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_associativityClass_eq_and_setIntegral_floerEnergyDensity_le
    hσ.isNondegenerate hL hP hK hKin hKout hH hHs hHout hHouts hJ hJt hJin hJout hnd hndout κ κ'
    ((∑ i, CappedOrbit.hamiltonianAction hσ ha (hHs i) ⟨x i, κ i⟩) -
      CappedOrbit.hamiltonianAction hσ ha hHouts ⟨y, κ'⟩ + Λ + C)).subset ?_
  rintro _ ⟨⟨τ, hτ, u, hu, rfl⟩, hΛ⟩
  refine ⟨τ, hτ, u, hu, rfl, ?_⟩
  have h := hu.setIntegral_floerEnergyDensity_eq_sum_action_sub_action hL hσ ha
    (fun z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right) (hKin τ hτ) (hKout τ hτ) hH
    hHs hHout hHouts
    (fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩)
    (hJt τ hτ) (hJin τ hτ) (hJout τ hτ) κ κ'
  rw [h]
  linarith [(abs_le.1 (hC τ hτ u)).1]

end Finite

end TauCeti.SmoothTwoForm
