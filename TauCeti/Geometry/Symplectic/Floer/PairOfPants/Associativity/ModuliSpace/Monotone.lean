/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The energy ceiling for the associativity family in a monotone manifold

A closed symplectic manifold `(M, σ)` is *spherically monotone* with constant `ν` if the integral of
`σ` over every sphere is `ν` times its first Chern number. Let `u` be a Floer solution on the sphere
of the member `(L, τ)`, `L > 4`, of the associativity family of domains, with contractible
asymptotic orbits `x i`, `i = 0, 1, 2`, at the inputs and `y` at the output. For cap classes `κ i`
and `κ'` of the orbits let

`I(u) = 2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ')`,

where `A_u` is the class of `u` relative to the caps
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityClass`) and `μ` is the grading of capped
orbits (`TauCeti.Floer.CappedOrbit.hamiltonianGrading`). On a manifold of dimension `2n` with
nondegenerate orbits, the expected dimension of the space of pairs `(τ, u)` near a solution is
`I(u) - 2n + 1`. On a monotone manifold this file proves the following.

* **The index determines the energy up to the curvature term**:

  `E(u) = (ν / 2) I(u) + ∑ i, Â(x i) - Â(y) - ∫ R_K(u)`,

  where `Â` is the augmented action of an orbit (`TauCeti.Floer.augmentedAction`), which does not
  depend on a cap.
* **The estimate is uniform in the family.** If the Hamiltonians have finitely many contractible
  one-periodic orbits, then `|E(u) - (ν / 2) I(u)|` is at most a constant plus `|∫ R_K(u)|`, for all
  `L`, `τ`, all perturbations `K` with the given Hamiltonians at the ends and all tamed `J`. For the
  associativity family `K_{L,τ}` (`TauCeti.Floer.associativityPerturbation`), whose curvature
  integrals are bounded uniformly in `L` and `τ`, it is at most a constant.
* **The energy ceiling.** So if `ν ≥ 0`, one constant bounds the energies of all Floer solutions
  for the `K_{L,τ}` with `I(u) ≤ N`, for all neck lengths `L > 4` and all `τ`. The count that
  defines the associativity homotopy and the one-dimensional spaces of pairs `(τ, u)` behind its
  chain homotopy equation only involve solutions with `I(u) ≤ 2n`. For them, and in the limit
  `L → ∞` in which the spheres split into two pairs of pants, compactness is needed only below one
  fixed energy.
* **The index is bounded below.** If `ν > 0`, then `I(u)` is at least a constant for all these
  solutions, since the energy is nonnegative.

This is the counterpart for the associativity family of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPuncturedSphere.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add`: the energy in
  terms of the index.
* `exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_add_abs`: the estimate
  uniform in the member and the perturbation.
* `exists_forall_abs_setIntegral_floerEnergyDensity_associativityPerturbation_sub_index_le`: the
  uniform estimate for the associativity family.
* `exists_forall_setIntegral_floerEnergyDensity_associativityPerturbation_le_of_index_le`: the
  energy ceiling.
* `exists_forall_le_index_of_isFloerPuncturedSphere_associativityPerturbation`: the lower bound for
  the index.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the monotone case.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1 (Floer homology of monotone symplectic manifolds).
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Fin 3 → ℝ → M → ℝ} {Hout G₀ G₁ : ℝ → M → ℝ} {ν : ℝ}
  (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hmon : ∀ s ∈ sphericalClasses M 1, a s = ν * ch s)
  (hH : ∀ i, Periodic (H i) 1)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHout : Periodic Hout 1)
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))

include hmon hH hHout

/-- **On a monotone manifold the index of a Floer solution on a domain of the associativity family
determines its energy, up to the curvature term.** Let `(M, σ)` be a closed symplectic manifold in
which the integral of `σ` over every sphere is `ν` times its first Chern number (`hmon`). On the
sphere of the member `(L, τ)`, `L > 4`, let `K` be a smooth perturbation which beyond the height
`T₀` is `H_i(t) dt` on the input end `i` and `Hout(t) dt` on the output end, and let `J` be smooth,
tamed by `σ` and independent of the height beyond `T₁` on the ends. Then the energy of a Floer
solution `u` with contractible orbits `x i` and `y`, capped by `κ i` and `κ'`, plus the integrated
curvature of `K`, is `ν / 2` times `2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ')`, plus the augmented
actions of the inputs, minus that of the output. -/
theorem IsFloerPuncturedSphere.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add
    {L τ T₀ T₁ : ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val) y.val u)
    (hL : 4 < L)
    (hK : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJin : ∀ i s t x, T₁ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) x = Jin i t x)
    (hJout : ∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x)
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      ν / 2 * ((2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
          ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ : ℤ) : ℝ) +
        ((∑ i, augmentedAction ν hσ ha hc (hHs i) (x i)) -
          augmentedAction ν hσ ha hc hHouts y) -
        ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
          σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  rw [hu.setIntegral_floerEnergyDensity_eq_sum_action_sub_action hL hσ ha hK hKin hKout hH hHs hHout
      hHouts hJ hJt hJin hJout κ κ',
    PeriodGroup.area_eq_mul_chern (ω := a.comp (sphericalClasses M 1).subtype)
      (c := ch.comp (sphericalClasses M 1).subtype) fun s ↦ hmon _ s.property,
    augmentedAction_eq hσ ha hc hHouts hmon ⟨y, κ'⟩,
    Finset.sum_congr rfl fun i _ ↦ augmentedAction_eq hσ ha hc (hHs i) hmon ⟨x i, κ i⟩]
  simp only [Fin.sum_univ_three]
  push_cast
  ring

variable (hfin : ∀ i,
    (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1).Finite)
  (hfinout :
    (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1).Finite)

include ha hfin hfinout

/-- **On a monotone manifold the energy of a Floer solution on a domain of the associativity family
is `ν / 2` times its index, up to a constant and the curvature term.** Let `(M, σ)` be a closed
symplectic manifold in which the integral of `σ` over every sphere is `ν` times its first Chern
number, and let `H_i` and `Hout` be smooth Hamiltonians of period one with finitely many
contractible one-periodic orbits, for example nondegenerate ones. There is a constant `C` such that

`|E(u) - (ν / 2) (2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ'))| ≤ C + |∫ R_K(u)|`

for all neck lengths `L > 4` and all `τ`, all smooth perturbations `K` on the sphere of `(L, τ)`
which are `H_i(t) dt` and `Hout(t) dt` far out on the ends, all smooth `J` tamed by `σ` and
independent of the height far out on the ends, all contractible orbits with cap classes, and all
Floer solutions `u` with these orbits. -/
theorem exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_add_abs :
    ∃ C : ℝ, ∀ (L τ T₀ T₁ : ℝ) (hL : 4 < L) (K : ℂ → M → ℂ →L[ℝ] ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
          (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x)) →
      (∀ i z x v, T₀ ≤ z.re → K (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
        (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
          (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x) →
      (∀ z x v, z.re ≤ -T₀ → K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x) →
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
          (extChartAt I α).target)) →
      (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ i s t x, T₁ ≤ s →
        J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t)) x = Jin i t x) →
      (∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x) →
      ∀ (x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1)
        (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1)
        (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (u : ℝ × ℝ → M)
        (hu : IsFloerPuncturedSphere σ
          (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val)
          y.val u),
        |(∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
            σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) -
          ν / 2 * ((2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
            ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
            CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ : ℤ) : ℝ)| ≤
        C + |∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
          σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)| := by
  -- The augmented actions of the finitely many orbits are bounded.
  have (i : Fin 3) := (hfin i).to_subtype
  have := hfinout.to_subtype
  choose B hB using fun i ↦
    (finite_range fun x ↦ |augmentedAction ν hσ ha hc (hHs i) x|).bddAbove
  obtain ⟨B', hB'⟩ := (finite_range fun y ↦ |augmentedAction ν hσ ha hc hHouts y|).bddAbove
  refine ⟨∑ i, B i + B', fun L τ T₀ T₁ hL K J Jin Jout hK hKin hKout hJ hJt hJin hJout x y κ κ' u
    hu ↦ ?_⟩
  rw [hu.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc hmon hH hHs hHout hHouts
    hL hK hKin hKout hJ hJt hJin hJout κ κ', add_sub_assoc, add_sub_cancel_left]
  exact (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      hB i (mem_range_self (x i)))) (hB' (mem_range_self y)))) _)

variable (hG₀ : Periodic G₀ 1)
  (hG₀s : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G₀)) (hG₁ : Periodic G₁ 1)
  (hG₁s : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G₁))

include hG₀ hG₀s hG₁ hG₁s

/-- **The energy and the index of the solutions of the associativity family in a monotone
manifold.** Let `(M, σ)`, `H_i` and `Hout` be as in
`exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_add_abs`, and let `G₀`
and `G₁` be the smooth Hamiltonians of period one on the necks of the two products. There is a
constant `C` such that
`|E(u) - (ν / 2) (2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ'))| ≤ C` for all neck lengths `L > 4` and
all `τ`, all smooth `J` tamed by `σ` and independent of the height far out on the ends, all
contractible orbits with cap classes, and all Floer solutions `u` with these orbits for the member
`K_{L,τ}` of the associativity family. -/
theorem exists_forall_abs_setIntegral_floerEnergyDensity_associativityPerturbation_sub_index_le :
    ∃ C : ℝ, ∀ (L τ T₁ : ℝ) (hL : 4 < L)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
          (extChartAt I α).target)) →
      (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ i s t x, T₁ ≤ s →
        J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t)) x = Jin i t x) →
      (∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x) →
      ∀ (x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1)
        (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1)
        (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (u : ℝ × ℝ → M)
        (hu : IsFloerPuncturedSphere σ
          (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityPerturbation H Hout G₀ G₁ L τ) J (fun i ↦ (x i).val) y.val u),
        |(∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
            σ.floerEnergyDensity
              (fun z x ↦ associativityPerturbation H Hout G₀ G₁ L τ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G₀ G₁ L τ (equivRealProdCLM.symm z) x
                Complex.I) u z) -
          ν / 2 * ((2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
            ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
            CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ : ℤ) : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_add_abs
      hσ ha hc hmon hH hHs hHout hHouts hfin hfinout
  -- The curvature integrals of the family are bounded by those of the Hamiltonians.
  choose B hB using fun i ↦ (hH i).exists_bound_of_continuous_uncurry one_ne_zero (hHs i).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  obtain ⟨B₀, hB₀⟩ := hG₀.exists_bound_of_continuous_uncurry one_ne_zero hG₀s.continuous
  obtain ⟨B₁, hB₁⟩ := hG₁.exists_bound_of_continuous_uncurry one_ne_zero hG₁s.continuous
  refine ⟨C + (∑ i, B i + Bout + 2 * (B₀ + B₁)), fun L τ T₁ hL J Jin Jout hJ hJt hJin hJout x y κ κ'
    u hu ↦ ?_⟩
  have hL₂ : 2 < L := by linarith
  refine (hC L τ 2 T₁ hL _ J Jin Jout
    (fun z hz x v ↦ (contMDiffAt_uncurry_associativityPerturbation_apply (n := ⊤) hH hHs hHout
      hHouts hG₀ hG₀s hG₁ hG₁s hL v (q := (τ, z)) hz x).comp (z, x)
        (((contMDiffAt_const (c := τ)).prodMk_space contMDiffAt_fst).prodMk contMDiffAt_snd))
    (fun i z x v hz ↦ associativityPerturbation_cylindricalEndLift_of_two_le hL₂ τ (hH i) hz x v)
    (fun z x v hz ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two hL₂ τ hHout hz
      x v) hJ hJt hJin hJout x y κ κ' u hu).trans ?_
  gcongr
  exact σ.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le hH
    (fun i ↦ (hHs i).of_le (by simp)) hHout (hHouts.of_le (by simp)) hG₀ (hG₀s.of_le (by simp)) hG₁
    (hG₁s.of_le (by simp)) hL τ hB hBout hB₀ hB₁ u _

/-- **The energy ceiling of the associativity family in a positively monotone manifold.** In the
setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_associativityPerturbation_sub_index_le`, let
`ν ≥ 0`. For every `N` there is one constant which bounds the energies of all Floer solutions `u`
of the associativity family with `2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ') ≤ N`, for all neck lengths
`L > 4`, all `τ`, all admissible `J`, and all contractible orbits and cap classes. -/
theorem exists_forall_setIntegral_floerEnergyDensity_associativityPerturbation_le_of_index_le
    (hν : 0 ≤ ν) (N : ℤ) :
    ∃ C : ℝ, ∀ (L τ T₁ : ℝ) (hL : 4 < L)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
          (extChartAt I α).target)) →
      (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ i s t x, T₁ ≤ s →
        J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t)) x = Jin i t x) →
      (∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x) →
      ∀ (x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1)
        (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1)
        (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (u : ℝ × ℝ → M)
        (hu : IsFloerPuncturedSphere σ
          (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityPerturbation H Hout G₀ G₁ L τ) J (fun i ↦ (x i).val) y.val u),
        2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
          ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ ≤ N →
        ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
          σ.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G₀ G₁ L τ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G₀ G₁ L τ (equivRealProdCLM.symm z) x
              Complex.I) u z ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_associativityPerturbation_sub_index_le
      hσ ha hc hmon hH hHs hHout hHouts hfin hfinout hG₀ hG₀s hG₁ hG₁s
  refine ⟨ν / 2 * N + C, fun L τ T₁ hL J Jin Jout hJ hJt hJin hJout x y κ κ' u hu hN ↦ ?_⟩
  linarith [(abs_le.1 (hC L τ T₁ hL J Jin Jout hJ hJt hJin hJout x y κ κ' u hu)).2,
    mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hN) (div_nonneg hν zero_le_two)]

/-- **On a positively monotone manifold the index of the solutions of the associativity family is
bounded below.** In the setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_associativityPerturbation_sub_index_le`, let
`ν > 0`. Since the energy is nonnegative, `2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ')` is at least a
constant for all Floer solutions `u` of the associativity family, all neck lengths `L > 4`, all `τ`,
all admissible `J`, and all contractible orbits and cap classes. -/
theorem exists_forall_le_index_of_isFloerPuncturedSphere_associativityPerturbation (hν : 0 < ν) :
    ∃ m : ℤ, ∀ (L τ T₁ : ℝ) (hL : 4 < L)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
          (extChartAt I α).target)) →
      (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ i s t x, T₁ ≤ s →
        J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t)) x = Jin i t x) →
      (∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x) →
      ∀ (x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1)
        (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1)
        (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (u : ℝ × ℝ → M)
        (hu : IsFloerPuncturedSphere σ
          (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ)
          (associativityPerturbation H Hout G₀ G₁ L τ) J (fun i ↦ (x i).val) y.val u),
        m ≤ 2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
          ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_associativityPerturbation_sub_index_le
      hσ ha hc hmon hH hHs hHout hHouts hfin hfinout hG₀ hG₀s hG₁ hG₁s
  refine ⟨⌊-C / (ν / 2)⌋, fun L τ T₁ hL J Jin Jout hJ hJt hJin hJout x y κ κ' u hu ↦
    Int.cast_le (R := ℝ).1 ?_⟩
  refine (Int.floor_le _).trans ((div_le_iff₀' (half_pos hν)).2 ?_)
  linarith [(abs_le.1 (hC L τ T₁ hL J Jin Jout hJ hJt hJin hJout x y κ κ' u hu)).2,
    hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt]

end TauCeti.SmoothTwoForm
