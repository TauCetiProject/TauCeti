/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.RingTheory.NovikovModule.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Completed combinations of capped orbits, orbit by orbit

Let `H` be a Hamiltonian on a closed connected symplectic manifold whose contractible one-periodic
orbits are nondegenerate. A function on the capped orbits of `H` is a completed Floer chain
(`TauCeti.NovikovModule` for the potential `TauCeti.Floer.CappedOrbit.hamiltonianAction`) if its
support contains finitely many capped orbits of action at least any given level. There are finitely
many orbits, and recapping by a class `A` changes the action by the area of `A`. So the condition
can be checked on one orbit at a time, relative to a reference cap, and it then bounds the areas of
the classes.

The operations of Floer theory are given by counts of solutions, sorted by their classes `A` in the
period group. The count in the class `A` is the coefficient of the output with its reference cap
changed by `-A`. In this form, the criterion says that finitely many classes below every area level
have a nonzero count.

## Main results

* `TauCeti.Floer.CappedOrbit.mem_novikovModule_hamiltonianAction_iff`: the criterion.
-/

public section

open Function AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer.CappedOrbit

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {R : Type*} [Semiring R]

/-- **Completed combinations of capped orbits, orbit by orbit.** Let the contractible one-periodic
orbits of `H` be nondegenerate, and let `k y` be a reference cap of every orbit `y`. A function `m`
on the capped orbits is a completed combination for the action if and only if, for every orbit `y`
and every level `L`, only finitely many classes `A` of area less than `L` have a nonzero value of
`m` at `y` with the cap `-A + k y`. -/
theorem mem_novikovModule_hamiltonianAction_iff (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
    (k : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      OrbitCapClass a c y)
    (m : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H t)) → R) :
    m ∈ NovikovModule R (hamiltonianAction (c := c) hσ ha hH) ↔
      ∀ y L, {A : SphericalPeriodGroup a c |
        m ⟨y, -A +ᵥ k y⟩ ≠ 0 ∧ PeriodGroup.area _ _ A < L}.Finite := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hH.of_le (by simp)) hnd).to_subtype
  rw [NovikovModule.mem_iff_forall_finite_vadd_lt (hamiltonianAction_vadd_eq_sub hσ ha hH) k]
  refine forall₂_congr fun y L ↦ ?_
  rw [← Set.finite_neg]
  simp

end TauCeti.Floer.CappedOrbit
