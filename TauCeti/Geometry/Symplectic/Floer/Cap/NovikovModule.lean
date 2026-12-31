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

Let `H` be a Hamiltonian on a closed connected symplectic manifold with finitely many contractible
one-periodic orbits, for instance nondegenerate ones. A function on the capped orbits of `H` is a
completed Floer chain (`TauCeti.NovikovModule` for the potential
`TauCeti.Floer.CappedOrbit.hamiltonianAction`) if its support contains finitely many capped orbits
of action at least any given level. Recapping by a class `A` changes the action by the area of `A`.
So the condition can be checked on one orbit at a time, relative to a reference cap, and it then
bounds the areas of the classes. This only uses how the potential changes under recapping, and is
stated for every potential on the capped orbits of a time-dependent vector field which changes in
this way.

The operations of Floer theory are given by counts of solutions, sorted by their classes `A` in the
period group. The count in the class `A` is the coefficient of the output with its reference cap
changed by `-A`. In this form, the criterion says that finitely many classes below every area level
have a nonzero count.

## Main results

* `TauCeti.Floer.CappedOrbit.mem_novikovModule_iff`: the criterion for a potential which changes by
  the area under recapping, if there are finitely many orbits.
* `TauCeti.Floer.CappedOrbit.mem_novikovModule_hamiltonianAction_iff`: the criterion for the action,
  if the orbits are nondegenerate.
-/

public section

open Function AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer.CappedOrbit

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [PathConnectedSpace M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {R : Type*} [Semiring R]

/-- **Completed combinations of capped orbits, orbit by orbit.** Let there be finitely many
contractible one-periodic orbits, let the potential `F` of the capped orbits increase by the area
under recapping, and let `k y` be a reference cap of every orbit `y`. A function `m` on the capped
orbits is a completed combination for `F` if and only if, for every orbit `y` and every level `L`,
only finitely many classes `A` of area less than `L` have a nonzero value of `m` at `y` with the cap
`-A + k y`. -/
theorem mem_novikovModule_iff {X : ℝ → (x : M) → TangentSpace I x}
    [Finite (contractiblePeriodicSolutions X 1)] {F : CappedOrbit a c X → ℝ}
    (hF : ∀ (y : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup a c)
      (κ : OrbitCapClass a c y), F ⟨y, B +ᵥ κ⟩ = F ⟨y, κ⟩ - (-PeriodGroup.area _ _) B)
    (k : ∀ y : contractiblePeriodicSolutions X 1, OrbitCapClass a c y)
    (m : CappedOrbit a c X → R) :
    m ∈ NovikovModule R F ↔
      ∀ y L, {A : SphericalPeriodGroup a c |
        m ⟨y, -A +ᵥ k y⟩ ≠ 0 ∧ PeriodGroup.area _ _ A < L}.Finite := by
  rw [NovikovModule.mem_iff_forall_finite_vadd_lt hF k]
  refine forall₂_congr fun y L ↦ ?_
  rw [← Set.finite_neg]
  simp

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0} {H : ℝ → M → ℝ}

/-- **Completed Floer chains, orbit by orbit.** Let the contractible one-periodic orbits of `H` be
nondegenerate, and let `k y` be a reference cap of every orbit `y`. A function `m` on the capped
orbits is a completed combination for the action if and only if, for every orbit `y` and every level
`L`, only finitely many classes `A` of area less than `L` have a nonzero value of `m` at `y` with
the cap `-A + k y`. -/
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
  exact mem_novikovModule_iff (hamiltonianAction_vadd_eq_sub hσ ha hH) k m

end TauCeti.Floer.CappedOrbit
