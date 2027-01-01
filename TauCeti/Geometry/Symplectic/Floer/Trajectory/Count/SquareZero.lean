/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The square of the Floer differential and once-broken trajectories

Let `(M, σ)` be a closed connected symplectic manifold, let `H` be a smooth Hamiltonian of period
one with nondegenerate one-periodic orbits, and let `d` be the Floer differential modulo two of
completed chains on the capped orbits of `H` (`TauCeti.SmoothTwoForm.floerDifferential`). This file
relates the equation `d (d f) = 0` to a count.

A once-broken Floer trajectory (`TauCeti.SmoothTwoForm.OnceBrokenFloerTrajectory`) from `p₀` to `p₁`
consists of a capped orbit `p` and two Floer trajectories of index one, up to translation, from `p₀`
to `p` and from `p` to `p₁`, along which the caps are glued. They are the expected ends of the
one-dimensional spaces of Floer trajectories of index two up to translation. For capped orbits `p₀`
and `p₁`:

* There are none unless `μ(p₀) = μ(p₁) - 2`.
* There are finitely many if the spaces of trajectories of index one are finite up to translation,
  although the breaking orbit runs over infinitely many capped orbits. Its action lies between those
  of `p₀` and `p₁`, and only finitely many capped orbits of action at least a given level have a
  trajectory of index one to `p₁`. This holds also if the periods of the action are dense in `ℝ`.
* Their number modulo two is the coefficient of `p₀` in `d (d p₁)`.

So `d (d f) = 0` for all completed chains `f` if and only if the number of once-broken trajectories
is even for all capped orbits
(`TauCeti.SmoothTwoForm.forall_floerDifferential_floerDifferential_eq_zero_iff`).

That the numbers are even is not proved here. For regular data without bubbling it is expected from
the compactification of the one-dimensional spaces of trajectories to compact one-manifolds, whose
boundary points are the once-broken trajectories.

## Main definitions

* `TauCeti.SmoothTwoForm.OnceBrokenFloerTrajectory`: the once-broken Floer trajectories with given
  capped orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_onceBrokenFloerTrajectory`: the degree of a once-broken
  trajectory.
* `finite_onceBrokenFloerTrajectory`: there are finitely many if the spaces of trajectories of index
  one are finite.
* `natCast_card_onceBrokenFloerTrajectory`: their number modulo two is a coefficient of the square
  of the differential.
* `forall_floerDifferential_floerDifferential_eq_zero_iff`: the differential squares to zero if and
  only if the numbers of once-broken trajectories are even.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the differential in monotone manifolds.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule

section Defs

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t))

/-- The **once-broken Floer trajectories** from the capped orbit `p₀` to the capped orbit `p₁`: a
capped orbit `p`, a Floer trajectory of index one, up to translation, from `p` to `p₁`, and one from
`p₀` to `p`, such that the cap of `p` is obtained by following that of `p₁` along the first and the
cap of `p₀` by following that of `p` along the second. As for
`TauCeti.SmoothTwoForm.floerDifferentialKernel`, the input `p₁` comes first. -/
abbrev OnceBrokenFloerTrajectory : Type _ :=
  Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
    rigidFloerTrajectorySpace hσ hc hH J p.2 p₁.2 0 ×
      rigidFloerTrajectorySpace hσ hc hH J p₀.2 p.2 0

variable {hσ hc hH J p₁ p₀}

/-- **The degree of a once-broken trajectory.** If there is a once-broken Floer trajectory from `p₀`
to `p₁`, then `μ(p₀) = μ(p₁) - 2`. -/
theorem hamiltonianGrading_eq_of_nonempty_onceBrokenFloerTrajectory
    (h : Nonempty (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀)) :
    CappedOrbit.hamiltonianGrading hσ hc hH p₀ =
      CappedOrbit.hamiltonianGrading hσ hc hH p₁ - 2 := by
  obtain ⟨p, u, v⟩ := h
  have hu := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, u.property⟩
  have hv := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, v.property⟩
  rw [map_zero, mul_zero, zero_add] at hu hv
  linarith

/-- **The number of once-broken trajectories modulo two**, if it is finite, is the coefficient of
`p₀` in `d (d p₁)`: the coefficient of the composite of the kernel of the Floer differential with
itself. By `TauCeti.SmoothTwoForm.finite_onceBrokenFloerTrajectory` it is finite if the spaces of
trajectories of index one are. -/
theorem natCast_card_onceBrokenFloerTrajectory
    [Finite (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀)] :
    (Nat.card (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀) : ZMod 2) =
      kernelComp (floerDifferentialKernel hσ hc hH J) (floerDifferentialKernel hσ hc hH J)
        p₁ p₀ := by
  simp only [Nat.cast_card_sigma_eq_finsum, Nat.card_prod, Nat.cast_mul, Nat.card_coe_set_eq,
    kernelComp_apply, floerDifferentialKernel_def, floerTrajectoryCount_def]

end Defs

section Closed

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
  (hnd : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
  (htraj : ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
    (rigidFloerTrajectorySpace hσ hc hH J p.2 p'.2 0).Finite)

include ha hHper hJ hJper hJt hnd htraj

/-- **Finitely many once-broken trajectories.** Suppose that there are finitely many Floer
trajectories of index one, up to translation, between any two capped orbits. Then there are finitely
many once-broken Floer trajectories between any two: only finitely many capped orbits occur at the
breaking. -/
theorem finite_onceBrokenFloerTrajectory
    (p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    Finite (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀) := by
  have htraj' (p p') := (htraj p p').to_subtype
  have := (finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction hσ ha hc hH
    hHper hJ hJper hJt hnd p₁ (CappedOrbit.hamiltonianAction hσ ha hH p₀)).to_subtype
  -- The capped orbit at the breaking has a trajectory to `p₁`, and larger action than `p₀`.
  refine .of_surjective (fun x : Σ p : {p : CappedOrbit a c _ |
      (rigidFloerTrajectorySpace hσ hc hH J p.2 p₁.2 0).Nonempty ∧
        CappedOrbit.hamiltonianAction hσ ha hH p₀ ≤ CappedOrbit.hamiltonianAction hσ ha hH p},
      rigidFloerTrajectorySpace hσ hc hH J p.val.2 p₁.2 0 ×
        rigidFloerTrajectorySpace hσ hc hH J p₀.2 p.val.2 0 ↦
    (⟨x.1, x.2⟩ : OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀)) fun ⟨p, u, v⟩ ↦
      ⟨⟨⟨p, ⟨_, u.property⟩, ?_⟩, u, v⟩, rfl⟩
  simpa using (hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha hHper hJ
    hJper hJt ⟨_, v.property⟩).le

variable [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)]

/-- **The equation `d (d f) = 0` is a parity statement.** Suppose that there are finitely many Floer
trajectories of index one, up to translation, between any two capped orbits, as in monotone
manifolds for regular data (`TauCeti.SmoothTwoForm.finite_rigidFloerTrajectorySpace`). Then the
mod-two Floer differential squares to zero on all completed chains if and only if the number of
once-broken Floer trajectories from `p₀` to `p₁` is even for any capped orbits `p₁` and `p₀` with
`μ(p₀) = μ(p₁) - 2`. -/
theorem forall_floerDifferential_floerDifferential_eq_zero_iff :
    (∀ f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH),
      floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd
        (floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f) = 0) ↔
      ∀ p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t),
        CappedOrbit.hamiltonianGrading hσ hc hH p₀ =
          CappedOrbit.hamiltonianGrading hσ hc hH p₁ - 2 →
        Even (Nat.card (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀)) := by
  have hδ (p₁ p₀) (h : floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0) :
      CappedOrbit.hamiltonianAction hσ ha hH p₀ ≤ CappedOrbit.hamiltonianAction hσ ha hH p₁ + 0 :=
    (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha hHper hJ hJper hJt h).le.trans_eq
      (add_zero _).symm
  have hfin := finite_onceBrokenFloerTrajectory hσ ha hc hH hHper hJ hJper hJt hnd htraj
  have key := kernelMap_comp_eq_zero_iff hδ
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hH hHper hJ hJper hJt hnd) hδ
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hH hHper hJ hJper hJt hnd)
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.zero_apply, funext_iff,
    Pi.zero_apply] at key
  simp only [floerDifferential_eq_kernelMap hσ ha hc hH hHper hJ hJper hJt hnd hδ]
  refine key.trans (forall₂_congr fun p₁ p₀ ↦ ?_)
  rw [← natCast_card_onceBrokenFloerTrajectory, ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hne : Nonempty (OnceBrokenFloerTrajectory hσ hc hH J p₁ p₀)
  · exact h (hamiltonianGrading_eq_of_nonempty_onceBrokenFloerTrajectory hne)
  · have := not_nonempty_iff.1 hne
    simp

end Closed

end TauCeti.SmoothTwoForm
