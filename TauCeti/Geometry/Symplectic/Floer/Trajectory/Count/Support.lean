/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Basic

/-!
# The classes of Floer trajectories in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold, `H` a smooth Hamiltonian of period one and `J_t` a
smooth periodic family of almost complex structures tamed by `σ`. The Floer trajectories from a
contractible orbit `x₀` to a contractible orbit `x₁` are sorted by their class in the period group,
relative to cap classes `κ₀` and `κ₁` of the orbits
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`). By the energy identity
the areas of these classes are bounded below. This file shows that, if the one-periodic orbits of
`H` are nondegenerate, only finitely many classes have area less than a given `L`. So a count of
trajectories, class by class, is a series in the completed coefficient ring of Floer homology.

The bound on the area alone does not give this finiteness: the area may take infinitely many values
in a bounded interval on the spherical classes. Trajectories of bounded energy have bounded
integrals of every closed two-form, not only of `σ`, so their classes lie in a bounded part of a
finitely generated group. No monotonicity is assumed, and nothing is assumed of the bubbling of
spheres or of the regularity of the data.

Floer trajectories are continuation cylinders for data which do not depend on `s`, so both results
are special cases of those for continuation cylinders
(`TauCeti.SmoothTwoForm.finite_setOf_continuationCylinderClass_eq_and_area_lt`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `finite_setOf_cylinderClass_eq_and_setIntegral_floerEnergyDensity_le`: trajectories of bounded
  energy represent finitely many classes.
* `finite_setOf_cylinderClass_eq_and_area_lt`: finitely many classes below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  the Floer differential.
-/

public section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

/-- **Floer trajectories of bounded energy represent finitely many classes.** Let `σ` be a
nondegenerate two-form on a closed manifold, not necessarily closed, and let the one-periodic orbits
of `H` be nondegenerate. For contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every
`E₀`, only finitely many classes in the period group are the class of a Floer trajectory from `x₀`
to `x₁` of energy at most `E₀`. The homomorphisms `a` and `c` that define the cap classes are
arbitrary. -/
theorem finite_setOf_cylinderClass_eq_and_setIntegral_floerEnergyDensity_le
    (hω : σ.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a c | ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerTrajectory σ H J x₀.val x₁.val u), hu.cylinderClass κ₀ κ₁ = A ∧
        ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
          E₀}.Finite := by
  exact (finite_setOf_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le hnd hnd
    (isContinuationData_comp_snd hω hH hHper hJ hJper hJt) κ₀ κ₁ E₀).subset
      fun _ ⟨u, hu, hA, hE⟩ ↦ ⟨u, hu.toIsFiniteEnergyContinuationCylinder, hA, hE⟩

/-- **Finitely many classes of Floer trajectories below every area level.** Let `a` be the integral
of `σ` on spherical classes, and let the one-periodic orbits of `H` be nondegenerate. For
contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every `L`, only finitely many classes
of area less than `L` in the period group are the class of a Floer trajectory from `x₀` to `x₁`. The
areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_cylinderClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ (u : ℝ × ℝ → M)
      (hu : IsFloerTrajectory σ H J x₀.val x₁.val u), hu.cylinderClass κ₀ κ₁ = A) ∧
        PeriodGroup.area _ _ A < L}.Finite := by
  exact (finite_setOf_continuationCylinderClass_eq_and_area_lt hnd hnd hσ ha
    (isContinuationData_comp_snd hσ.isNondegenerate hH hHper hJ hJper hJt) κ₀ κ₁ L).subset
      fun _ ⟨⟨u, hu, hA⟩, hL⟩ ↦ ⟨⟨u, hu.toIsFiniteEnergyContinuationCylinder, hA⟩, hL⟩

end TauCeti.SmoothTwoForm
