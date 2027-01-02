/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Support
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Monotone

/-!
# Counting Floer trajectories of index one in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold, `H` a Hamiltonian of period one and `J_t` a periodic
family of almost complex structures. Let `x₀` and `x₁` be contractible one-periodic orbits of `H`
with cap classes `κ₀` and `κ₁`. A Floer trajectory of index one from `x₀` to `x₁` is rigid up to the
translations of the cylinder, for regular data. This file sorts the points of index one of the
moduli space `TauCeti.SmoothTwoForm.FloerModuliSpace` by their class `A` in the period group
relative to `κ₀` and `κ₁` (`TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass`), and counts them
class by class. The counts `n(x₁, x₀; A)` are the coefficients of the Floer differential.

* If the class `A` contains a trajectory of index one, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁) - 1`
  for the gradings `μ`, and `𝒜_H(x₀, κ₀) < 𝒜_H(x₁, κ₁) + σ(A)` for the capped actions.
* Recapping the orbits by classes `B₀` and `B₁` shifts the class: the count in the class `A` becomes
  the count in the class `A + B₁ - B₀` for the original caps.
* For smooth tame data with nondegenerate orbits, only finitely many classes of area less than a
  given `L` have a nonzero count, also if the areas of the spherical classes are dense in `ℝ`.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of trajectories up
to translation only when there are finitely many. For positively spherically monotone manifolds, and
data as in `TauCeti.SmoothTwoForm.isCompact_setOf_index_eq_one`, there are finitely many points of
index one of the moduli space in all classes together, if these points are isolated
(`TauCeti.SmoothTwoForm.finite_setOf_index_eq_one`). In that case at most one class has a
nonzero count, which is the number of all points of index one. Regular data have isolated
trajectories of index one, by the implicit function theorem. This is not proved here: isolation is a
hypothesis.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidFloerTrajectorySpace`: the points of index one and class `A` of the moduli space of Floer
  trajectories.
* `floerTrajectoryCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace`: the grading of the left end.
* `hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace`: the action of the left
  end.
* `rigidFloerTrajectorySpace_vadd_vadd` and `floerTrajectoryCount_vadd_vadd`: the recapping laws.
* `finite_setOf_floerTrajectoryCount_ne_zero_and_area_lt`: finitely many classes with a nonzero
  count below every area level.
* `finite_rigidFloerTrajectorySpace`: finiteness of the trajectories of index one in each class, up
  to translation, in a monotone manifold.
* `floerTrajectoryCount_eq_natCard`: in an aspherical manifold the count between orbits of
  consecutive gradings is the number of points of the moduli space.
* `floerTrajectoryCount_eq_ncard_of_ne_zero`: in a monotone manifold a nonzero count is the number
  of all points of index one.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the counts of connecting trajectories in monotone manifolds.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the counts of connecting trajectories by their
  classes.
-/

public section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

section Basic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (A : SphericalPeriodGroup a c)

/-- The **space of Floer trajectories of index one and class `A`**, up to translation: the points of
the moduli space of Floer trajectories from `x₀` to `x₁` which have index `1`, and class `A`
relative to the cap classes `κ₀` and `κ₁` of the orbits. -/
def rigidFloerTrajectorySpace : Set (FloerModuliSpace σ H J x₀.val x₁.val) :=
  {q | FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1 ∧ FloerModuliSpace.cylinderClass κ₀ κ₁ q = A}

/-- The **number of Floer trajectories of index one and class `A`** from `x₀` to `x₁`, up to
translation, relative to the cap classes `κ₀` and `κ₁` of the orbits. It is `0` if there are
infinitely many. -/
noncomputable def floerTrajectoryCount : ℕ :=
  (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.floerTrajectoryCount`. -/
theorem floerTrajectoryCount_def : floerTrajectoryCount hσ hc hH J κ₀ κ₁ A =
    (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).ncard :=
  (rfl)

variable {hσ hc hH J κ₀ κ₁ A}

@[simp]
theorem mem_rigidFloerTrajectorySpace {q : FloerModuliSpace σ H J x₀.val x₁.val} :
    q ∈ rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A ↔
      FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1 ∧ FloerModuliSpace.cylinderClass κ₀ κ₁ q = A :=
  Iff.rfl

/-- The class `A` contains a trajectory of index one, up to translation, exactly when there is a
Floer trajectory of index `1` and class `A`. -/
theorem nonempty_rigidFloerTrajectorySpace_iff :
    (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).Nonempty ↔
      ∃ (u : ℝ × ℝ → M) (hu : IsFloerTrajectory σ H J x₀.val x₁.val u),
        hu.index hσ hc hH κ₀ κ₁ = 1 ∧ hu.cylinderClass κ₀ κ₁ = A := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h f => exact ⟨f.val, mem_floerTrajectorySpace.1 f.property, by simpa using hq⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨Quotient.mk _ ⟨⟨u, hu.contMDiff_one.continuous⟩, mem_floerTrajectorySpace.2 hu⟩,
      by simpa using h⟩

variable (hσ hc hH J κ₀ κ₁) in
/-- The spaces of Floer trajectories of index one of different classes are disjoint. -/
theorem pairwise_disjoint_rigidFloerTrajectorySpace :
    Pairwise (Disjoint on rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁) :=
  fun _ _ hA ↦ disjoint_left.2 fun _ h h' ↦ hA (h.2.symm.trans h'.2)

variable (hσ hc hH J κ₀ κ₁) in
/-- The spaces of Floer trajectories of index one of the different classes make up the set of all
points of index one of the moduli space. -/
theorem iUnion_rigidFloerTrajectorySpace :
    ⋃ A, rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A =
      {q : FloerModuliSpace σ H J x₀.val x₁.val | FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1} := by
  ext q
  simp

/-- **The grading of the left end of a Floer trajectory of index one.** If the class `A` contains a
trajectory of index one, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁) - 1`. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace
    (h : (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ =
      2 * PeriodGroup.chern _ _ A + CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ - 1 := by
  obtain ⟨u, hu, h₁, rfl⟩ := nonempty_rigidFloerTrajectorySpace_iff.1 h
  rw [IsFloerTrajectory.index_def] at h₁
  linarith

/-- **The action of the left end of a Floer trajectory of index one.** If the class `A` contains a
trajectory of index one, then `𝒜_H(x₀, κ₀) < 𝒜_H(x₁, κ₁) + σ(A)`. -/
theorem hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
    (h : (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).Nonempty) :
    CappedOrbit.hamiltonianAction hσ ha hH ⟨x₀, κ₀⟩ <
      CappedOrbit.hamiltonianAction hσ ha hH ⟨x₁, κ₁⟩ + PeriodGroup.area _ _ A := by
  obtain ⟨u, hu, h₁, rfl⟩ := nonempty_rigidFloerTrajectorySpace_iff.1 h
  exact hu.hamiltonianAction_lt_add_area_cylinderClass_of_index_ne_zero hσ ha hc hH hHper hJ hJper
    hJt κ₀ κ₁ (by simp [h₁])

/-- A class with a nonzero count contains a Floer trajectory of index one. -/
theorem nonempty_rigidFloerTrajectorySpace_of_floerTrajectoryCount_ne_zero
    (h : floerTrajectoryCount hσ hc hH J κ₀ κ₁ A ≠ 0) :
    (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).Nonempty :=
  nonempty_of_ncard_ne_zero h

/-- If the first Chern number determines a class of the period group, for instance in a monotone
manifold, then two classes which both contain a Floer trajectory of index one from `x₀` to `x₁` are
equal. -/
theorem eq_of_nonempty_rigidFloerTrajectorySpace {A' : SphericalPeriodGroup a c}
    (hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ))
    (h : (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).Nonempty)
    (h' : (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A').Nonempty) : A = A' :=
  hinj <| by
    linarith [hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace h,
      hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace h']

/-- If the first Chern number determines a class of the period group, for instance in a monotone
manifold, then a nonzero count in one class is the number of all points of index one of the moduli
space. -/
theorem floerTrajectoryCount_eq_ncard_of_ne_zero
    (hinj : Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup a c → ℤ))
    (h : floerTrajectoryCount hσ hc hH J κ₀ κ₁ A ≠ 0) :
    floerTrajectoryCount hσ hc hH J κ₀ κ₁ A =
      {q : FloerModuliSpace σ H J x₀.val x₁.val |
        FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1}.ncard := by
  rw [floerTrajectoryCount_def, ← iUnion_rigidFloerTrajectorySpace]
  congr 1
  refine (subset_iUnion _ _).antisymm (iUnion_subset fun A' q hq ↦ ?_)
  rwa [eq_of_nonempty_rigidFloerTrajectorySpace hinj
    (nonempty_rigidFloerTrajectorySpace_of_floerTrajectoryCount_ne_zero h) ⟨q, hq⟩]

/-- **On a trivial period group the count is the number of all trajectories.** If the area and the
first Chern number of every sphere vanish, as in a symplectically aspherical manifold, there is only
one class. If moreover the grading of `x₁` is one more than that of `x₀`, every Floer trajectory
from `x₀` to `x₁` has index one, and the count is the number of points of the moduli space. It is
`0` if there are infinitely many. -/
theorem floerTrajectoryCount_eq_natCard [Subsingleton (SphericalPeriodGroup a c)]
    (h : CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ =
      CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ + 1) :
    floerTrajectoryCount hσ hc hH J κ₀ κ₁ A = Nat.card (FloerModuliSpace σ H J x₀.val x₁.val) := by
  have hU : rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A = univ :=
    eq_univ_of_forall fun q ↦ mem_rigidFloerTrajectorySpace.2
      ⟨by rw [FloerModuliSpace.index_eq_sub_of_subsingleton, h, add_sub_cancel_left],
        Subsingleton.elim _ _⟩
  rw [floerTrajectoryCount_def, hU, ncard_univ]

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH J κ₀ κ₁ A)

/-- **The recapping law of the spaces of trajectories of index one.** The trajectories of class `A`
relative to the cap classes `B₀ + κ₀` and `B₁ + κ₁` are those of class `A + B₁ - B₀` relative to
`κ₀` and `κ₁`. -/
@[simp]
theorem rigidFloerTrajectorySpace_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    rigidFloerTrajectorySpace hσ hc hH J (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ (A + B₁ - B₀) := by
  ext q
  rw [mem_rigidFloerTrajectorySpace, mem_rigidFloerTrajectorySpace,
    FloerModuliSpace.index_eq_index hσ hc hH _ κ₀ _ κ₁, FloerModuliSpace.cylinderClass_vadd_vadd,
    sub_eq_iff_eq_add, eq_sub_iff_add_eq]

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B₀ + κ₀` and `B₁ + κ₁` is the count in the class `A + B₁ - B₀` relative to `κ₀` and `κ₁`. -/
@[simp]
theorem floerTrajectoryCount_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    floerTrajectoryCount hσ hc hH J (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      floerTrajectoryCount hσ hc hH J κ₀ κ₁ (A + B₁ - B₀) := by
  rw [floerTrajectoryCount_def, floerTrajectoryCount_def, rigidFloerTrajectorySpace_vadd_vadd]

end Recapping

end Basic

section Finite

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

/-- **Finitely many classes below every area level have a nonzero count.** Let `σ` be a symplectic
form on a closed manifold `M`, and `a` its integral on spherical classes. Let `H` and `J` be smooth
and of period one, with `J` tamed by `σ` and nondegenerate one-periodic orbits of `H`. Then for all
contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every `L` only finitely many classes
`A` of area less than `L` have a nonzero count. The areas of the spherical classes may be dense in
`ℝ`. Only finitely many of these classes contain a Floer trajectory of any index, by
`TauCeti.SmoothTwoForm.finite_setOf_cylinderClass_eq_and_area_lt`. -/
theorem finite_setOf_floerTrajectoryCount_ne_zero_and_area_lt (hσ : σ.IsSymplectic)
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
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A | floerTrajectoryCount hσ hc hH J κ₀ κ₁ A ≠ 0 ∧ PeriodGroup.area _ _ A < L}.Finite := by
  refine (finite_setOf_cylinderClass_eq_and_area_lt hσ ha hH hHper hJ hJper hJt hnd κ₀ κ₁ L).subset
    fun A ⟨hA, hL⟩ ↦ ⟨?_, hL⟩
  obtain ⟨u, hu, -, huA⟩ := nonempty_rigidFloerTrajectorySpace_iff.1
    (nonempty_rigidFloerTrajectorySpace_of_floerTrajectoryCount_ne_zero hA)
  exact ⟨u, hu, huA⟩

end Finite

section Monotone

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {τ : ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

/-- **Finiteness of the counted Floer trajectories in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic
orbits of `H` be nondegenerate, and suppose that Floer trajectories have nonnegative index and that
those of index `0` have equal ends, as for regular data. If the points of index one of the moduli
space of trajectories from `x₀` to `x₁` are isolated, then in every class there are finitely many,
so `TauCeti.SmoothTwoForm.floerTrajectoryCount` is their number. There are also finitely many in all
classes together, by `TauCeti.SmoothTwoForm.finite_setOf_index_eq_one`. -/
theorem finite_rigidFloerTrajectorySpace (hσ : σ.IsSymplectic)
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
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hind : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ H J y₀.val y₁.val w) (κ₀ : OrbitCapClass a c y₀)
      (κ₁ : OrbitCapClass a c y₁),
      0 ≤ hw.index hσ hc hH κ₀ κ₁ ∧ (hw.index hσ hc hH κ₀ κ₁ = 0 → y₀ = y₁))
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁)
    (hiso : IsDiscrete {q : FloerModuliSpace σ H J x₀.val x₁.val |
      FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1}) (A : SphericalPeriodGroup a c) :
    (rigidFloerTrajectorySpace hσ hc hH J κ₀ κ₁ A).Finite :=
  (finite_setOf_index_eq_one hσ ha hc hH hHper hJ hJper hJt hnd hτ hmon hind κ₀ κ₁ hiso).subset
    fun _ hq ↦ hq.1

end Monotone

end TauCeti.SmoothTwoForm
