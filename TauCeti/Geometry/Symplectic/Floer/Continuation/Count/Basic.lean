/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Family.Basic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Classes

/-!
# Counting rigid continuation cylinders in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold and let `(H, J)` be continuation data from `(H₀, J₀)`
to `(H₁, J₁)` (`TauCeti.SmoothTwoForm.IsContinuationData`). Let `x₀` and `x₁` be contractible
one-periodic orbits of `H₀` and of `H₁`, with cap classes `κ₀` and `κ₁`. For regular data the
continuation cylinders of index `0` from `x₀` to `x₁` are isolated. This file sorts them by their
class `A` in the period group relative to `κ₀` and `κ₁`
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`), and counts them class by
class. The counts are the coefficients of the continuation map of Floer homology.

One choice of data is a family over a point, so the rigid cylinders are the rigid solutions of the
constant family over a point (`TauCeti.SmoothTwoForm.rigidContinuationCylinderFamilySpace`), and the
properties below are deduced from those for families.

* If the class `A` contains a cylinder of index `0`, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁)` for the
  gradings `μ`.
* Recapping the orbits by classes `B₀` and `B₁` shifts the class: the count in the class `A` becomes
  the count in the class `A + B₁ - B₀` for the original caps.
* If the one-periodic orbits of `H₀` and `H₁` are nondegenerate, only finitely many classes of area
  less than a given `L` have a nonzero count, also if the areas of the spherical classes are dense
  in `ℝ`. This is the case of one choice of data of the corresponding statement for compact
  families, `TauCeti.SmoothTwoForm.finite_setOf_exists_continuationCylinderClass_eq_and_area_lt`. No
  monotonicity is assumed, nor anything of the bubbling of spheres.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of cylinders only
when there are finitely many. This finiteness, for regular data, is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidContinuationCylinderSpace`: the continuation cylinders of index `0` and class `A`.
* `continuationCylinderCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `continuationCylinderFamilyCount_singleton`: the count of a family over a point is the count for
  the data at this point.
* `hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderSpace`: the grading of the left end.
* `rigidContinuationCylinderSpace_vadd_vadd` and `continuationCylinderCount_vadd_vadd`: the
  recapping laws.
* `finite_setOf_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le`: continuation
  cylinders of bounded energy represent finitely many classes.
* `finite_setOf_continuationCylinderCount_ne_zero_and_area_lt`: finitely many classes with a nonzero
  count below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 12.1.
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
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (H : ℝ × ℝ → M → ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (A : SphericalPeriodGroup a c)

/-- The **space of rigid continuation cylinders of class `A`**: the continuation cylinders from `x₀`
to `x₁` which have index `0`, and class `A` relative to the cap classes `κ₀` and `κ₁` of the
orbits, as a subset of `C(ℝ × ℝ, M)`. -/
def rigidContinuationCylinderSpace : Set C(ℝ × ℝ, M) :=
  {u | ∃ hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
    hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = 0 ∧ hu.cylinderClass κ₀ κ₁ = A}

/-- The **number of rigid continuation cylinders of class `A`** from `x₀` to `x₁`, relative to the
cap classes `κ₀` and `κ₁` of the orbits. It is `0` if there are infinitely many. -/
noncomputable def continuationCylinderCount : ℕ :=
  (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.continuationCylinderCount`. -/
theorem continuationCylinderCount_def : continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ A =
    (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).ncard :=
  (rfl)

variable {hσ hc hH₀ hH₁ H J κ₀ κ₁ A}

@[simp]
theorem mem_rigidContinuationCylinderSpace {u : C(ℝ × ℝ, M)} :
    u ∈ rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A ↔
      ∃ hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
        hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = 0 ∧ hu.cylinderClass κ₀ κ₁ = A :=
  Iff.rfl

section Family

/-! ### Families over a point -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (hσ hc hH₀ hH₁ κ₀ κ₁ A) in
/-- **Families over a point.** If `P` is zero-dimensional, the rigid solutions of a family over the
point `p` are the rigid continuation cylinders of the data at `p`. -/
theorem rigidContinuationCylinderFamilySpace_singleton (H : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hP : Module.finrank ℝ P = 0) (p : P) :
    rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J {p} κ₀ κ₁ A =
      Prod.mk p '' rigidContinuationCylinderSpace hσ hc hH₀ hH₁ (H p) (J p) κ₀ κ₁ A := by
  ext ⟨q, u⟩
  simp only [mem_rigidContinuationCylinderFamilySpace, mem_singleton_iff, hP, Nat.cast_zero,
    add_zero, mem_image, mem_rigidContinuationCylinderSpace, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨u, h, rfl, rfl⟩
  · rintro ⟨_, h, rfl, rfl⟩
    exact ⟨rfl, h⟩

variable (hσ hc hH₀ hH₁ κ₀ κ₁ A) in
/-- **The count of a family over a point** is the count for the data at this point. -/
theorem continuationCylinderFamilyCount_singleton (H : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hP : Module.finrank ℝ P = 0) (p : P) :
    continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J {p} κ₀ κ₁ A =
      continuationCylinderCount hσ hc hH₀ hH₁ (H p) (J p) κ₀ κ₁ A := by
  rw [continuationCylinderFamilyCount_def, rigidContinuationCylinderFamilySpace_singleton _ _ _ _ _
    _ _ _ _ hP, ncard_image_of_injective _ (Prod.mk_right_injective p),
    continuationCylinderCount_def]

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁ A) in
/-- The rigid continuation cylinders for one choice of data are the rigid solutions of the constant
family over a point. -/
private theorem rigidContinuationCylinderSpace_eq_preimage :
    rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A = Prod.mk 0 ⁻¹'
      rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ (fun _ : Unit ↦ H) (fun _ ↦ J) {0} κ₀ κ₁
        A := by
  rw [rigidContinuationCylinderFamilySpace_singleton _ _ _ _ _ _ _ _ _
    Module.finrank_zero_of_subsingleton, preimage_image_eq _ (Prod.mk_right_injective _)]

end Family

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁) in
/-- The spaces of rigid continuation cylinders of different classes are disjoint. -/
theorem pairwise_disjoint_rigidContinuationCylinderSpace :
    Pairwise (Disjoint on rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁) := fun _ _ hA ↦ by
  simpa only [onFun, rigidContinuationCylinderSpace_eq_preimage] using
    (pairwise_disjoint_rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ _ _ _ κ₀ κ₁ hA).preimage _

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁) in
/-- The spaces of rigid continuation cylinders of the different classes make up the set of all
continuation cylinders of index `0`. -/
theorem iUnion_rigidContinuationCylinderSpace :
    ⋃ A, rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A =
      {u : C(ℝ × ℝ, M) | ∃ hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u,
        hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = 0} := by
  simp only [rigidContinuationCylinderSpace_eq_preimage, ← preimage_iUnion,
    iUnion_rigidContinuationCylinderFamilySpace]
  ext u
  simp [Module.finrank_zero_of_subsingleton]

/-- **The grading of the left end of a rigid continuation cylinder.** If the class `A` contains a
continuation cylinder of index `0`, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁)`. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderSpace
    (h : (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hH₀ ⟨x₀, κ₀⟩ =
      2 * PeriodGroup.chern _ _ A + CappedOrbit.hamiltonianGrading hσ hc hH₁ ⟨x₁, κ₁⟩ := by
  rw [rigidContinuationCylinderSpace_eq_preimage] at h
  obtain ⟨_, hu⟩ := h
  simpa [Module.finrank_zero_of_subsingleton] using
    hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderFamilySpace ⟨_, hu⟩

/-- A class with a nonzero count contains a rigid continuation cylinder. -/
theorem nonempty_rigidContinuationCylinderSpace_of_continuationCylinderCount_ne_zero
    (h : continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ A ≠ 0) :
    (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ A).Nonempty :=
  nonempty_of_ncard_ne_zero h

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁ A)

/-- **The recapping law of the spaces of rigid continuation cylinders.** The cylinders of class `A`
relative to the cap classes `B₀ + κ₀` and `B₁ + κ₁` are those of class `A + B₁ - B₀` relative to
`κ₀` and `κ₁`. -/
@[simp]
theorem rigidContinuationCylinderSpace_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J κ₀ κ₁ (A + B₁ - B₀) := by
  simp only [rigidContinuationCylinderSpace_eq_preimage,
    rigidContinuationCylinderFamilySpace_vadd_vadd]

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B₀ + κ₀` and `B₁ + κ₁` is the count in the class `A + B₁ - B₀` relative to `κ₀` and `κ₁`. -/
@[simp]
theorem continuationCylinderCount_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    continuationCylinderCount hσ hc hH₀ hH₁ H J (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ (A + B₁ - B₀) := by
  rw [continuationCylinderCount_def, continuationCylinderCount_def,
    rigidContinuationCylinderSpace_vadd_vadd]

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
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

include hnd₀ hnd₁

/-- **Continuation cylinders of bounded energy represent finitely many classes.** Let `σ` be a
nondegenerate two-form on a closed manifold, not necessarily closed, and let the one-periodic orbits
of `H₀` and of `H₁` be nondegenerate. For contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁`
and every `E₀`, only finitely many classes in the period group are the class of a continuation
cylinder from `x₀` to `x₁` of energy at most `E₀`. The homomorphisms `a` and `c` that define the cap
classes are arbitrary. -/
theorem finite_setOf_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le
    {hω : σ.IsNondegenerate} (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a c | ∃ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u), hu.cylinderClass κ₀ κ₁ = A ∧
        ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z ≤ E₀}.Finite := by
  -- One choice of data is a constant family over a point.
  exact (finite_setOf_exists_continuationCylinderClass_eq_and_setIntegral_floerEnergyDensity_le
    hnd₀ hnd₁ (hD.isContinuationDataFamily ({0} : Set ℝ)) isCompact_singleton κ₀ κ₁ E₀).subset
      fun _ ⟨u, hu, h⟩ ↦ ⟨0, rfl, u, hu, h⟩

/-- **Finitely many classes of continuation cylinders below every area level.** Let `a` be the
integral of `σ` on spherical classes, and let the one-periodic orbits of `H₀` and of `H₁` be
nondegenerate. For contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁` and every `L`, only
finitely many classes of area less than `L` in the period group are the class of a continuation
cylinder from `x₀` to `x₁`. The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_continuationCylinderClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u), hu.cylinderClass κ₀ κ₁ = A) ∧
        PeriodGroup.area _ _ A < L}.Finite := by
  exact (finite_setOf_exists_continuationCylinderClass_eq_and_area_lt hnd₀ hnd₁ hσ ha
    (hD.isContinuationDataFamily ({0} : Set ℝ)) isCompact_singleton κ₀ κ₁ L).subset
      fun _ ⟨⟨u, hu, h⟩, hL⟩ ↦ ⟨⟨0, rfl, u, hu, h⟩, hL⟩

/-- **Finitely many classes below every area level have a nonzero count.** Let `σ` be a symplectic
form on a closed manifold `M`, and `a` its integral on spherical classes. For continuation data
between Hamiltonians `H₀` and `H₁` with nondegenerate one-periodic orbits, for contractible orbits
`x₀`, `x₁` with cap classes `κ₀`, `κ₁` and for every `L`, only finitely many classes of area less
than `L` have a nonzero count of rigid continuation cylinders. -/
theorem finite_setOf_continuationCylinderCount_ne_zero_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A | continuationCylinderCount hσ hc hD.contMDiff_left hD.contMDiff_right H J κ₀ κ₁ A ≠ 0 ∧
      PeriodGroup.area _ _ A < L}.Finite := by
  -- One choice of data is a constant family over a point.
  simpa only [continuationCylinderFamilyCount_singleton _ _ _ _ _ _ _ _ _
    Module.finrank_zero_of_subsingleton] using
    finite_setOf_continuationCylinderFamilyCount_ne_zero_and_area_lt hnd₀ hnd₁ hσ ha hc
      hD.contMDiff_left hD.contMDiff_right (hD.isContinuationDataFamily ({0} : Set Unit))
      isCompact_singleton κ₀ κ₁ L

end Finite

end TauCeti.SmoothTwoForm
