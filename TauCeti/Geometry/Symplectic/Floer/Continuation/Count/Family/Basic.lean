/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.Continuation.DataFamily
import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Classes

/-!
# Counting the rigid continuation cylinders of a family of data

Let `(M, σ)` be a closed symplectic manifold, and let `(H_p, J_p)` be a family of continuation data
from `(H₀, J₀)` to `(H₁, J₁)` with parameters `p` in a subset `C` of a normed space `P`
(`TauCeti.SmoothTwoForm.IsContinuationDataFamily`). Let `x₀` and `x₁` be contractible one-periodic
orbits of `H₀` and of `H₁`, with cap classes `κ₀` and `κ₁`. A solution of the family is a pair
`(p, u)` of a parameter and a continuation cylinder `u` from `x₀` to `x₁` for the data at `p`. If
the family is regular, its solutions near `(p, u)` form a manifold of dimension `ind(u) + dim P`, so
the rigid solutions are those of index `-dim P`. This file sorts the rigid solutions with `p ∈ C` by
the class `A` of `u` in the period group relative to `κ₀` and `κ₁`, and counts them class by class.
Here `dim P` is `Module.finrank ℝ P`, which is the dimension of `P` when `P` is finite-dimensional,
the case meant here.

If `P` is a point this is the count of `TauCeti.SmoothTwoForm.continuationCylinderCount`, which
gives the continuation map. If `P = ℝ` and `C = [0, 1]`, the family is a homotopy between two
choices of continuation data, and the counts are the coefficients of the candidate for a chain
homotopy between their continuation maps. Such a solution has index `-1`, so there is none if the
data at `p` are regular: the rigid solutions occur at the parameters where the data fail to be
regular.

* If the class `A` contains a rigid solution, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁) + dim P` for
  the gradings `μ`.
* Recapping the orbits by classes `B₀` and `B₁` shifts the class, as for a single choice of data:
  the count in the class `A` becomes the count in the class `A + B₁ - B₀` for the original caps.
* If the one-periodic orbits of `H₀` and `H₁` are nondegenerate and `C` is compact, only finitely
  many classes of area less than a given `L` have a nonzero count, also if the areas of the
  spherical classes are dense in `ℝ`.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of solutions only
when there are finitely many. This finiteness, for regular families, is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidContinuationCylinderFamilySpace`: the rigid solutions of class `A` of a family.
* `continuationCylinderFamilyCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderFamilySpace`: the grading of the left
  end.
* `rigidContinuationCylinderFamilySpace_vadd_vadd` and `continuationCylinderFamilyCount_vadd_vadd`:
  the recapping laws.
* `continuationCylinderFamilyCount_union`: the count is additive in the parameter set, for finite
  sets of rigid solutions and if there is none over the overlap.
* `continuationCylinderFamilyCount_singleton`: over a point this is the count for one choice of
  data.
* `rigidContinuationCylinderFamilySpace_eq_empty_of_index_nonneg`: there are no rigid solutions over
  a space of positive dimension if no continuation cylinder has negative index.
* `finite_setOf_continuationCylinderFamilyCount_ne_zero_and_area_lt`: finitely many classes with a
  nonzero count below every area level.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients.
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
  {H₀ H₁ : ℝ → M → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (H : P → ℝ × ℝ → M → ℝ)
  (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (A : SphericalPeriodGroup a c)

/-- The **space of rigid solutions of class `A` of a family of continuation data**: the pairs
`(p, u)` of a parameter `p ∈ C` and a continuation cylinder `u` from `x₀` to `x₁` for the data
`H_p`, `J_p`, of index `-dim P`, and of class `A` relative to the cap classes `κ₀` and `κ₁` of the
orbits. The space `P` of parameters is meant to be finite-dimensional. -/
def rigidContinuationCylinderFamilySpace : Set (P × C(ℝ × ℝ, M)) :=
  {r | r.1 ∈ C ∧ ∃ hu : IsFiniteEnergyContinuationCylinder σ (H r.1) (J r.1) x₀.val x₁.val r.2,
    hu.index hσ hc hH₀ hH₁ κ₀ κ₁ + Module.finrank ℝ P = 0 ∧ hu.cylinderClass κ₀ κ₁ = A}

/-- The **number of rigid solutions of class `A` of a family of continuation data** over the
parameter set `C`, from `x₀` to `x₁`, relative to the cap classes `κ₀` and `κ₁` of the orbits. It is
`0` if there are infinitely many. -/
noncomputable def continuationCylinderFamilyCount : ℕ :=
  (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.continuationCylinderFamilyCount`. -/
theorem continuationCylinderFamilyCount_def :
    continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C κ₀ κ₁ A =
      (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A).ncard :=
  (rfl)

variable {hσ hc hH₀ hH₁ H J C κ₀ κ₁ A}

@[simp]
theorem mem_rigidContinuationCylinderFamilySpace {r : P × C(ℝ × ℝ, M)} :
    r ∈ rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A ↔ r.1 ∈ C ∧
      ∃ hu : IsFiniteEnergyContinuationCylinder σ (H r.1) (J r.1) x₀.val x₁.val r.2,
        hu.index hσ hc hH₀ hH₁ κ₀ κ₁ + Module.finrank ℝ P = 0 ∧ hu.cylinderClass κ₀ κ₁ = A :=
  Iff.rfl

variable (hσ hc hH₀ hH₁ H J C κ₀ κ₁) in
/-- The spaces of rigid solutions of a family of different classes are disjoint. -/
theorem pairwise_disjoint_rigidContinuationCylinderFamilySpace :
    Pairwise (Disjoint on rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁) :=
  fun _ _ hA ↦ disjoint_left.2 fun _ ⟨_, _, _, h⟩ ⟨_, _, _, h'⟩ ↦ hA (h.symm.trans h')

variable (hσ hc hH₀ hH₁ H J C κ₀ κ₁) in
/-- The spaces of rigid solutions of the different classes make up the set of all solutions of the
family of index `-dim P`. -/
theorem iUnion_rigidContinuationCylinderFamilySpace :
    ⋃ A, rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A =
      {r : P × C(ℝ × ℝ, M) | r.1 ∈ C ∧
        ∃ hu : IsFiniteEnergyContinuationCylinder σ (H r.1) (J r.1) x₀.val x₁.val r.2,
          hu.index hσ hc hH₀ hH₁ κ₀ κ₁ + Module.finrank ℝ P = 0} := by
  ext r
  simp only [mem_iUnion, mem_rigidContinuationCylinderFamilySpace, mem_ofPred_eq]
  exact ⟨fun ⟨_, hr, hu, h₀, _⟩ ↦ ⟨hr, hu, h₀⟩, fun ⟨hr, hu, h₀⟩ ↦ ⟨_, hr, hu, h₀, rfl⟩⟩

/-- **The grading of the left end of a rigid solution of a family.** If the class `A` contains a
rigid solution, then `μ(x₀, κ₀) = 2 c₁(A) + μ(x₁, κ₁) + dim P`. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderFamilySpace
    (h : (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hH₀ ⟨x₀, κ₀⟩ =
      2 * PeriodGroup.chern _ _ A + CappedOrbit.hamiltonianGrading hσ hc hH₁ ⟨x₁, κ₁⟩ +
        Module.finrank ℝ P := by
  obtain ⟨_, _, hu, h₀, rfl⟩ := h
  rw [IsFiniteEnergyContinuationCylinder.index_def] at h₀
  linarith

/-- A class with a nonzero count contains a rigid solution of the family. -/
theorem nonempty_rigidContinuationCylinderFamilySpace_of_continuationCylinderFamilyCount_ne_zero
    (h : continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C κ₀ κ₁ A ≠ 0) :
    (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A).Nonempty :=
  nonempty_of_ncard_ne_zero h

/-- **No rigid solutions for data without cylinders of negative index.** If the space `P` of
parameters has positive dimension and, for every `p ∈ C`, all continuation cylinders from `x₀` to
`x₁` for the data at `p` have nonnegative index, as for regular data, then the family has no rigid
solutions. In particular a constant family of regular data has none. -/
theorem rigidContinuationCylinderFamilySpace_eq_empty_of_index_nonneg
    (hP : 0 < Module.finrank ℝ P)
    (h : ∀ p ∈ C, ∀ (u : ℝ × ℝ → M)
      (hu : IsFiniteEnergyContinuationCylinder σ (H p) (J p) x₀.val x₁.val u),
        0 ≤ hu.index hσ hc hH₀ hH₁ κ₀ κ₁) :
    rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A = ∅ :=
  eq_empty_of_forall_notMem fun r ⟨hr, hu, h₀, _⟩ ↦ by
    have := h r.1 hr r.2 hu
    lia

section Parameters

/-! ### Dependence on the parameter set -/

/-- The rigid solutions over a smaller set of parameters are rigid solutions. -/
theorem rigidContinuationCylinderFamilySpace_mono {C' : Set P} (h : C ⊆ C') :
    rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A ⊆
      rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C' κ₀ κ₁ A :=
  fun _ hr ↦ ⟨h hr.1, hr.2⟩

variable (hσ hc hH₀ hH₁ H J κ₀ κ₁ A)

/-- The rigid solutions over a union of parameter sets. -/
theorem rigidContinuationCylinderFamilySpace_union (C C' : Set P) :
    rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J (C ∪ C') κ₀ κ₁ A =
      rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A ∪
        rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C' κ₀ κ₁ A :=
  ext fun _ ↦ or_and_right

/-- There are no solutions over the empty set of parameters. -/
@[simp]
theorem rigidContinuationCylinderFamilySpace_empty :
    rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J ∅ κ₀ κ₁ A = ∅ :=
  eq_empty_of_forall_notMem fun _ hr ↦ hr.1

/-- The count over the empty set of parameters is zero. -/
@[simp]
theorem continuationCylinderFamilyCount_empty :
    continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J ∅ κ₀ κ₁ A = 0 := by
  rw [continuationCylinderFamilyCount_def, rigidContinuationCylinderFamilySpace_empty, ncard_empty]

variable {hσ hc hH₀ hH₁ H J κ₀ κ₁ A} in
/-- **The count of rigid solutions is additive in the parameter set**, if there are finitely many
rigid solutions over each of the two parameter sets. The parameter sets may overlap, as two
consecutive intervals do, if there is no rigid solution over the overlap. -/
theorem continuationCylinderFamilyCount_union {C C' : Set P}
    (hd : rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J (C ∩ C') κ₀ κ₁ A = ∅)
    (hC : (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ A).Finite)
    (hC' : (rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C' κ₀ κ₁ A).Finite) :
    continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J (C ∪ C') κ₀ κ₁ A =
      continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C κ₀ κ₁ A +
        continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C' κ₀ κ₁ A := by
  rw [continuationCylinderFamilyCount_def, rigidContinuationCylinderFamilySpace_union,
    ncard_union_eq _ hC hC', continuationCylinderFamilyCount_def,
    continuationCylinderFamilyCount_def]
  exact disjoint_left.2 fun r hr hr' ↦
    eq_empty_iff_forall_notMem.1 hd r ⟨⟨hr.1, hr'.1⟩, hr.2⟩

/-- **Families over a point.** If `P` is zero-dimensional, the rigid solutions of a family over the
point `p` are the rigid continuation cylinders of the data at `p`. -/
theorem rigidContinuationCylinderFamilySpace_singleton (hP : Module.finrank ℝ P = 0) (p : P) :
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

/-- **The count of a family over a point** is the count for the data at this point. -/
theorem continuationCylinderFamilyCount_singleton (hP : Module.finrank ℝ P = 0) (p : P) :
    continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J {p} κ₀ κ₁ A =
      continuationCylinderCount hσ hc hH₀ hH₁ (H p) (J p) κ₀ κ₁ A := by
  rw [continuationCylinderFamilyCount_def, rigidContinuationCylinderFamilySpace_singleton _ _ _ _ _
    _ _ _ _ hP, ncard_image_of_injective _ (Prod.mk_right_injective p),
    continuationCylinderCount_def]

end Parameters

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH₀ hH₁ H J C κ₀ κ₁ A)

/-- **The recapping law of the rigid spaces of a family.** The rigid solutions of class `A` relative
to the cap classes `B₀ + κ₀` and `B₁ + κ₁` are those of class `A + B₁ - B₀` relative to `κ₀` and
`κ₁`. -/
@[simp]
theorem rigidContinuationCylinderFamilySpace_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      rigidContinuationCylinderFamilySpace hσ hc hH₀ hH₁ H J C κ₀ κ₁ (A + B₁ - B₀) := by
  ext r
  refine and_congr_right fun _ ↦ exists_congr fun hu ↦ ?_
  rw [hu.index_eq_index hσ hc hH₀ hH₁ _ κ₀ _ κ₁, hu.cylinderClass_vadd_vadd, sub_eq_iff_eq_add,
    eq_sub_iff_add_eq]

/-- **The recapping law of the counts of a family.** The count in the class `A` relative to the cap
classes `B₀ + κ₀` and `B₁ + κ₁` is the count in the class `A + B₁ - B₀` relative to `κ₀` and
`κ₁`. -/
@[simp]
theorem continuationCylinderFamilyCount_vadd_vadd (B₀ B₁ : SphericalPeriodGroup a c) :
    continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) A =
      continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C κ₀ κ₁ (A + B₁ - B₀) := by
  rw [continuationCylinderFamilyCount_def, continuationCylinderFamilyCount_def,
    rigidContinuationCylinderFamilySpace_vadd_vadd]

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
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {C : Set P}
  {H : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}

/-- **Finitely many classes below every area level have a nonzero count, for a compact family.** Let
`σ` be a symplectic form on a closed manifold `M`, and `a` its integral on spherical classes. For a
family of continuation data over a compact set `C`, between Hamiltonians `H₀` and `H₁` with
nondegenerate one-periodic orbits, for contractible orbits `x₀`, `x₁` with cap classes `κ₀`, `κ₁`
and for every `L`, only finitely many classes of area less than `L` have a nonzero count of rigid
solutions over `C`. -/
theorem finite_setOf_continuationCylinderFamilyCount_ne_zero_and_area_lt
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))
    (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
    (hD : IsContinuationDataFamily hσ.isNondegenerate H₀ H₁ J₀ J₁ C H J) (hC : IsCompact C)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (L : ℝ) :
    {A | continuationCylinderFamilyCount hσ hc hH₀ hH₁ H J C κ₀ κ₁ A ≠ 0 ∧
      PeriodGroup.area _ _ A < L}.Finite := by
  refine (finite_setOf_exists_continuationCylinderClass_eq_and_area_lt hnd₀ hnd₁ hσ ha hD hC κ₀ κ₁
    L).subset fun A ⟨hA, hL⟩ ↦ ⟨?_, hL⟩
  obtain ⟨r, hr, hu, -, huA⟩ :=
    nonempty_rigidContinuationCylinderFamilySpace_of_continuationCylinderFamilyCount_ne_zero hA
  exact ⟨r.1, hr, r.2, hu, huA⟩

end Finite

end TauCeti.SmoothTwoForm
