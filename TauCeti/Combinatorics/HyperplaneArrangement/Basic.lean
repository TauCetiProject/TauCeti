/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Hyperplane arrangements and their characteristic polynomial

An arrangement `A : TauCeti.Arrangement K ι d` is a family, indexed by `ι`, of affine hyperplanes
`{x | a i ⬝ᵥ x = c i}` in `d → K`, with every normal `a i` nonzero. Repeated hyperplanes are
allowed. The structure asks only for a zero in `K`, so that an arrangement with integer equations is
an `Arrangement ℤ ι d`. Hyperplanes, flats and the intersection poset are defined over any semiring
`K`, as subsets of `d → K` (so for `K = ℤ` they consist of integer points); the characteristic
polynomial is defined over a field.

For a finite set `B` of indices, `A.flat B` is the intersection of the hyperplanes indexed by `B`,
the whole space when `B = ∅`. The intersection poset `A.IntersectionPoset` is the set of nonempty
flats, ordered by reverse inclusion so that the whole space `IntersectionPoset.space A` is its least
element. It is finite when `ι` is, and the characteristic polynomial is
`χ_A(q) = ∑_{X ∈ L(A)} μ(V, X) q^(dim X)`, where `μ` is the Möbius function of the intersection
poset, `V` the whole space and `dim X` the dimension of the direction of `X`.

The deletion `A.delete i₀` of the hyperplane indexed by `i₀` is the arrangement indexed by the
other indices, with the same equations; its flats are flats of `A`
(`TauCeti.Arrangement.flat_delete`).

## Main definitions

* `TauCeti.Arrangement`: a hyperplane arrangement, with `TauCeti.Arrangement.hyperplane` and
  `TauCeti.Arrangement.flat`.
* `TauCeti.Arrangement.delete`: the deletion of one hyperplane.
* `TauCeti.Arrangement.complement`: the set of points on no hyperplane.
* `TauCeti.Arrangement.IntersectionPoset`: the intersection poset, with its least element
  `TauCeti.Arrangement.IntersectionPoset.space`, which is `⊥` for its `OrderBot` instance.
* `TauCeti.Arrangement.charPoly`: the characteristic polynomial.
* `TauCeti.Arrangement.mem_vectorSpan_flat_iff` and
  `TauCeti.Arrangement.flatEquivVectorSpan`: a nonempty flat is a coset of the common kernel of
  the normals that cut it out.

Whitney's formula, which expresses `χ_A` as a sum over sets of indices, is in
`TauCeti.Combinatorics.HyperplaneArrangement.Whitney`. The count of points on no hyperplane over a
finite field is in `TauCeti.Combinatorics.HyperplaneArrangement.FiniteField`.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, §1.1 and Definitions 1.1 and 1.3.
-/

public section

open Finset OrderDual Polynomial

namespace TauCeti

/-- A hyperplane arrangement in `d → K`: the affine hyperplanes `{x | normal i ⬝ᵥ x = offset i}`,
indexed by `ι`, with nonzero normals. The coefficients need only a zero, so that an arrangement with
integer equations is an `Arrangement ℤ ι d`. Hyperplanes, flats and the intersection poset are
defined over any semiring `K`, as subsets of `d → K` (so for `K = ℤ` they consist of integer
points); the characteristic polynomial is defined over a field. -/
@[ext]
structure Arrangement (K ι d : Type*) [Zero K] where
  /-- The normal vector of the `i`-th hyperplane. -/
  normal : ι → d → K
  /-- The right-hand side of the equation of the `i`-th hyperplane. -/
  offset : ι → K
  /-- Every normal vector is nonzero. -/
  normal_ne_zero : ∀ i, normal i ≠ 0

namespace Arrangement

/-- The deletion `A ∖ i₀` of the hyperplane indexed by `i₀`: the arrangement indexed by the other
indices, with the same equations. -/
def delete {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i₀ : ι) :
    Arrangement K {i // i ≠ i₀} d where
  normal i := A.normal i
  offset i := A.offset i
  normal_ne_zero i := A.normal_ne_zero i

section Zero

variable {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i₀ : ι)

@[simp]
theorem delete_normal (i : {i // i ≠ i₀}) : (A.delete i₀).normal i = A.normal i :=
  (rfl)

@[simp]
theorem delete_offset (i : {i // i ≠ i₀}) : (A.delete i₀).offset i = A.offset i :=
  (rfl)

end Zero

section Semiring

variable {K ι d : Type*} [Semiring K] [Fintype d] (A : Arrangement K ι d)

/-- The `i`-th hyperplane `{x | normal i ⬝ᵥ x = offset i}` of the arrangement. -/
def hyperplane (i : ι) : Set (d → K) :=
  {x | A.normal i ⬝ᵥ x = A.offset i}

/-- The flat of a finite set `B` of indices: the intersection of the hyperplanes indexed by `B`,
which is the whole space when `B = ∅`. -/
def flat (B : Finset ι) : Set (d → K) :=
  ⋂ i ∈ B, A.hyperplane i

variable {A}

@[simp]
theorem mem_hyperplane {i : ι} {x : d → K} : x ∈ A.hyperplane i ↔ A.normal i ⬝ᵥ x = A.offset i :=
  Iff.rfl

@[simp]
theorem mem_flat {B : Finset ι} {x : d → K} :
    x ∈ A.flat B ↔ ∀ i ∈ B, A.normal i ⬝ᵥ x = A.offset i := by
  simp [flat]

/-- A set lies in the flat of `B` exactly when it lies in each hyperplane indexed by `B`. -/
theorem subset_flat_iff {s : Set (d → K)} {B : Finset ι} :
    s ⊆ A.flat B ↔ ∀ i ∈ B, s ⊆ A.hyperplane i := by
  simp [flat]

variable (A)

@[simp]
theorem flat_empty : A.flat ∅ = Set.univ := by
  simp [flat]

@[simp]
theorem flat_singleton (i : ι) : A.flat {i} = A.hyperplane i := by
  simp [flat]

theorem flat_union [DecidableEq ι] (B C : Finset ι) : A.flat (B ∪ C) = A.flat B ∩ A.flat C := by
  ext x
  simp [or_imp, forall_and]

theorem flat_insert [DecidableEq ι] (i : ι) (B : Finset ι) :
    A.flat (insert i B) = A.hyperplane i ∩ A.flat B := by
  simp [flat]

/-- Adding a hyperplane that contains the flat of `B` does not change it. -/
theorem flat_insert_of_subset [DecidableEq ι] {i : ι} {B : Finset ι}
    (h : A.flat B ⊆ A.hyperplane i) : A.flat (insert i B) = A.flat B := by
  rw [flat_insert, Set.inter_eq_right.2 h]

/-- Adding hyperplanes shrinks the flat. -/
theorem flat_antitone : Antitone A.flat := fun _ _ h ↦
  subset_flat_iff.2 fun _ hi ↦ Set.biInter_subset_of_mem (h hi)

@[simp]
theorem hyperplane_delete (i₀ : ι) (i : {i // i ≠ i₀}) :
    (A.delete i₀).hyperplane i = A.hyperplane i := by
  ext x
  simp

/-- The flat of a set of indices of the deletion is the flat of the same indices in `A`. -/
@[simp]
theorem flat_delete (i₀ : ι) (B : Finset {i // i ≠ i₀}) :
    (A.delete i₀).flat B = A.flat (B.map (Function.Embedding.subtype _)) := by
  ext x
  simp

/-- A hyperplane with nonzero normal is not the whole space. -/
theorem hyperplane_ne_univ (i : ι) : A.hyperplane i ≠ Set.univ := by
  intro h
  have hx (x : d → K) : A.normal i ⬝ᵥ x = A.offset i := mem_hyperplane.1 (h ▸ Set.mem_univ x)
  have h₀ : A.offset i = 0 := by simpa using (hx 0).symm
  exact A.normal_ne_zero i (dotProduct_eq_zero _ fun x ↦ (hx x).trans h₀)

/-- The complement of the arrangement: the points that lie on none of its hyperplanes. -/
def complement : Set (d → K) :=
  {x | ∀ i, x ∉ A.hyperplane i}

variable {A} in
@[simp]
theorem mem_complement {x : d → K} : x ∈ A.complement ↔ ∀ i, A.normal i ⬝ᵥ x ≠ A.offset i :=
  Iff.rfl

/-- The complement of the arrangement is the complement of the union of its hyperplanes. -/
theorem complement_eq_compl_iUnion : A.complement = (⋃ i, A.hyperplane i)ᶜ := by
  ext x
  simp

/-- The complement of `A` consists of the points of the complement of the deletion `A ∖ i₀` that do
not lie on the hyperplane indexed by `i₀`. -/
theorem complement_eq_complement_delete_inter (i₀ : ι) :
    A.complement = (A.delete i₀).complement ∩ (A.hyperplane i₀)ᶜ := by
  ext x
  simp only [mem_complement, delete_normal, delete_offset, Subtype.forall, Set.mem_inter_iff,
    Set.mem_compl_iff, mem_hyperplane]
  exact ⟨fun h ↦ ⟨fun i _ ↦ h i, h i₀⟩, fun h i ↦ by
    by_cases hi : i = i₀
    · exact hi ▸ h.2
    · exact h.1 i hi⟩

/-- The intersection poset `L(A)`: the nonempty flats of `A`, ordered by reverse inclusion, so that
the whole space is its least element. -/
def IntersectionPoset : Set (Set (d → K))ᵒᵈ :=
  Set.range fun B : {B : Finset ι // (A.flat B).Nonempty} ↦ toDual (A.flat B.val)

variable {A}

@[simp]
theorem mem_intersectionPoset_iff {X : (Set (d → K))ᵒᵈ} :
    X ∈ A.IntersectionPoset ↔ ∃ B : Finset ι, (A.flat B).Nonempty ∧ toDual (A.flat B) = X := by
  simp [IntersectionPoset]

theorem toDual_flat_mem_intersectionPoset {B : Finset ι} (hB : (A.flat B).Nonempty) :
    toDual (A.flat B) ∈ A.IntersectionPoset :=
  mem_intersectionPoset_iff.2 ⟨B, hB, rfl⟩

namespace IntersectionPoset

variable (A) in
/-- The flat of a finite set `B` of indices with a common point, as an element of the intersection
poset. -/
def ofFlat (B : Finset ι) (hB : (A.flat B).Nonempty) : A.IntersectionPoset :=
  ⟨toDual (A.flat B), toDual_flat_mem_intersectionPoset hB⟩

@[simp]
theorem val_ofFlat {B : Finset ι} (hB : (A.flat B).Nonempty) :
    (ofFlat A B hB).val = toDual (A.flat B) := by
  simp [ofFlat]

/-- Two elements of the intersection poset are equal when they are the same set. -/
@[ext]
theorem ext {X Y : A.IntersectionPoset} (h : ofDual X.val = ofDual Y.val) : X = Y :=
  Subtype.ext h

/-- Every element of the intersection poset is a flat. -/
theorem exists_flat_eq (X : A.IntersectionPoset) : ∃ B : Finset ι, A.flat B = ofDual X.val := by
  obtain ⟨B, -, hB⟩ := mem_intersectionPoset_iff.1 X.property
  exact ⟨B, congrArg ofDual hB⟩

/-- Every element of the intersection poset is nonempty. -/
theorem nonempty (X : A.IntersectionPoset) : (ofDual X.val).Nonempty := by
  obtain ⟨B, hB, hX⟩ := mem_intersectionPoset_iff.1 X.property
  exact hX ▸ hB

/-- The order of the intersection poset is reverse inclusion.

This is not a `simp` lemma: `simp` would turn the right-hand side back into `X ≤ Y` by
`OrderDual.ofDual_le_ofDual` and `Subtype.coe_le_coe`, and loop. -/
theorem le_iff {X Y : A.IntersectionPoset} : X ≤ Y ↔ ofDual Y.val ⊆ ofDual X.val :=
  Iff.rfl

/-- One flat is below another in the intersection poset when it contains it. -/
@[simp]
theorem ofFlat_le_ofFlat {B C : Finset ι} (hB : (A.flat B).Nonempty) (hC : (A.flat C).Nonempty) :
    ofFlat A B hB ≤ ofFlat A C hC ↔ A.flat C ⊆ A.flat B := by
  simp [le_iff]

variable (A) in
/-- The whole space, the flat of the empty set of indices, as an element of the intersection
poset. -/
def space : A.IntersectionPoset :=
  ofFlat A ∅ (by simp)

@[simp]
theorem val_space : (space A).val = toDual Set.univ := by
  simp [space]

/-- The whole space is the least element of the intersection poset. -/
@[simp]
theorem space_le (X : A.IntersectionPoset) : space A ≤ X :=
  le_iff.2 (by simp)

/-- The whole space is the bottom element of the intersection poset. -/
instance : OrderBot A.IntersectionPoset where
  bot := space A
  bot_le := space_le

@[simp]
theorem bot_eq_space : (⊥ : A.IntersectionPoset) = space A :=
  rfl

end IntersectionPoset

instance [Finite ι] : Finite A.IntersectionPoset :=
  have := Fintype.ofFinite ι
  (Set.finite_range _).to_subtype

noncomputable instance [Finite ι] : Fintype A.IntersectionPoset :=
  Fintype.ofFinite _

noncomputable instance [Finite ι] : LocallyFiniteOrder A.IntersectionPoset := by
  classical
  exact Fintype.toLocallyFiniteOrder

end Semiring

section Ring

variable {K ι d : Type*} [CommRing K] [Fintype d] (A : Arrangement K ι d)

/-- Over a commutative ring `K`, let `A.flat B` be the common intersection of the hyperplanes of
`A` indexed by the finite set `B`. If this flat contains a point `x₀`, a vector `v` lies in its
direction `vectorSpan K (A.flat B)` exactly when `A.normal i ⬝ᵥ v = 0` for every `i ∈ B`. -/
theorem mem_vectorSpan_flat_iff {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B) {v : d → K} :
    v ∈ vectorSpan K (A.flat B) ↔ ∀ i ∈ B, A.normal i ⬝ᵥ v = 0 := by
  constructor
  · intro hv
    rw [vectorSpan_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦ ∀ i ∈ B, A.normal i ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, y, hy, rfl⟩ i hi
      -- `span_induction` leaves the difference as the unapplied function `(-ᵥ)`, so `vsub_eq_sub`
      -- does not match until the application is reduced.
      change A.normal i ⬝ᵥ (x - y) = 0
      rw [dotProduct_sub, mem_flat.1 hx i hi, mem_flat.1 hy i hi, sub_self]
    · intro i _
      simp
    · intro x y _ _ hx hy i hi
      simp [dotProduct_add, hx i hi, hy i hi]
    · intro a x _ hx i hi
      simp [dotProduct_smul, hx i hi]
  · intro hv
    have hx : x₀ + v ∈ A.flat B := mem_flat.2 fun i hi ↦ by
      rw [dotProduct_add, mem_flat.1 hx₀ i hi, hv i hi, add_zero]
    rw [show v = (x₀ + v) - x₀ by simp, ← vsub_eq_sub]
    exact vsub_mem_vectorSpan K hx hx₀

/-- Over a commutative ring, translation by a point `x₀` of the flat `A.flat B`, the intersection
of the hyperplanes of `A` indexed by `B`, identifies that flat with its direction
`vectorSpan K (A.flat B)`. It sends `x` to `x - x₀`, and its inverse sends `v` to `x₀ + v`. -/
def flatEquivVectorSpan {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B) :
    A.flat B ≃ vectorSpan K (A.flat B) where
  toFun x := ⟨x.val - x₀, (mem_vectorSpan_flat_iff A hx₀).2 fun i hi ↦ by
    rw [dotProduct_sub, mem_flat.1 x.property i hi, mem_flat.1 hx₀ i hi, sub_self]⟩
  invFun v := ⟨x₀ + v.val, mem_flat.2 fun i hi ↦ by
    rw [dotProduct_add, mem_flat.1 hx₀ i hi, (mem_vectorSpan_flat_iff A hx₀).1 v.property i hi,
      add_zero]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)

/-- The forward map of `flatEquivVectorSpan A hx₀` subtracts the chosen point `x₀` of the flat
`A.flat B` from a point `x` of that flat. -/
@[simp]
theorem flatEquivVectorSpan_apply {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B)
    (x : A.flat B) : (flatEquivVectorSpan A hx₀ x : d → K) = x.val - x₀ :=
  -- The forward map is defined to subtract `x₀`.
  (rfl)

/-- The inverse map of `flatEquivVectorSpan A hx₀` adds the chosen point `x₀` of the flat
`A.flat B` to a vector `v` in the direction of that flat. -/
@[simp]
theorem flatEquivVectorSpan_symm_apply {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B)
    (v : vectorSpan K (A.flat B)) :
    ((flatEquivVectorSpan A hx₀).symm v : d → K) = x₀ + v.val :=
  -- The inverse map is defined to add `x₀`.
  (rfl)

end Ring

section Field

variable {K ι d : Type*} [Field K] [Finite ι] [Fintype d] (A : Arrangement K ι d)

open Classical in
/-- The characteristic polynomial `χ_A(q) = ∑_{X ∈ L(A)} μ(V, X) q^(dim X)` of an arrangement, where
`μ` is the Möbius function of the intersection poset, `V` the whole space and `dim X` the
dimension of the direction of `X`. -/
noncomputable def charPoly : ℤ[X] :=
  ∑ X : A.IntersectionPoset, C (IncidenceAlgebra.mu ℤ (IntersectionPoset.space A) X) *
    Polynomial.X ^ Module.finrank K (vectorSpan K (ofDual X.val))

theorem charPoly_def [DecidableEq A.IntersectionPoset] :
    A.charPoly = ∑ X : A.IntersectionPoset,
      C (IncidenceAlgebra.mu ℤ (IntersectionPoset.space A) X) *
        Polynomial.X ^ Module.finrank K (vectorSpan K (ofDual X.val)) := by
  unfold charPoly
  congr!

end Field

end Arrangement

end TauCeti
