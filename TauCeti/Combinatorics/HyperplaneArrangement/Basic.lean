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
  `TauCeti.Arrangement.flat`; the direction of a nonempty flat is the common kernel of its
  normals (`TauCeti.Arrangement.vectorSpan_flat`).
* `TauCeti.Arrangement.delete`: the deletion of one hyperplane.
* `TauCeti.Arrangement.map`: the base change along a ring homomorphism that keeps the normals
  nonzero.
* `TauCeti.Arrangement.complement`: the set of points on no hyperplane.
* `TauCeti.Arrangement.IntersectionPoset`: the intersection poset, with its least element
  `TauCeti.Arrangement.IntersectionPoset.space`, which is `⊥` for its `OrderBot` instance.
* `TauCeti.Arrangement.IntersectionPoset.orderIsoOfFlat`: the order isomorphism between the
  intersection posets of two arrangements whose flats are nonempty for the same sets of indices and
  lie in the hyperplanes with the same indices.
* `TauCeti.Arrangement.IsCentral`: all the hyperplanes have a common point.
* `TauCeti.Arrangement.charPoly`: the characteristic polynomial.
* `TauCeti.Arrangement.mem_vectorSpan_flat_iff`: the direction of a nonempty flat is the common
  kernel of the normals that cut it out.
* `TauCeti.Arrangement.flat_eq_mk'`: a nonempty flat is the affine subspace through any of its
  points with direction `vectorSpan`.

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

/-! ### Base change -/

section Map

variable {R S T ι d : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- The base change of an arrangement along a ring homomorphism `f`: the arrangement with the images
of the equations, provided that the images of the normals are nonzero. -/
def map (f : R →+* S) (A : Arrangement R ι d) (h : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) :
    Arrangement S ι d where
  normal i k := f (A.normal i k)
  offset i := f (A.offset i)
  normal_ne_zero := h

@[simp]
theorem map_normal (f : R →+* S) (A : Arrangement R ι d)
    (h : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) (i : ι) : (A.map f h).normal i = f ∘ A.normal i :=
  (rfl)

@[simp]
theorem map_offset (f : R →+* S) (A : Arrangement R ι d)
    (h : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) (i : ι) : (A.map f h).offset i = f (A.offset i) :=
  (rfl)

/-- Base change along the identity does nothing. -/
@[simp]
protected theorem map_id (A : Arrangement R ι d) : A.map (RingHom.id R) A.normal_ne_zero = A := by
  ext <;> simp

/-- Base change along `f` and then along `g` is base change along `g.comp f`. -/
@[simp]
protected theorem map_map (f : R →+* S) (g : S →+* T) (A : Arrangement R ι d)
    (hf : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0)
    (hg : ∀ i, (fun k ↦ g ((A.map f hf).normal i k)) ≠ 0) :
    (A.map f hf).map g hg = A.map (g.comp f) (by simpa using hg) := by
  ext <;> simp

/-- Base change commutes with deletion.

This is not a `simp` lemma: `simp` would rewrite the deletion first, and then
`TauCeti.Arrangement.hyperplane_delete` and `TauCeti.Arrangement.flat_delete` would not apply. -/
theorem delete_map (f : R →+* S) (A : Arrangement R ι d)
    (h : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) (i₀ : ι) :
    (A.map f h).delete i₀ = (A.delete i₀).map f fun i ↦ by simpa using h i := by
  ext <;> simp

/-- An injective ring homomorphism keeps the normals of an arrangement nonzero. -/
theorem map_ne_zero_of_injective {f : R →+* S} (hf : Function.Injective f) (A : Arrangement R ι d)
    (i : ι) : (fun k ↦ f (A.normal i k)) ≠ 0 :=
  (Function.comp_ne_zero_iff _ hf (map_zero f)).2 (A.normal_ne_zero i)

end Map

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

/-- Every element of the intersection poset is the flat of a finite set of indices with a common
point, as an element of the intersection poset. -/
theorem exists_ofFlat_eq (X : A.IntersectionPoset) :
    ∃ (B : Finset ι) (hB : (A.flat B).Nonempty), ofFlat A B hB = X := by
  obtain ⟨B, hB⟩ := exists_flat_eq X
  exact ⟨B, hB ▸ nonempty X, ext (by simpa using hB)⟩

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

/-! ### Comparing the flats of two arrangements index by index -/

section Transport

variable {K' d' : Type*} [Semiring K'] [Fintype d'] {A' : Arrangement K' ι d'}

/-- The flat of `A'` with the same indices as a flat of `A`. -/
private noncomputable def transport
    (hne : ∀ B : Finset ι, (A.flat B).Nonempty ↔ (A'.flat B).Nonempty) (X : A.IntersectionPoset) :
    A'.IntersectionPoset :=
  ofFlat A' (exists_ofFlat_eq X).choose ((hne _).1 (exists_ofFlat_eq X).choose_spec.choose)

private theorem ofFlat_le_ofFlat_iff
    (hsub : ∀ (B : Finset ι) (i : ι), (A.flat B).Nonempty →
      (A.flat B ⊆ A.hyperplane i ↔ A'.flat B ⊆ A'.hyperplane i))
    {B C : Finset ι} (hB : (A.flat B).Nonempty) (hC : (A.flat C).Nonempty)
    (hB' : (A'.flat B).Nonempty) (hC' : (A'.flat C).Nonempty) :
    ofFlat A' B hB' ≤ ofFlat A' C hC' ↔ ofFlat A B hB ≤ ofFlat A C hC := by
  rw [ofFlat_le_ofFlat, ofFlat_le_ofFlat, subset_flat_iff, subset_flat_iff]
  exact forall₂_congr fun i _ ↦ (hsub C i hC).symm

private theorem transport_ofFlat
    (hne : ∀ B : Finset ι, (A.flat B).Nonempty ↔ (A'.flat B).Nonempty)
    (hsub : ∀ (B : Finset ι) (i : ι), (A.flat B).Nonempty →
      (A.flat B ⊆ A.hyperplane i ↔ A'.flat B ⊆ A'.hyperplane i))
    {B : Finset ι} (hB : (A.flat B).Nonempty) :
    transport hne (ofFlat A B hB) = ofFlat A' B ((hne B).1 hB) := by
  have h := (exists_ofFlat_eq (ofFlat A B hB)).choose_spec
  exact le_antisymm ((ofFlat_le_ofFlat_iff hsub h.choose hB _ _).2 h.choose_spec.le)
    ((ofFlat_le_ofFlat_iff hsub hB h.choose _ _).2 h.choose_spec.ge)

/-- Two arrangements with the same index type have isomorphic intersection posets if their flats
are nonempty for the same finite sets of indices and, when nonempty, lie in the hyperplanes with the
same indices. The isomorphism sends the flat of `B` to the flat of `B`
(`TauCeti.Arrangement.IntersectionPoset.orderIsoOfFlat_ofFlat`). -/
noncomputable def orderIsoOfFlat
    (hne : ∀ B : Finset ι, (A.flat B).Nonempty ↔ (A'.flat B).Nonempty)
    (hsub : ∀ (B : Finset ι) (i : ι), (A.flat B).Nonempty →
      (A.flat B ⊆ A.hyperplane i ↔ A'.flat B ⊆ A'.hyperplane i)) :
    A.IntersectionPoset ≃o A'.IntersectionPoset :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (transport hne) fun X Y ↦ by
      obtain ⟨B, hB, rfl⟩ := exists_ofFlat_eq X
      obtain ⟨C, hC, rfl⟩ := exists_ofFlat_eq Y
      rw [transport_ofFlat hne hsub, transport_ofFlat hne hsub, ofFlat_le_ofFlat_iff hsub])
    fun Y ↦ by
      obtain ⟨B, hB, rfl⟩ := exists_ofFlat_eq Y
      exact ⟨ofFlat A B ((hne B).2 hB), transport_ofFlat hne hsub _⟩

/-- The isomorphism `TauCeti.Arrangement.IntersectionPoset.orderIsoOfFlat` sends the flat of `B` to
the flat of `B`. -/
@[simp]
theorem orderIsoOfFlat_ofFlat
    (hne : ∀ B : Finset ι, (A.flat B).Nonempty ↔ (A'.flat B).Nonempty)
    (hsub : ∀ (B : Finset ι) (i : ι), (A.flat B).Nonempty →
      (A.flat B ⊆ A.hyperplane i ↔ A'.flat B ⊆ A'.hyperplane i))
    {B : Finset ι} (hB : (A.flat B).Nonempty) :
    orderIsoOfFlat hne hsub (ofFlat A B hB) = ofFlat A' B ((hne B).1 hB) :=
  transport_ofFlat hne hsub hB

/-- The inverse of `TauCeti.Arrangement.IntersectionPoset.orderIsoOfFlat` sends the flat of `B` to
the flat of `B`. -/
@[simp]
theorem orderIsoOfFlat_symm_ofFlat
    (hne : ∀ B : Finset ι, (A.flat B).Nonempty ↔ (A'.flat B).Nonempty)
    (hsub : ∀ (B : Finset ι) (i : ι), (A.flat B).Nonempty →
      (A.flat B ⊆ A.hyperplane i ↔ A'.flat B ⊆ A'.hyperplane i))
    {B : Finset ι} (hB : (A'.flat B).Nonempty) :
    (orderIsoOfFlat hne hsub).symm (ofFlat A' B hB) = ofFlat A B ((hne B).2 hB) := by
  rw [OrderIso.symm_apply_eq, orderIsoOfFlat_ofFlat]

end Transport

end IntersectionPoset

instance [Finite ι] : Finite A.IntersectionPoset :=
  have := Fintype.ofFinite ι
  (Set.finite_range _).to_subtype

noncomputable instance [Finite ι] : Fintype A.IntersectionPoset :=
  Fintype.ofFinite _

noncomputable instance [Finite ι] : LocallyFiniteOrder A.IntersectionPoset := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-! ### Central arrangements -/

/-- An arrangement is *central* when all of its hyperplanes have a common point. -/
def IsCentral (A : Arrangement K ι d) : Prop :=
  ∃ p, ∀ i, p ∈ A.hyperplane i

/-- An arrangement is central exactly when there is a point on all of its hyperplanes. -/
theorem isCentral_iff_exists (A : Arrangement K ι d) : A.IsCentral ↔ ∃ p, ∀ i, p ∈ A.hyperplane i :=
  -- Unfolds the definition of IsCentral.
  Iff.rfl

/-- A finite arrangement is central exactly when the flat of all its indices is nonempty. -/
theorem isCentral_iff_nonempty_flat_univ [Fintype ι] (A : Arrangement K ι d) :
    A.IsCentral ↔ (A.flat univ).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, mem_flat.2 fun i _ ↦ mem_hyperplane.1 (hp i)⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, fun i ↦ mem_hyperplane.2 (mem_flat.1 hp i (mem_univ i))⟩⟩

/-- A common point of the hyperplanes lies in every flat. -/
theorem mem_flat_of_forall_mem_hyperplane (A : Arrangement K ι d) {B : Finset ι} {p : d → K}
    (hp : ∀ i, p ∈ A.hyperplane i) : p ∈ A.flat B :=
  mem_flat.2 fun _ _ ↦ mem_hyperplane.1 (hp _)

/-- Every intersection of hyperplanes of a central arrangement is nonempty. -/
theorem IsCentral.nonempty_flat (hA : A.IsCentral) (B : Finset ι) : (A.flat B).Nonempty :=
  let ⟨_, hp⟩ := hA
  ⟨_, mem_flat_of_forall_mem_hyperplane A hp⟩

/-- A common point of all the hyperplanes lies in every flat. -/
theorem IntersectionPoset.mem_of_forall_mem_hyperplane {p : d → K} (hp : ∀ i, p ∈ A.hyperplane i)
    (X : A.IntersectionPoset) : p ∈ ofDual X.val := by
  obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
  rw [← hB]
  exact mem_flat_of_forall_mem_hyperplane A hp

/-- The intersection of two flats of a central arrangement is nonempty. -/
theorem nonempty_inter_of_isCentral (hA : A.IsCentral) (X Y : A.IntersectionPoset) :
    (ofDual X.val ∩ ofDual Y.val).Nonempty := by
  obtain ⟨p, hp⟩ := (isCentral_iff_exists A).1 hA
  exact ⟨p, IntersectionPoset.mem_of_forall_mem_hyperplane hp X,
    IntersectionPoset.mem_of_forall_mem_hyperplane hp Y⟩

end Semiring

section Ring

variable {K ι d : Type*} [CommRing K] [Fintype d] (A : Arrangement K ι d)

/-- The flat through `x₀` as the affine subspace through `x₀` whose direction is the
intersection of the kernels of the normals indexed by `B`. -/
private theorem flat_eq_mk'_iInf_ker {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B) :
    A.flat B = (AffineSubspace.mk' x₀
      (⨅ i ∈ B, LinearMap.ker (dotProductBilin K K (A.normal i))) : Set (d → K)) := by
  have hW (w : d → K) : w ∈ (⨅ i ∈ B, LinearMap.ker (dotProductBilin K K (A.normal i))) ↔
      ∀ i ∈ B, A.normal i ⬝ᵥ w = 0 := by
    simp [Submodule.mem_iInf]
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hW, mem_flat, dotProduct_sub]
  refine forall₂_congr fun i hi ↦ ?_
  rw [mem_flat.1 hx₀ i hi, sub_eq_zero]

/-- Over a commutative ring `K`, if the flat `A.flat B` contains a point `x₀`, then it is the
affine subspace through `x₀` whose direction is `vectorSpan K (A.flat B)`. -/
theorem flat_eq_mk' {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B) :
    A.flat B = (AffineSubspace.mk' x₀ (vectorSpan K (A.flat B)) : Set (d → K)) := by
  rw [A.flat_eq_mk'_iInf_ker hx₀, ← AffineSubspace.direction_eq_vectorSpan,
    AffineSubspace.direction_mk']

/-- Over a commutative ring `K`, let `A.flat B` be the common intersection of the hyperplanes of
`A` indexed by the finite set `B`. If this flat contains a point `x₀`, a vector `v` lies in its
direction `vectorSpan K (A.flat B)` exactly when `A.normal i ⬝ᵥ v = 0` for every `i ∈ B`. -/
theorem mem_vectorSpan_flat_iff {B : Finset ι} {x₀ : d → K} (hx₀ : x₀ ∈ A.flat B) {v : d → K} :
    v ∈ vectorSpan K (A.flat B) ↔ ∀ i ∈ B, A.normal i ⬝ᵥ v = 0 := by
  rw [A.flat_eq_mk'_iInf_ker hx₀, ← AffineSubspace.direction_eq_vectorSpan,
    AffineSubspace.direction_mk']
  simp [Submodule.mem_iInf]

/-- The direction of a nonempty flat is the common kernel of the normals of its hyperplanes. -/
theorem vectorSpan_flat {B : Finset ι} (hB : (A.flat B).Nonempty) :
    vectorSpan K (A.flat B) = ⨅ i ∈ B, LinearMap.ker (dotProductBilin K K (A.normal i)) := by
  obtain ⟨x₀, hx₀⟩ := hB
  rw [A.flat_eq_mk'_iInf_ker hx₀, ← AffineSubspace.direction_eq_vectorSpan,
    AffineSubspace.direction_mk']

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

/-! ### Hyperplanes are nonempty -/

omit [Finite ι] in
/-- Over a field, every hyperplane of an arrangement is nonempty. -/
theorem hyperplane_nonempty (A : Arrangement K ι d) (i : ι) : (A.hyperplane i).Nonempty := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (A.normal_ne_zero i)
  refine ⟨Pi.single j (A.offset i / A.normal i j), ?_⟩
  simp [dotProduct_single, mul_div_cancel₀ (A.offset i) hj]

variable {A} in
omit [Finite ι] in
/-- The whole space, as an element of the intersection poset, has dimension `Fintype.card d`. -/
theorem finrank_vectorSpan_space :
    Module.finrank K (vectorSpan K (ofDual (IntersectionPoset.space A).val)) = Fintype.card d := by
  rw [IntersectionPoset.val_space, ofDual_toDual,
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top K _ _
      (AffineSubspace.span_univ K _ _),
    finrank_top, Module.finrank_fintype_fun_eq_card]

end Field

end Arrangement

end TauCeti
