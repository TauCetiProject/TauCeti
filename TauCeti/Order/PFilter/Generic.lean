/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.PFilter
public import Mathlib.Order.UpperLower.Closure

/-!
# Generic filters and the Rasiowa–Sikorski lemma

Let `P` be a preorder, thought of as a preorder of forcing conditions in which smaller conditions
are stronger. A filter `G` of `P` (an `Order.PFilter`) is *generic* for a family `𝒟` of sets of
conditions, the *tests*, when it meets every member of `𝒟` (`Order.PFilter.IsGeneric`). Density
of the tests is not part of the definition: it is a hypothesis of the theorems constructing
generic filters. In forcing over a model `M`, `𝒟` is the family of dense sets coded in `M`; in
logic and computability, it is a countable family of requirements.

Since a filter is closed upwards, it meets a set exactly when it meets the downward closure of that
set, and once it meets a lower set it meets it below each of its own members. Genericity is
antitone in the family of tests and monotone in the filter, and it transfers to any family of
tests each of which is refined, up to downward closure, by one of the original tests.

The main theorem is the **Rasiowa–Sikorski lemma** through a prescribed condition: for countably
many tests, each dense below a condition `p`, some filter containing `p` meets all of them
(`Order.PFilter.exists_mem_isGeneric_range` for an indexed family,
`Order.PFilter.exists_mem_isGeneric` for a countable set of tests). It is Mathlib's construction
`Order.idealOfCofinals` of an ideal meeting countably many cofinal sets, run in the order dual.
Density below `p`, rather than everywhere, is enough: each test is first replaced by the set of
conditions all of whose strengthenings below `p` lie below a member of the test, which is dense
everywhere.

## Main declarations

* `Order.PFilter.exists_mem_lowerClosure_iff`: a filter meets a set exactly when it meets its
  downward closure.
* `Order.PFilter.exists_mem_le_of_isLowerSet`: meeting a lower set localizes below every member of
  the filter.
* `Order.PFilter.IsGeneric`: a filter meeting every member of a family of tests.
* `Order.PFilter.IsGeneric.of_forall_exists_subset_lowerClosure`: transport of genericity between
  families of tests.
* `Order.PFilter.isGeneric_iff_of_forall_exists_subset_lowerClosure`: genericity for two families
  of tests agrees when each refines the other up to downward closure.
* `Order.PFilter.isGeneric_principal_of_isMin`: at a minimal condition, the principal filter meets
  every test that has a member below that condition, in particular every dense test.
* `Order.PFilter.isCoinitial_compl`: if every condition has two incompatible strengthenings, the
  complement of every filter is dense.
* `Order.PFilter.exists_mem_isGeneric_range`, `Order.PFilter.exists_mem_isGeneric`,
  `Order.PFilter.exists_mem_isGeneric_of_isCoinitial`: the Rasiowa–Sikorski lemma.

## References

* Helena Rasiowa and Roman Sikorski, *A proof of the completeness theorem of Gödel*, Fundamenta
  Mathematicae 37 (1950), 193–200.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (the existence of generic filters over a countable model).
-/

public section

open Set OrderDual

namespace Order.PFilter

variable {P : Type*} [Preorder P] {G H : PFilter P} {D : Set P} {𝒟 𝒟' : Set (Set P)} {p q : P}

/-! ### Filters meeting sets -/

/-- A filter meets a set exactly when it meets the downward closure of that set. -/
theorem exists_mem_lowerClosure_iff : (∃ q ∈ G, q ∈ lowerClosure D) ↔ ∃ q ∈ G, q ∈ D := by
  refine ⟨fun ⟨q, hq, hqD⟩ ↦ ?_, fun ⟨q, hq, hqD⟩ ↦ ⟨q, hq, subset_lowerClosure hqD⟩⟩
  obtain ⟨d, hd, hqd⟩ := mem_lowerClosure.1 hqD
  exact ⟨d, G.mem_of_le hqd hq, hd⟩

/-- A filter meeting a lower set meets it below each member of the filter. -/
theorem exists_mem_le_of_isLowerSet (hD : IsLowerSet D) (h : ∃ q ∈ G, q ∈ D) (hp : p ∈ G) :
    ∃ q ∈ G, q ≤ p ∧ q ∈ D := by
  obtain ⟨q, hq, hqD⟩ := h
  obtain ⟨r, hr, hrp, hrq⟩ := G.directed p hp q hq
  exact ⟨r, hr, hrp, hD hrq hqD⟩

/-! ### Genericity for a family of tests -/

/-- A filter `G` is *generic* for a family `𝒟` of sets of conditions when it meets every member
of `𝒟`. The members of `𝒟` need not be dense; density is a hypothesis of the existence theorems
such as `Order.PFilter.exists_mem_isGeneric`. -/
def IsGeneric (G : PFilter P) (𝒟 : Set (Set P)) : Prop :=
  ∀ D ∈ 𝒟, ∃ p ∈ G, p ∈ D

/-- Genericity, restated. The body of `Order.PFilter.IsGeneric` is not exposed outside this
module. -/
theorem isGeneric_iff : G.IsGeneric 𝒟 ↔ ∀ D ∈ 𝒟, ∃ p ∈ G, p ∈ D :=
  Iff.rfl

/-- A generic filter meets each of its tests. -/
theorem IsGeneric.exists_mem (h : G.IsGeneric 𝒟) (hD : D ∈ 𝒟) : ∃ p ∈ G, p ∈ D :=
  h D hD

/-- A filter generic for a family of tests is generic for every subfamily. -/
theorem IsGeneric.subset (h : G.IsGeneric 𝒟) (h𝒟 : 𝒟' ⊆ 𝒟) : G.IsGeneric 𝒟' :=
  fun D hD ↦ h D (h𝒟 hD)

/-- A filter containing a generic filter is generic for the same tests. -/
theorem IsGeneric.mono (h : G.IsGeneric 𝒟) (hGH : G ≤ H) : H.IsGeneric 𝒟 :=
  fun D hD ↦ (h D hD).imp fun _ hp ↦ ⟨hGH hp.1, hp.2⟩

@[simp]
theorem isGeneric_empty : G.IsGeneric ∅ :=
  fun _ h ↦ h.elim

@[simp]
theorem isGeneric_insert : G.IsGeneric (insert D 𝒟) ↔ (∃ p ∈ G, p ∈ D) ∧ G.IsGeneric 𝒟 :=
  forall_mem_insert ..

@[simp]
theorem isGeneric_singleton : G.IsGeneric {D} ↔ ∃ p ∈ G, p ∈ D :=
  forall_eq

@[simp]
theorem isGeneric_union : G.IsGeneric (𝒟 ∪ 𝒟') ↔ G.IsGeneric 𝒟 ∧ G.IsGeneric 𝒟' :=
  forall_mem_union

@[simp]
theorem isGeneric_iUnion {ι : Sort*} {𝒟 : ι → Set (Set P)} :
    G.IsGeneric (⋃ i, 𝒟 i) ↔ ∀ i, G.IsGeneric (𝒟 i) := by
  simp only [isGeneric_iff, mem_iUnion, forall_exists_index]
  exact forall_comm

/-- Genericity for an indexed family of tests. -/
@[simp]
theorem isGeneric_range {ι : Sort*} {D : ι → Set P} :
    G.IsGeneric (range D) ↔ ∀ i, ∃ p ∈ G, p ∈ D i :=
  forall_mem_range

/-- **Transport of genericity between families of tests.** If every test of `𝒟'` has, inside its
downward closure, a test of `𝒟`, then a filter generic for `𝒟` is generic for `𝒟'`. -/
theorem IsGeneric.of_forall_exists_subset_lowerClosure (h : G.IsGeneric 𝒟)
    (h' : ∀ D' ∈ 𝒟', ∃ D ∈ 𝒟, D ⊆ lowerClosure D') : G.IsGeneric 𝒟' := by
  intro D' hD'
  obtain ⟨D, hD, hDD'⟩ := h' D' hD'
  obtain ⟨p, hp, hpD⟩ := h D hD
  exact exists_mem_lowerClosure_iff.1 ⟨p, hp, hDD' hpD⟩

/-- **Equivalent families of tests.** If every test of `𝒟` has, inside its downward closure, a
test of `𝒟'`, and every test of `𝒟'` has, inside its downward closure, a test of `𝒟`, then a filter
is generic for `𝒟` exactly when it is generic for `𝒟'`. For instance, genericity for all dense sets
and for all maximal antichains agree. -/
theorem isGeneric_iff_of_forall_exists_subset_lowerClosure
    (h : ∀ D ∈ 𝒟, ∃ D' ∈ 𝒟', D' ⊆ lowerClosure D) (h' : ∀ D' ∈ 𝒟', ∃ D ∈ 𝒟, D ⊆ lowerClosure D') :
    G.IsGeneric 𝒟 ↔ G.IsGeneric 𝒟' :=
  ⟨(·.of_forall_exists_subset_lowerClosure h'), (·.of_forall_exists_subset_lowerClosure h)⟩

/-- A filter is generic for the downward closures of a family of tests exactly when it is generic
for the tests themselves. -/
@[simp]
theorem isGeneric_image_lowerClosure :
    G.IsGeneric ((fun D ↦ (lowerClosure D : Set P)) '' 𝒟) ↔ G.IsGeneric 𝒟 := by
  simp only [isGeneric_iff, forall_mem_image, SetLike.mem_coe, exists_mem_lowerClosure_iff]

/-- The principal filter of conditions weaker than `q` is generic for `𝒟` exactly when every test
has a member weaker than `q`. -/
@[simp]
theorem isGeneric_principal : (principal q).IsGeneric 𝒟 ↔ ∀ D ∈ 𝒟, ∃ p ∈ D, q ≤ p := by
  simp only [isGeneric_iff, mem_principal]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_comm

/-- At a minimal condition `q`, the principal filter meets every test that has a member below `q`,
in particular every dense test. -/
theorem isGeneric_principal_of_isMin (hq : IsMin q) (h : ∀ D ∈ 𝒟, ∃ p ∈ D, p ≤ q) :
    (principal q).IsGeneric 𝒟 :=
  isGeneric_principal.2 fun D hD ↦ (h D hD).imp fun _ hp ↦ ⟨hp.1, hq hp.2⟩

/-- If every condition has two incompatible strengthenings, the complement of a filter is dense:
two incompatible conditions cannot both belong to a filter. In particular no filter is generic for
a family of tests containing the complement of each filter. -/
theorem isCoinitial_compl (h : ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬∃ s, s ≤ q ∧ s ≤ r) (G : PFilter P) :
    IsCoinitial (G : Set P)ᶜ := fun p ↦ by
  obtain ⟨q, hqp, r, hrp, hqr⟩ := h p
  by_cases hq : q ∈ G
  · refine ⟨r, fun hr ↦ hqr ?_, hrp⟩
    obtain ⟨s, -, hsq, hsr⟩ := G.directed q hq r hr
    exact ⟨s, hsq, hsr⟩
  · exact ⟨q, hq, hqp⟩

/-! ### The Rasiowa–Sikorski lemma -/

/-- **The Rasiowa–Sikorski lemma** for an indexed family: for countably many tests `D i`, each
dense below the condition `p`, some filter containing `p` meets every `D i`. -/
theorem exists_mem_isGeneric_range {ι : Type*} [Countable ι] (D : ι → Set P)
    (hD : ∀ i, IsCoinitialFor (Iic p) (D i)) :
    ∃ G : PFilter P, p ∈ G ∧ G.IsGeneric (range D) := by
  have := Encodable.ofCountable ι
  -- The test `E i` consists of the conditions all of whose strengthenings below `p` lie below a
  -- member of `D i`. It is dense everywhere, and cofinal in the order dual.
  let E (i : ι) : Cofinal Pᵒᵈ :=
    { carrier := {q | ∀ r ≤ ofDual q, r ≤ p → r ∈ lowerClosure (D i)}
      isCofinal := fun q ↦ by
        by_cases h : ∃ r ≤ ofDual q, r ≤ p
        · obtain ⟨r, hrq, hrp⟩ := h
          obtain ⟨d, hd, hdr⟩ := hD i hrp
          -- Membership in the set-builder carrier is the defining predicate, given as a function.
          exact ⟨toDual d, fun s hs _ ↦ mem_lowerClosure.2 ⟨d, hd, hs⟩, hdr.trans hrq⟩
        · simp only [not_exists, not_and] at h
          exact ⟨q, fun r hrq hrp ↦ absurd hrp (h r hrq), le_rfl⟩ }
  have mem_E {i : ι} {q : Pᵒᵈ} :
      q ∈ E i ↔ ∀ r ≤ ofDual q, r ≤ p → r ∈ lowerClosure (D i) := Iff.rfl
  let G : PFilter P := ⟨idealOfCofinals (toDual p) E⟩
  have hpG : p ∈ G := (mem_mk _ _).2 (mem_idealOfCofinals (toDual p) E)
  refine ⟨G, hpG, isGeneric_range.2 fun i ↦ ?_⟩
  obtain ⟨q, hqE, hq⟩ := cofinal_meets_idealOfCofinals (toDual p) E i
  obtain ⟨r, hr, hrp, hrq⟩ := G.directed p hpG (ofDual q) ((mem_mk _ _).2 hq)
  exact exists_mem_lowerClosure_iff.1 ⟨r, hr, mem_E.1 hqE r hrq hrp⟩

/-- **The Rasiowa–Sikorski lemma**: for a countable set `𝒟` of tests, each dense below the
condition `p`, some filter containing `p` is generic for `𝒟`. -/
theorem exists_mem_isGeneric (h𝒟 : 𝒟.Countable) (hD : ∀ D ∈ 𝒟, IsCoinitialFor (Iic p) D) :
    ∃ G : PFilter P, p ∈ G ∧ G.IsGeneric 𝒟 := by
  have := h𝒟.to_subtype
  obtain ⟨G, hp, hG⟩ := exists_mem_isGeneric_range (p := p) (fun D : 𝒟 ↦ (D : Set P))
    fun D ↦ hD D D.property
  exact ⟨G, hp, by rwa [Subtype.range_coe] at hG⟩

/-- **The Rasiowa–Sikorski lemma** for dense tests: for a countable set `𝒟` of dense sets, every
condition lies in a filter generic for `𝒟`. -/
theorem exists_mem_isGeneric_of_isCoinitial (h𝒟 : 𝒟.Countable) (hD : ∀ D ∈ 𝒟, IsCoinitial D)
    (p : P) : ∃ G : PFilter P, p ∈ G ∧ G.IsGeneric 𝒟 :=
  exists_mem_isGeneric h𝒟 fun D hD' q _ ↦ hD D hD' q

end Order.PFilter
