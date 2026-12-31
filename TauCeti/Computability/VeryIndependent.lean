/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Computability.SetDegree
import TauCeti.Computability.UniversalPartialOrder

/-!
# Very independent sequences of sets

A sequence of sets of naturals is **very independent** when no member is computable from the join
of all the others together. The join `TauCeti.joinExcept A i` of all members but the `i`-th has
infinitely many summands, so this is stronger than asking that no member is computable from
finitely many others.

Very independent sequences are the tool for embedding partial orders into the Turing degrees when
elements have infinitely many predecessors. The join `TauCeti.joinOn A S` of the members with index
in a computable set `S` reduces to the join along another computable set `T` exactly when `S ⊆ T`.
In a computable partial order of `ℕ` the elements below a given one form a computable set, so
sending an element to the join along that set is an order embedding. Since every countable partial
order embeds into a single computable one, every countable partial order embeds into the degrees
below that of the join of all members.

The `j`-th member occupies the column `j.pairColumn = {⟨x, j⟩ | x : ℕ}` of a join.

## Main definitions

* `TauCeti.joinOn`: the join of the members of a sequence with index in a given set.
* `TauCeti.joinExcept`: the join of all members of a sequence but one.
* `TauCeti.IsVeryIndependent`: the very independent sequences.

## Main results

* `TauCeti.oracle_turingReducible_joinExcept`: each other member is computable from the join.
* `Set.Finite.joinOn_turingReducible`: a join over a finite set of indices reduces to any
  oracle that computes each indexed member.
* `TauCeti.IsVeryIndependent.not_turingReducible`: distinct members of a very independent sequence
  are Turing incomparable.
* `TauCeti.IsVeryIndependent.joinOn_turingReducible_joinOn_iff`: for computable sets of indices, the
  joins of members of a very independent sequence are ordered by inclusion.
* `TauCeti.IsVeryIndependent.exists_orderEmbedding_le`: every countable partial order embeds into
  the set degrees below the join of a very independent sequence.
* `TauCeti.joinExcept_preimage_pair`: the join of all columns of a set but the `i`-th is the part of
  the set outside the `i`-th column.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Definition 5.1.25,
  Corollary 5.1.23 and Exercise 5.1.32.
-/

public section

namespace TauCeti

variable {A : ℕ → Set ℕ} {S T : Set ℕ} {i j n x : ℕ}

/-- The join `{⟨x, j⟩ | j ∈ S, x ∈ A j}` of the members of the sequence `A` with index in `S`. -/
def joinOn (A : ℕ → Set ℕ) (S : Set ℕ) : Set ℕ :=
  {n | n.unpair.2 ∈ S ∧ n.unpair.1 ∈ A n.unpair.2}

/-- Membership in the join of the members with index in `S`, in terms of the coordinates. -/
theorem mem_joinOn : n ∈ joinOn A S ↔ n.unpair.2 ∈ S ∧ n.unpair.1 ∈ A n.unpair.2 :=
  Iff.rfl

/-- `⟨x, j⟩` lies in the join of the members with index in `S` when `j ∈ S` and `x ∈ A j`. -/
@[simp]
theorem pair_mem_joinOn : Nat.pair x j ∈ joinOn A S ↔ j ∈ S ∧ x ∈ A j := by
  simp [mem_joinOn]

/-- For the sequence of columns `{x | ⟨x, j⟩ ∈ G}` of a set `G`, the join of the members with index
in `S` is the part of `G` in the columns with index in `S`. -/
@[simp]
theorem joinOn_preimage_pair (G S : Set ℕ) :
    joinOn (fun j => (Nat.pair · j) ⁻¹' G) S = G ∩ (fun n => n.unpair.2) ⁻¹' S := by
  ext n
  simp [mem_joinOn, and_comm]

/-- The join of all columns `{x | ⟨x, j⟩ ∈ G}` of a set `G` is `G`. -/
theorem joinOn_univ_preimage_pair (G : Set ℕ) :
    joinOn (fun j => (Nat.pair · j) ⁻¹' G) Set.univ = G := by
  rw [joinOn_preimage_pair, Set.preimage_univ, Set.inter_univ]

/-- The join along a larger set of indices is larger. -/
@[gcongr]
theorem joinOn_mono (hST : S ⊆ T) : joinOn A S ⊆ joinOn A T := fun _ hn =>
  mem_joinOn.2 ⟨hST (mem_joinOn.1 hn).1, (mem_joinOn.1 hn).2⟩

/-- The part of the join along `T` in the columns with index in `S` is the join along `T ∩ S`. -/
@[simp]
theorem joinOn_inter_preimage (A : ℕ → Set ℕ) (S T : Set ℕ) :
    joinOn A T ∩ (fun n => n.unpair.2) ⁻¹' S = joinOn A (T ∩ S) := by
  ext n
  simp only [mem_joinOn, Set.mem_inter_iff, Set.mem_preimage, and_right_comm]

/-- For `j ∈ S`, the `j`-th member of a sequence is computable from the join of the members with
index in `S`. -/
theorem oracle_turingReducible_joinOn (hj : j ∈ S) :
    TuringReducible (A j).oracle (joinOn A S).oracle :=
  ManyOneReducible.turingReducible_oracle
    ⟨(Nat.pair · j), (Primrec₂.natPair.comp Primrec.id (Primrec.const j)).to_comp,
      fun x => by simp [hj]⟩

/-- For `S ⊆ T` with `S` computable, the join of the members with index in `S` is computable from
the join of the members with index in `T`. -/
theorem joinOn_turingReducible_joinOn (hS : ComputablePred (· ∈ S)) (hST : S ⊆ T) :
    TuringReducible (joinOn A S).oracle (joinOn A T).oracle := by
  rw [← Set.inter_eq_right.2 hST, ← joinOn_inter_preimage]
  exact .inter_oracle (.refl _) <| (S.oracle_preimage_turingReducible
    (Primrec.snd.comp Primrec.unpair).to_comp).trans (hS.oracle_turingReducible _)

/-- For a finite set `S` of indices, if every member `A j` (`j ∈ S`) reduces to `O`, then the
join `joinOn A S` reduces to `O`. -/
theorem _root_.Set.Finite.joinOn_turingReducible {O : ℕ →. ℕ} (hS : S.Finite)
    (hA : ∀ j ∈ S, TuringReducible (A j).oracle O) :
    TuringReducible (joinOn A S).oracle O := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    have h0 : joinOn A ∅ = ∅ := by ext n; simp [mem_joinOn]
    rw [h0]
    exact Set.empty_turingReducible O
  | @insert j s _ _ ih =>
    have hu : joinOn A (insert j s) =
        ((fun n => n.unpair.1) ⁻¹' A j ∩ j.pairColumn) ∪ joinOn A s := by
      ext n
      simp only [mem_joinOn, Set.mem_insert_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_preimage, Nat.mem_pairColumn]
      grind
    have hcol : TuringReducible ((fun n => n.unpair.1) ⁻¹' A j ∩ j.pairColumn).oracle
        (A j).oracle := by
      simpa [Set.preimage_preimage] using
        (Set.oracle_inter_pairColumn_turingEquivalent ((fun n => n.unpair.1) ⁻¹' A j) j).1
    rw [hu]
    exact Set.union_turingReducible (hcol.trans (hA j (Set.mem_insert j s)))
      (ih fun k hk => hA k (Set.mem_insert_of_mem j hk))

/-- The join `{⟨x, j⟩ | j ≠ i, x ∈ A j}` of all members of the sequence `A` but the `i`-th. -/
def joinExcept (A : ℕ → Set ℕ) (i : ℕ) : Set ℕ :=
  joinOn A {i}ᶜ

/-- The join of all members but the `i`-th is the join of the members with index in `{i}ᶜ`. -/
theorem joinExcept_eq_joinOn (A : ℕ → Set ℕ) (i : ℕ) : joinExcept A i = joinOn A {i}ᶜ :=
  (rfl)

/-- Membership in the join of all members but the `i`-th, in terms of the coordinates. -/
theorem mem_joinExcept : n ∈ joinExcept A i ↔ n.unpair.2 ≠ i ∧ n.unpair.1 ∈ A n.unpair.2 := by
  rw [joinExcept_eq_joinOn, mem_joinOn, Set.mem_compl_singleton_iff]

/-- `⟨x, j⟩` lies in the join of all members but the `i`-th when `j ≠ i` and `x ∈ A j`. -/
@[simp]
theorem pair_mem_joinExcept : Nat.pair x j ∈ joinExcept A i ↔ j ≠ i ∧ x ∈ A j := by
  simp [mem_joinExcept]

/-- For the sequence of columns `{x | ⟨x, j⟩ ∈ G}` of a set `G`, the join of all members but the
`i`-th is the part of `G` outside the `i`-th column. -/
theorem joinExcept_preimage_pair (G : Set ℕ) (i : ℕ) :
    joinExcept (fun j => (Nat.pair · j) ⁻¹' G) i = G \ i.pairColumn := by
  rw [joinExcept_eq_joinOn, joinOn_preimage_pair]
  ext n
  simp

/-- For `j ≠ i`, the `j`-th member of a sequence is computable from the join of all members but the
`i`-th. -/
theorem oracle_turingReducible_joinExcept (hij : j ≠ i) :
    TuringReducible (A j).oracle (joinExcept A i).oracle :=
  joinExcept_eq_joinOn A i ▸ oracle_turingReducible_joinOn (Set.mem_compl_singleton_iff.2 hij)

/-- A sequence of sets is **very independent** when no member is Turing reducible to the join of all
the others. -/
def IsVeryIndependent (A : ℕ → Set ℕ) : Prop :=
  ∀ i, ¬TuringReducible (A i).oracle (joinExcept A i).oracle

/-- Unfolding `TauCeti.IsVeryIndependent`. -/
theorem isVeryIndependent_def :
    IsVeryIndependent A ↔ ∀ i, ¬TuringReducible (A i).oracle (joinExcept A i).oracle :=
  Iff.rfl

/-- Distinct members of a very independent sequence are not Turing reducible to each other. -/
theorem IsVeryIndependent.not_turingReducible (hA : IsVeryIndependent A) (hij : i ≠ j) :
    ¬TuringReducible (A i).oracle (A j).oracle := fun h =>
  hA i (h.trans (oracle_turingReducible_joinExcept hij.symm))

/-- **Joins along computable index sets.** For a very independent sequence and computable sets `S`
and `T` of indices, the join of the members with index in `S` is computable from the join of the
members with index in `T` exactly when `S ⊆ T`. -/
theorem IsVeryIndependent.joinOn_turingReducible_joinOn_iff (hA : IsVeryIndependent A)
    (hS : ComputablePred (· ∈ S)) (hT : ComputablePred (· ∈ T)) :
    TuringReducible (joinOn A S).oracle (joinOn A T).oracle ↔ S ⊆ T := by
  refine ⟨fun h i hiS => by_contra fun hiT => hA i ?_, joinOn_turingReducible_joinOn hS⟩
  rw [joinExcept_eq_joinOn]
  exact ((oracle_turingReducible_joinOn hiS).trans h).trans <|
    joinOn_turingReducible_joinOn hT <| Set.subset_compl_singleton_iff.2 hiT

/-- Every countable partial order embeds into the set degrees below the degree of the join of a very
independent sequence. -/
theorem IsVeryIndependent.exists_orderEmbedding_le (hA : IsVeryIndependent A) (P : Type*)
    [PartialOrder P] [Countable P] :
    ∃ f : P ↪o SetDegree, ∀ p, f p ≤ .of (joinOn A Set.univ) := by
  obtain ⟨r, _, hr, hembed⟩ := exists_isPartialOrder_primrecRel_forall_nonempty_relEmbedding
  obtain ⟨e⟩ := hembed P (· ≤ ·)
  -- send `p` to the join along the computable set of the elements below `e p`
  have hcomp (p : P) : ComputablePred (· ∈ {i | r i (e p)}) :=
    (hr.comp Primrec.id (Primrec.const (e p))).computablePred
  refine ⟨.ofMapLEIff (fun p => .of (joinOn A {i | r i (e p)})) fun p q => ?_, fun p =>
    SetDegree.of_le_of.2 (joinOn_turingReducible_joinOn (hcomp p) (Set.subset_univ _))⟩
  rw [SetDegree.of_le_of, hA.joinOn_turingReducible_joinOn_iff (hcomp p) (hcomp q),
    ← e.map_rel_iff]
  exact ⟨fun h => h (refl (e p)), fun h i hi => _root_.trans hi h⟩

end TauCeti
