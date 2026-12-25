/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Primrec.Pairing

/-!
# Very independent sequences of sets

A sequence of sets of naturals is **very independent** when no member is computable from the join
of all the others together. The join `TauCeti.joinExcept A i` of all members but the `i`-th has
infinitely many summands, so this is stronger than asking that no member is computable from
finitely many others. Very independent sequences are the tool for embedding partial orders into the
Turing degrees when elements have infinitely many predecessors: for a computable order, the join of
the members with index in a computable set not containing `i` is computable from
`TauCeti.joinExcept A i`.

The `j`-th member occupies the column `j.pairColumn = {⟨x, j⟩ | x : ℕ}` of the join.

## Main definitions

* `TauCeti.joinExcept`: the join of all members of a sequence but one.
* `TauCeti.IsVeryIndependent`: the very independent sequences.

## Main results

* `TauCeti.oracle_turingReducible_joinExcept`: each other member is computable from the join.
* `TauCeti.IsVeryIndependent.not_turingReducible`: distinct members of a very independent sequence
  are Turing incomparable.
* `TauCeti.joinExcept_preimage_pair`: the join of all columns of a set but the `i`-th is the part of
  the set outside the `i`-th column.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Definition 5.1.25.
-/

public section

namespace TauCeti

variable {A : ℕ → Set ℕ} {i j n x : ℕ}

/-- The join `{⟨x, j⟩ | j ≠ i, x ∈ A j}` of all members of the sequence `A` but the `i`-th. -/
def joinExcept (A : ℕ → Set ℕ) (i : ℕ) : Set ℕ :=
  {n | n.unpair.2 ≠ i ∧ n.unpair.1 ∈ A n.unpair.2}

/-- Membership in the join of all members but the `i`-th, in terms of the coordinates. -/
theorem mem_joinExcept : n ∈ joinExcept A i ↔ n.unpair.2 ≠ i ∧ n.unpair.1 ∈ A n.unpair.2 :=
  Iff.rfl

/-- `⟨x, j⟩` lies in the join of all members but the `i`-th when `j ≠ i` and `x ∈ A j`. -/
@[simp]
theorem pair_mem_joinExcept : Nat.pair x j ∈ joinExcept A i ↔ j ≠ i ∧ x ∈ A j := by
  simp [mem_joinExcept]

/-- For the sequence of columns `{x | ⟨x, j⟩ ∈ G}` of a set `G`, the join of all members but the
`i`-th is the part of `G` outside the `i`-th column. -/
theorem joinExcept_preimage_pair (G : Set ℕ) (i : ℕ) :
    joinExcept (fun j => (Nat.pair · j) ⁻¹' G) i = G \ i.pairColumn := by
  ext n
  simp [mem_joinExcept, and_comm]

/-- For `j ≠ i`, the `j`-th member of a sequence is computable from the join of all members but the
`i`-th. -/
theorem oracle_turingReducible_joinExcept (hij : j ≠ i) :
    TuringReducible (A j).oracle (joinExcept A i).oracle :=
  ManyOneReducible.turingReducible_oracle
    ⟨(Nat.pair · j), (Primrec₂.natPair.comp Primrec.id (Primrec.const j)).to_comp,
      fun x => by simp [hij]⟩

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

end TauCeti
