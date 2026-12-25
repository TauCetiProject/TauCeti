/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Grade
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Action.Defs
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Flag f-vectors and flag h-vectors of graded posets

Let `P` be a poset graded by `ℕ`. For a finite set `S : Finset ℕ` of grades, the **flag f-vector**
`flagF P S` counts the chains of `P` whose set of grades is `S`, and the **flag h-vector** is
`flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`.

## Main definitions

* `TauCeti.flagF P S`: the flag f-vector of `P` at `S`.
* `TauCeti.flagH P S`: the flag h-vector of `P` at `S`.

## Main results

* `TauCeti.flagF_eq_natCard_subtype`: the flag f-vector at `S` is the number of chains with grade
  set `S` in any subposet that contains every element with grade in `S`.
* `TauCeti.flagH_eq_of_forall_flagF_eq_sum`: if `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`,
  then `flagH P S = γ S`. A count `flagF P T` of objects whose descent set lies in `T` thus
  makes `flagH P S` the count of those whose descent set is exactly `S`.
* `OrderIso.flagF_eq`, `OrderIso.flagH_eq`: the flag vectors are invariant under order
  isomorphisms that preserve the grade.
* `TauCeti.sum_powerset_flagH`: `∑_{T ⊆ S} flagH P T = flagF P S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13.
* `OrderIso.flagF_eq` and `OrderIso.flagH_eq` are adapted from `flagF_eq_of_orderIso` and
  `flagH_eq_of_orderIso` in `EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache 2.0, by Colin Defant), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
* `TauCeti.sum_powerset_flagH` is adapted from the lemma of the same name in
  `EnumerativeCombinatorics/Poset/Eulerian/ABIndex.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

namespace TauCeti

open Finset

section FlagVectors

variable (P : Type*) [PartialOrder P] [GradeOrder ℕ P]

/-- The **flag f-vector** of `P`: `flagF P S` is the number of chains of `P` whose set of grades
is `S`. -/
noncomputable def flagF (S : Finset ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}

/-- The **flag h-vector** of `P`: `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`. -/
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ)

theorem flagH_def (S : Finset ℕ) :
    flagH P S = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ) := by rw [flagH]

/-- The flag f-vector counts the chains whose set of grades is `S`. -/
theorem flagF_eq_natCard (S : Finset ℕ) :
    flagF P S = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S} := by
  rw [flagF]

/-- The flag f-vector at `S` is the number of chains with grade set `S` in any subposet of `P` that
contains every element with grade in `S`. Grades are taken in `P`. -/
theorem flagF_eq_natCard_subtype {p : P → Prop} {S : Finset ℕ} (h : ∀ x : P, grade ℕ x ∈ S → p x) :
    flagF P S = Nat.card {C : Finset {x // p x} //
      IsChain (· ≤ ·) (C : Set {x // p x}) ∧
        C.image (fun x : {x // p x} => grade ℕ (x : P)) = S} := by
  classical
  have hp {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S) :
      ∀ x ∈ C, p x := fun x hx => h x (hC.2 ▸ mem_image_of_mem _ hx)
  rw [flagF_eq_natCard]
  refine (Nat.card_congr (((Equiv.finsetSubtypeComm p).subtypeEquiv fun C => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtype hp))).symm
  have hC : (Equiv.finsetSubtypeComm p C : Finset P) = C.map (Function.Embedding.subtype p) := rfl
  rw [hC, coe_map, map_eq_image, image_image]
  exact and_congr (IsChain.image_embedding_iff (φ := OrderEmbedding.subtype p)).symm Iff.rfl

/-- The empty chain is the unique chain of `P` with empty grade set. -/
@[simp]
theorem flagF_empty : flagF P ∅ = 1 := by
  rw [flagF_eq_natCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨∅, by simp, by simp⟩⟩⟩
  have hA : A.val = ∅ := Finset.image_eq_empty.1 A.property.2
  have hB : B.val = ∅ := Finset.image_eq_empty.1 B.property.2
  rw [hA, hB]

/-- The flag h-vector at the empty set of grades is `1`. -/
@[simp]
theorem flagH_empty : flagH P ∅ = 1 := by
  simp [flagH_def]

/-- **The flag h-vector inverts the flag f-vector over subsets.** If `γ` is a function of finite
sets of grades with `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`, then `flagH P S = γ S`. -/
theorem flagH_eq_of_forall_flagF_eq_sum {S : Finset ℕ} (γ : Finset ℕ → ℤ)
    (h : ∀ T ⊆ S, (flagF P T : ℤ) = ∑ U ∈ T.powerset, γ U) : flagH P S = γ S := by
  rw [flagH_def, (sum_subset_eq_iff γ fun T => ∑ U ∈ T.powerset, γ U).1 (fun _ => rfl) S]
  exact sum_congr rfl fun T hT => by rw [h T (mem_powerset.1 hT), smul_eq_mul]

/-- The flag f-vector is recovered from the flag h-vector by summing over subsets. -/
@[simp]
theorem sum_powerset_flagH (S : Finset ℕ) : ∑ T ∈ S.powerset, flagH P T = flagF P S :=
  ((sum_subset_eq_iff (flagH P) fun T => (flagF P T : ℤ)).2
    (fun T => by simp only [flagH_def, smul_eq_mul]) S).symm

end FlagVectors

end TauCeti

namespace OrderIso

open Finset TauCeti

variable {P Q : Type*} [PartialOrder P] [GradeOrder ℕ P] [PartialOrder Q] [GradeOrder ℕ Q]

/-- An order isomorphism that preserves the grade preserves the flag f-vector. -/
theorem flagF_eq (e : P ≃o Q) (he : ∀ x, grade ℕ (e x) = grade ℕ x) (S : Finset ℕ) :
    flagF P S = flagF Q S := by
  classical
  rw [flagF_eq_natCard, flagF_eq_natCard]
  refine Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun C => ?_)
  have hchain : IsChain (· ≤ ·) (e '' (C : Set P)) ↔ IsChain (· ≤ ·) (C : Set P) :=
    IsChain.image_relEmbedding_iff (φ := e.toRelEmbedding)
  have himage : (C.map e.toEquiv.toEmbedding).image (grade ℕ) = C.image (grade ℕ) := by
    simp [Finset.map_eq_image, Finset.image_image, Function.comp_def, he]
  simp only [Equiv.finsetCongr_apply, himage, Finset.coe_map]
  exact and_congr_left' hchain.symm

/-- An order isomorphism that preserves the grade preserves the flag h-vector. -/
theorem flagH_eq (e : P ≃o Q) (he : ∀ x, grade ℕ (e x) = grade ℕ x) (S : Finset ℕ) :
    flagH P S = flagH Q S := by
  simp only [flagH_def, e.flagF_eq he]

end OrderIso
