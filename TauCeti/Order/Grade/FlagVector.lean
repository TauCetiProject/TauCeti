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

* `TauCeti.flagF_eq_natCard_subtype`: the flag f-vector at `S` counts the chains of any subposet
  that contains every element with grade in `S`.
* `TauCeti.flagH_eq_of_forall_flagF_eq_sum`: if `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`,
  then `flagH P S = γ S`. A count `flagF P T` of objects whose descent set lies in `T` thus
  makes `flagH P S` the count of those whose descent set is exactly `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13.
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

/-- The flag f-vector at `S` counts the chains of any subposet of `P` that contains every element
with grade in `S`. -/
theorem flagF_eq_natCard_subtype {p : P → Prop} {S : Finset ℕ} (h : ∀ x : P, grade ℕ x ∈ S → p x) :
    flagF P S = Nat.card {C : Finset {x // p x} //
      IsChain (· ≤ ·) (C : Set {x // p x}) ∧
        C.image (fun x : {x // p x} => grade ℕ (x : P)) = S} := by
  classical
  have hp (C : {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}) :
      ∀ x ∈ C.val, p x := fun x hx => h x (C.property.2 ▸ mem_image_of_mem _ hx)
  rw [flagF_eq_natCard]
  refine Nat.card_congr
    { toFun C := ⟨C.val.subtype p, ?_, ?_⟩
      invFun C := ⟨C.val.map (Function.Embedding.subtype p), ?_, ?_⟩
      left_inv C := Subtype.ext (subtype_map_of_mem (hp C))
      right_inv C := Subtype.ext (by
        ext x
        simpa using fun _ => x.property) }
  · exact fun x hx y hy hxy => C.property.1 (mem_subtype.1 hx) (mem_subtype.1 hy)
      fun he => hxy (Subtype.ext he)
  · refine Eq.trans ?_ C.property.2
    conv_rhs => rw [← subtype_map_of_mem (hp C), map_eq_image, image_image]
    rfl
  · rw [coe_map]
    exact (IsChain.image_embedding_iff (φ := OrderEmbedding.subtype p)).2 C.property.1
  · rw [map_eq_image, image_image]
    exact C.property.2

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

end FlagVectors

end TauCeti
