/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.Oddtown
import Mathlib.Data.Finset.Powerset

/-!
# Examples for the oddtown theorem

These examples exercise the oddtown theorem modulo a prime,
`Finset.card_le_of_not_dvd_card_of_dvd_card_inter`: if a prime `p` divides the size of no member
of a family of subsets of an `n`-element set and divides the size of the intersection of any two
distinct members, the family has at most `n` members.

* The bound is attained for every prime `p`: the `n` one-element subsets have sizes `1`, which
  no `p ≠ 1` divides, and empty pairwise intersections.
* The condition on the sizes cannot be dropped. For `p = 2` and `n = 6`, the eight unions of some
  of the pairs `{0, 1}`, `{2, 3}`, `{4, 5}` (`TauCeti.Examples.Oddtown.pairUnions`) have even
  sizes and even pairwise intersections, and `8 > 6`.
* On the empty type the only subset is empty, of size `0`, which every `p` divides, so a family
  satisfying the condition on the sizes is empty.

## References

* Jiří Matoušek, *Thirty-three Miniatures: Mathematical and Algorithmic Applications of Linear
  Algebra*, Student Mathematical Library 53, American Mathematical Society, 2010, Miniature 3.
* Benny Sudakov and Pedro Vieira, *Two remarks on even and oddtown problems*, arXiv:1610.07907,
  §1.
-/

public section

open Finset

namespace TauCeti.Examples.Oddtown

/-! ### The bound is attained -/

-- The one-element subsets of a finite type `α` satisfy the hypotheses of the oddtown theorem
-- modulo every `p ≠ 1`, in particular modulo every prime, and there are `Fintype.card α` of them.
example {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} (hp : p ≠ 1) :
    (∀ A ∈ powersetCard 1 (univ : Finset α), ¬p ∣ #A) ∧
      (∀ A ∈ powersetCard 1 (univ : Finset α), ∀ B ∈ powersetCard 1 (univ : Finset α),
        A ≠ B → p ∣ #(A ∩ B)) ∧
      #(powersetCard 1 (univ : Finset α)) = Fintype.card α := by
  refine ⟨fun A hA ↦ ?_, fun A hA B hB hAB ↦ ?_, by simp⟩
  · rw [(mem_powersetCard.mp hA).2]
    exact hp ∘ Nat.dvd_one.mp
  · obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
    obtain ⟨b, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hB).2
    simp [show a ∉ ({b} : Finset α) from fun h ↦ hAB (by simp_all)]

/-! ### The condition on the sizes cannot be dropped -/

/-- The eight unions of some of the pairs `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def pairUnions : Finset (Finset (Fin 6)) :=
  {∅, {0, 1}, {2, 3}, {4, 5}, {0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}}

-- They are eight sets.
example : #pairUnions = 8 := by decide

-- Their sizes and the sizes of their pairwise intersections are even, and they are more than the
-- six elements of the ground set: the oddtown bound fails for them with `p = 2`.
example : (∀ A ∈ pairUnions, 2 ∣ #A) ∧
    (∀ A ∈ pairUnions, ∀ B ∈ pairUnions, A ≠ B → 2 ∣ #(A ∩ B)) ∧
    Fintype.card (Fin 6) < #pairUnions := by
  decide +kernel

/-! ### The empty ground set -/

-- On the empty type every set is empty, of size `0`, which `p` divides, so a family no member
-- of which has size divisible by `p` is empty.
example {α : Type*} [IsEmpty α] {p : ℕ} (F : Finset (Finset α)) (hsize : ∀ A ∈ F, ¬p ∣ #A) :
    F = ∅ :=
  eq_empty_of_forall_notMem fun A hA ↦ hsize A hA (by simp [eq_empty_of_isEmpty A])

end TauCeti.Examples.Oddtown
