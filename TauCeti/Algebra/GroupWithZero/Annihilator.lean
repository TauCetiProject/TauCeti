/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Order.Concept

/-!
# Left annihilators of subsets

The *left annihilator* `X.leftAnnihilator` of a subset `X` of a type `S` with a multiplication and
a zero is the set of all `a` with `a * x = 0` for every `x ∈ X`. It is the lower polar
(`lowerPolar`) of `X` along the relation `a * x = 0`, so larger sets have smaller left
annihilators (`Set.leftAnnihilator_antitone`).

The ascending chain condition on the left annihilators of `S` is the instance
`WellFoundedGT (Set.range (Set.leftAnnihilator (S := S)))`. It holds as soon as the relation
`a * b = 0` is detected by an inequality in a complete lattice with the descending chain condition
(`Set.wellFoundedGT_range_leftAnnihilator`), and it implies the chain condition on the left
annihilators of single elements. Right annihilators are the left annihilators of `Sᵐᵒᵖ`.
-/

public section

namespace Set

variable {S : Type*}

section Mul

variable [Mul S] [Zero S]

/-- The *left annihilator* of a subset `X`: the elements `a` with `a * x = 0` for every
`x ∈ X`. -/
def leftAnnihilator (X : Set S) : Set S :=
  lowerPolar (fun a x ↦ a * x = 0) X

/-- The left annihilator is the lower polar along the relation `a * x = 0`, so the lemmas on
`lowerPolar` apply to it. -/
theorem leftAnnihilator_def (X : Set S) :
    X.leftAnnihilator = lowerPolar (fun a x ↦ a * x = 0) X :=
  (rfl)

@[simp]
theorem mem_leftAnnihilator {X : Set S} {a : S} : a ∈ X.leftAnnihilator ↔ ∀ x ∈ X, a * x = 0 :=
  mem_lowerPolar_iff

/-- A larger set has a smaller left annihilator. -/
theorem leftAnnihilator_antitone : Antitone (leftAnnihilator (S := S)) :=
  lowerPolar_anti _

theorem mem_leftAnnihilator_singleton {a y : S} : a ∈ leftAnnihilator {y} ↔ a * y = 0 :=
  mem_lowerPolar_singleton _

/-- The ascending chain condition on the left annihilators of all subsets restricts to the left
annihilators of single elements. -/
instance wellFoundedGT_range_leftAnnihilator_singleton
    [WellFoundedGT (range (leftAnnihilator (S := S)))] :
    WellFoundedGT (range fun y : S ↦ leftAnnihilator {y}) := by
  have h : (range fun y : S ↦ leftAnnihilator {y}) ⊆ range (leftAnnihilator (S := S)) :=
    range_subset_iff.2 fun y ↦ mem_range_self {y}
  have hmono : StrictMono (inclusion h) := fun _ _ hlt ↦ hlt
  exact hmono.wellFoundedGT

/-- If `a * b = 0` is equivalent to `R b ≤ K a` for maps `K` and `R` into a complete lattice with
the descending chain condition, then the left annihilators satisfy the ascending chain condition:
a left annihilator `A` consists of the `a` with `⨅ b ∈ A, K b ≤ K a`, and this infimum shrinks
strictly as `A` grows. The motivating case is the kernel and the range of endomorphisms. -/
theorem wellFoundedGT_range_leftAnnihilator {L : Type*} [CompleteLattice L] [WellFoundedLT L]
    (K R : S → L) (h : ∀ a b, a * b = 0 ↔ R b ≤ K a) :
    WellFoundedGT (range (leftAnnihilator (S := S))) := by
  let k (A : range (leftAnnihilator (S := S))) : L := ⨅ a ∈ (A : Set S), K a
  have hk (A : range (leftAnnihilator (S := S))) (a : S) : a ∈ (A : Set S) ↔ k A ≤ K a := by
    obtain ⟨_, X, rfl⟩ := A
    exact ⟨fun ha ↦ iInf₂_le a ha, fun hle ↦ mem_leftAnnihilator.2 fun x hx ↦ (h a x).2 <|
      (le_iInf₂ fun b hb ↦ (h b x).1 (mem_leftAnnihilator.1 hb x hx)).trans hle⟩
  refine StrictAnti.wellFoundedGT (f := k) fun A₁ A₂ hlt ↦ ?_
  refine lt_of_le_of_ne (le_iInf₂ fun a ha ↦ iInf₂_le a (hlt.le ha)) fun heq ↦ hlt.ne ?_
  ext a
  rw [hk, hk, heq]

end Mul

theorem zero_mem_leftAnnihilator [MulZeroClass S] (X : Set S) : 0 ∈ X.leftAnnihilator :=
  mem_leftAnnihilator.2 fun x _ ↦ zero_mul x

end Set
