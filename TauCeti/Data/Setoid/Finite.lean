/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Setoid.Basic

/-!
# Finiteness of the lattice of equivalence relations

On a finite type there are finitely many equivalence relations, and conversely a locally finite
lattice `Setoid α` forces `α` to be finite. The converse uses the relations `ker` of
`fun x => if x = b then c else x`, which identify a fixed `b` with `c` and nothing else; they are
pairwise distinct as `c` varies, and each has `Nat.card α - 1` classes when `c ≠ b`.

The kernels of the functions into a finite type `β` are exactly the equivalence relations with
finitely many classes, at most `Nat.card β` of them.

## Main declarations

* `Setoid.finite`: `Finite (Setoid α)` for finite `α`.
* `Setoid.ker_ite_rel`: the relation identifying `b` with `c` relates `b` and `c`.
* `Setoid.ker_ite_injective`: `c ↦ ker fun x => if x = b then c else x` is injective.
* `Setoid.card_quotient_ker_ite`: identifying `b` with some `c ≠ b` leaves `Nat.card α - 1`
  classes.
* `Setoid.card_quotient_ker_le`: a function into a finite type has at most as many fibres as its
  codomain has elements.
* `Setoid.exists_ker_eq_iff_card_quotient_le`: an equivalence relation with finitely many classes
  is the kernel of a function into a finite type `β` exactly when it has at most `Nat.card β`
  classes.
* `Setoid.finite_of_locallyFiniteOrder`: a locally finite `Setoid α` forces `α` to be finite.
-/

public section

namespace Setoid

variable {α : Type*}

/-- On a finite type there are finitely many equivalence relations. -/
instance finite [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => (⇑r : α → α → Prop)) fun _ _ h =>
    eq_iff_rel_eq.2 h

/-- The equivalence relation identifying `b` with `c` (and nothing else) relates `b` and `c`. -/
theorem ker_ite_rel [DecidableEq α] (b c : α) :
    (ker fun x => if x = b then c else x) b c := by
  by_cases hcb : c = b <;> simp [ker_def, hcb]

/-- The equivalence relations identifying a fixed `b` with `c` (and nothing else) are pairwise
distinct as `c` varies. -/
theorem ker_ite_injective [DecidableEq α] (b : α) :
    Function.Injective fun c => ker fun x => if x = b then c else x := by
  intro c c' h
  have h1 := ker_ite_rel b c
  have h2 := ker_ite_rel b c'
  dsimp only at h
  rw [h] at h1
  rw [← h] at h2
  simp only [ker_def, ↓reduceIte] at h1 h2
  split_ifs at h1 h2 with hc hc'
  · rw [hc, hc']
  · exact h2
  · exact h1.symm
  · exact h1.symm

/-- Identifying `b` with some `c ≠ b` leaves `Nat.card α - 1` classes. -/
theorem card_quotient_ker_ite [DecidableEq α] {b c : α} (hcb : c ≠ b) :
    Nat.card (Quotient (ker fun x => if x = b then c else x)) = Nat.card α - 1 := by
  have hrange : Set.range (fun x => if x = b then c else x) = {b}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx => ⟨x, by simp [hx]⟩⟩
    rintro ⟨z, rfl⟩
    split_ifs <;> assumption
  rw [Nat.card_congr (quotientKerEquivRange _), hrange, Nat.card_coe_set_eq,
    Set.ncard_compl _ (Set.finite_singleton b), Set.ncard_singleton]

/-- A function into a finite type has at most as many fibres as its codomain has elements. -/
theorem card_quotient_ker_le {β : Type*} [Finite β] (f : α → β) :
    Nat.card (Quotient (ker f)) ≤ Nat.card β :=
  Nat.card_le_card_of_injective _ (kerLift_injective f)

/-- An equivalence relation with finitely many classes is the kernel of a function into a finite
type `β` exactly when it has at most `Nat.card β` classes. -/
theorem exists_ker_eq_iff_card_quotient_le {β : Type*} [Finite β] (r : Setoid α)
    [Finite (Quotient r)] :
    (∃ f : α → β, ker f = r) ↔ Nat.card (Quotient r) ≤ Nat.card β := by
  refine ⟨fun ⟨f, hf⟩ => hf ▸ card_quotient_ker_le f, fun h => ?_⟩
  have := Fintype.ofFinite (Quotient r)
  have := Fintype.ofFinite β
  obtain ⟨ι⟩ : Nonempty (Quotient r ↪ β) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card] using h)
  -- Send each element to the label of its class.
  exact ⟨ι ∘ Quotient.mk r, ext fun x y => (ι.injective.eq_iff).trans Quotient.eq⟩

/-- If the lattice of equivalence relations on `α` is locally finite, then `α` is finite. -/
theorem finite_of_locallyFiniteOrder [LocallyFiniteOrder (Setoid α)] : Finite α := by
  classical
  obtain hα | ⟨⟨b⟩⟩ := isEmpty_or_nonempty α
  · infer_instance
  have : Finite (Setoid α) := by
    have := (Set.finite_Icc (⊥ : Setoid α) ⊤).to_subtype
    exact Finite.of_injective (fun s : Setoid α => (⟨s, bot_le, le_top⟩ : Set.Icc (⊥ : Setoid α) ⊤))
      fun s t h => congrArg Subtype.val h
  exact Finite.of_injective _ (ker_ite_injective b)

end Setoid
