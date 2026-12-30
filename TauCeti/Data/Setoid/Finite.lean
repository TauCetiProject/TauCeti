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
public import TauCeti.Data.Setoid.Pair
import TauCeti.Data.Setoid.Basic
import TauCeti.Order.Interval.Finset.Basic

/-!
# Finiteness of the lattice of equivalence relations

On a finite type there are finitely many equivalence relations, and conversely a locally finite
lattice `Setoid α` forces `α` to be finite. The converse uses the relations
`TauCeti.pairSetoid b c`, which identify a fixed `b` with `c` and nothing else; they are pairwise
distinct as `c` varies, and each has `Nat.card α - 1` classes when `c ≠ b`.

The file also classifies kernels of maps into a finite type: an equivalence relation is the
kernel of a map into `β` exactly when it has at most `Nat.card β` classes.

## Main declarations

* `Setoid.finite`: `Finite (Setoid α)` for finite `α`.
* `Setoid.card_quotient_pairSetoid`: identifying `b` with some `c ≠ b` leaves `Nat.card α - 1`
  classes.
* `Setoid.card_quotient_bot`: the relation `⊥` has `Nat.card α` classes.
* `Setoid.card_quotient_correspondence`: `Setoid.correspondence` preserves the number of classes.
* `Setoid.card_quotientMk_eq_card_rel`: the size of a quotient fibre is the size of its class.
* `Setoid.finite_iff`: `Setoid α` is finite exactly when `α` is.
* `Setoid.finite_of_locallyFiniteOrder`: a locally finite `Setoid α` forces `α` to be finite.
* `Setoid.exists_ker_eq_iff_card_quotient_le`: an equivalence relation with finitely many
  classes is the kernel of a map into a finite type `β` exactly when it has at most `Nat.card β`
  classes.
-/

public section

open TauCeti

namespace Setoid

variable {α : Type*}

/-- On a finite type there are finitely many equivalence relations. -/
instance finite [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => (⇑r : α → α → Prop)) fun _ _ h =>
    eq_iff_rel_eq.2 h

/-- For `c ≠ b`, the equivalence relation relating `b` and `c` and no other two distinct points has
`Nat.card α - 1` classes. -/
theorem card_quotient_pairSetoid {b c : α} (hcb : c ≠ b) :
    Nat.card (Quotient (pairSetoid b c)) = Nat.card α - 1 := by
  classical
  have hrange : Set.range (fun x => if x = b then c else x) = {b}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx => ⟨x, by simp [hx]⟩⟩
    rintro ⟨z, rfl⟩
    split_ifs <;> assumption
  rw [← ker_ite_eq_pairSetoid, Nat.card_congr (quotientKerEquivRange _), hrange,
    Nat.card_coe_set_eq, Set.ncard_compl _ (Set.finite_singleton b), Set.ncard_singleton]

/-- The finest equivalence relation on `α` has as many classes as `α` has elements. -/
@[simp]
theorem card_quotient_bot (α : Type*) : Nat.card (Quotient (⊥ : Setoid α)) = Nat.card α :=
  Nat.card_congr quotientBotEquiv

/-- For `r ≤ s`, the equivalence relation on `α ⧸ r` that corresponds to `s` has as many classes as
`s`. -/
@[simp]
theorem card_quotient_correspondence (r : Setoid α) (s : {s // r ≤ s}) :
    Nat.card (Quotient (r.correspondence s)) = Nat.card (Quotient (s : Setoid α)) := by
  have h : r.correspondence s = ker (map_of_le s.property) := by
    ext x y
    induction x, y using Quotient.inductionOn₂ with
    | h x y =>
      rw [correspondence_apply_mk, ker_def, TauCeti.Setoid.map_of_le_mk,
        TauCeti.Setoid.map_of_le_mk, Quotient.eq]
  rw [h, Nat.card_congr (quotientKerEquivOfSurjective _ (map_of_le_surjective s.property))]

/-- The fibre of the quotient map at the class of `a` has the same cardinality as the set of
elements related to `a`. -/
theorem card_quotientMk_eq_card_rel (p : Setoid α) (a : α) :
    Nat.card {b // Quotient.mk p b = Quotient.mk p a} = Nat.card {b // p a b} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun b => by rw [Quotient.eq, Setoid.comm'])

/-- There are finitely many equivalence relations on `α` exactly when `α` is finite. -/
@[simp]
theorem finite_iff : Finite (Setoid α) ↔ Finite α := by
  classical
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain hα | ⟨⟨b⟩⟩ := isEmpty_or_nonempty α
  · infer_instance
  exact Finite.of_injective _ (pairSetoid_injective b)

/-- If the lattice of equivalence relations on `α` is locally finite, then `α` is finite. -/
theorem finite_of_locallyFiniteOrder [LocallyFiniteOrder (Setoid α)] : Finite α :=
  finite_iff.1 Finite.of_locallyFiniteOrder_of_boundedOrder

/-- An equivalence relation with finitely many classes is the kernel of a map into a finite type
`β` exactly when it has at most `Nat.card β` classes. -/
theorem exists_ker_eq_iff_card_quotient_le {β : Type*} {r : Setoid α} [Finite (Quotient r)]
    [Finite β] :
    (∃ c : α → β, ker c = r) ↔ Nat.card (Quotient r) ≤ Nat.card β := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Nat.card_congr (quotientKerEquivRange c)]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  · intro h
    have := Fintype.ofFinite (Quotient r)
    have := Fintype.ofFinite β
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    refine ⟨e ∘ Quotient.mk r, ext fun x y ↦ ?_⟩
    rw [ker_def, Function.comp_apply, Function.comp_apply, e.injective.eq_iff, Quotient.eq]

end Setoid
