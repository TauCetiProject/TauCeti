/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

/-!
# Counting equivalences between finite types

Two finite types of the same cardinality `n` have `n!` equivalences between them, and two finite
types of different cardinalities have none (`Nat.card_equiv`).

If `k` of the values of an equivalence are prescribed, at distinct points and with distinct values,
then the remaining points can be matched arbitrarily, so there are `(n - k)!` equivalences with
these values (`Nat.card_subtype_equiv_forall_apply_eq`). In particular there are `(n - 1)!`
equivalences sending a given point to a given point (`Nat.card_subtype_equiv_apply_eq`).
-/

public section

namespace Nat

/-- Two finite types `α` and `β` have `#β!` equivalences between them if they have the same
cardinality, and none otherwise. -/
theorem card_equiv (α β : Type*) [Finite α] [Finite β] :
    Nat.card (α ≃ β) = if Nat.card α = Nat.card β then (Nat.card β).factorial else 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  split_ifs with h
  · simp only [Nat.card_eq_fintype_card] at h ⊢
    rw [Fintype.card_equiv (Fintype.equivOfCardEq h), h]
  · exact Nat.card_eq_zero.2 <| Or.inl ⟨fun e ↦ h (Nat.card_congr e)⟩

/-- Let `α` and `β` be finite types of the same cardinality. If the points `a i` of `α` are distinct
and the points `b i` of `β` are distinct, then the equivalences `α ≃ β` sending `a i` to `b i` for
every `i` are counted by the factorial of the number of remaining points. -/
theorem card_subtype_equiv_forall_apply_eq {ι α β : Type*} [Finite α] [Finite β]
    (hαβ : Nat.card α = Nat.card β) {a : ι → α} {b : ι → β} (ha : Function.Injective a)
    (hb : Function.Injective b) :
    Nat.card {e : α ≃ β // ∀ i, e (a i) = b i} = (Nat.card α - Nat.card ι).factorial := by
  classical
  let e₀ : Set.range a ≃ Set.range b := (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)
  -- An equivalence with the prescribed values is one between the complements of the two ranges.
  let E : {e : α ≃ β // ∀ i, e (a i) = b i} ≃ (↥(Set.range a)ᶜ ≃ ↥(Set.range b)ᶜ) :=
    (Equiv.subtypeEquivRight fun e ↦ by simp [e₀]).trans (Equiv.Set.compl e₀)
  have hca := Set.ncard_compl (Set.range a)
  have hcb := Set.ncard_compl (Set.range b)
  rw [Set.ncard_range_of_injective ha] at hca
  rw [Set.ncard_range_of_injective hb] at hcb
  rw [Nat.card_congr E, card_equiv]
  simp [Nat.card_coe_set_eq, hca, hcb, hαβ]

/-- Between two finite types of the same cardinality, the equivalences sending `a` to `b` are
counted by the factorial of the number of remaining points. -/
theorem card_subtype_equiv_apply_eq {α β : Type*} [Finite α]
    (hαβ : Nat.card α = Nat.card β) (a : α) (b : β) :
    Nat.card {e : α ≃ β // e a = b} = (Nat.card α - 1).factorial := by
  have : Nonempty α := ⟨a⟩
  have : Finite β := Nat.finite_of_card_ne_zero (hαβ ▸ Nat.card_pos.ne')
  simpa using card_subtype_equiv_forall_apply_eq hαβ
    (Function.injective_of_subsingleton fun _ : Unit ↦ a)
    (Function.injective_of_subsingleton fun _ : Unit ↦ b)

/-- The points satisfying `p` whose image under `σ` satisfies `q` are as many as the
points satisfying `q` whose preimage satisfies `p`. -/
theorem card_subtype_and_comp_equiv {α β : Type*} (σ : α ≃ β) (p : α → Prop) (q : β → Prop) :
    Nat.card {x : α // p x ∧ q (σ x)} = Nat.card {y : β // q y ∧ p (σ.symm y)} :=
  Nat.card_congr (σ.subtypeEquiv fun x ↦ by simp [and_comm])

/-- The fibre of a pair of Boolean indicators at given Boolean values consists of the points on
which the two predicates take those values. -/
theorem _root_.TauCeti.natCard_fiber_decide_pair {α : Type*} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (b₁ b₂ : Bool) :
    Nat.card {x : α // (decide (p x), decide (q x)) = (b₁, b₂)} =
      Nat.card {x : α // (if b₁ then p x else ¬ p x) ∧ (if b₂ then q x else ¬ q x)} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  cases b₁ <;> cases b₂ <;> simp

/-- A fibre of a pair of propositional indicators at given truth values consists of the points on
which the two predicates take those values. This is the propositional counterpart of
`natCard_fiber_decide_pair`. -/
theorem _root_.TauCeti.natCard_fiber_prop_pair {α : Type*} (p q : α → Prop) (b₁ b₂ : Bool) :
    Nat.card {x : α // (p x, q x) = ((b₁ = true), (b₂ = true))} =
      Nat.card {x : α // (if b₁ then p x else ¬ p x) ∧ (if b₂ then q x else ¬ q x)} := by
  classical
  rw [← TauCeti.natCard_fiber_decide_pair p q b₁ b₂]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  cases b₁ <;> cases b₂ <;> simp [Prod.ext_iff]

end Nat
