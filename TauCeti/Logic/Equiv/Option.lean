/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Option
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Finite.Equiv

/-!
# Extending a matching of the complements of two points

A relation between two index types that holds along an equivalence of the complements of two
points, and also holds at those two points, is realised by an equivalence of the whole types
(`Equiv.exists_equiv_forall_of_equiv_subtype_ne`).

Conversely, an equivalence sending one point to another restricts to an equivalence of their
complements, so between two types with `m + 1` elements there are `m!` equivalences sending a given
point to a given point (`Nat.card_subtype_equiv_apply_eq`).
-/

public section

namespace Equiv

/-- A relation `R` between two types that holds along an equivalence of the complements of `i₀`
and `j₀` and also holds at `i₀, j₀` is realised by an equivalence of the whole types. -/
theorem exists_equiv_forall_of_equiv_subtype_ne {ι κ : Type*}
    {R : ι → κ → Prop} {i₀ : ι} {j₀ : κ} (e : {i // i ≠ i₀} ≃ {j // j ≠ j₀}) (h₀ : R i₀ j₀)
    (h : ∀ i : {i // i ≠ i₀}, R i (e i)) : ∃ e' : ι ≃ κ, ∀ i, R i (e' i) := by
  classical
  refine ⟨(Equiv.optionSubtypeNe i₀).symm.trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe j₀)), fun i ↦ ?_⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · have hnone : ((Equiv.optionSubtypeNe i).symm.trans
        ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe j₀))) i = j₀ := by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
      rfl
    rwa [hnone]
  · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hi,
      Equiv.optionCongr_apply, Option.map_some, Equiv.optionSubtypeNe_some]
    exact h ⟨i, hi⟩

end Equiv

/-- Between two finite types of the same cardinality, the equivalences sending `a` to `b` are
counted by the factorial of the number of remaining points. -/
theorem Nat.card_subtype_equiv_apply_eq {α β : Type*} [Finite α]
    (hαβ : Nat.card α = Nat.card β) (a : α) (b : β) :
    Nat.card {e : α ≃ β // e a = b} = (Nat.card α - 1).factorial := by
  have : Nonempty α := ⟨a⟩
  have : Finite β := Nat.finite_of_card_ne_zero (hαβ ▸ Nat.card_pos.ne')
  simpa using Nat.card_subtype_equiv_forall_apply_eq hαβ
    (Function.injective_of_subsingleton fun _ : Unit ↦ a)
    (Function.injective_of_subsingleton fun _ : Unit ↦ b)
