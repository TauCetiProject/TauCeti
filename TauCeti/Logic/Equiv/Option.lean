/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Option
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

/-!
# Extending equivalences and injections by one point

A relation between two index types that holds along an equivalence of the complements of two
points, and also holds at those two points, is realised by an equivalence of the whole types
(`Equiv.exists_equiv_forall_of_equiv_subtype_ne`).

An injection `e : κ → ι` that misses exactly one point extends to an equivalence `Option κ ≃ ι`
(`Function.Injective.exists_equiv_option_of_range_eq`,
`Function.Injective.exists_equiv_option_of_card_eq_succ`).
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

/-- An injection that misses exactly the point `i` extends to an equivalence from `Option κ` which
sends `none` to `i`. -/
theorem _root_.Function.Injective.exists_equiv_option_of_range_eq {ι κ : Type*} {e : κ → ι}
    (he : Function.Injective e) {i : ι} (hi : Set.range e = {i}ᶜ) :
    ∃ f : Option κ ≃ ι, f ∘ some = e ∧ f none = i := by
  classical
  let g : κ ≃ {j // j ≠ i} := (ofInjective e he).trans (subtypeEquivRight (by simp [hi]))
  exact ⟨((optionSubtype i).symm g).val, by funext a; simp [g], ((optionSubtype i).symm g).property⟩

/-- An injection from `κ` to a finite type with one element more than `κ` extends to an equivalence
from `Option κ`. -/
theorem _root_.Function.Injective.exists_equiv_option_of_card_eq_succ {ι κ : Type*} {e : κ → ι}
    (he : Function.Injective e) (h : Nat.card ι = Nat.card κ + 1) :
    ∃ f : Option κ ≃ ι, f ∘ some = e := by
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  have hcompl : (Set.range e)ᶜ.ncard = 1 := by
    rw [Set.ncard_compl, Set.ncard_range_of_injective he, h, Nat.add_sub_cancel_left]
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hcompl
  obtain ⟨f, hf, -⟩ := he.exists_equiv_option_of_range_eq (compl_eq_comm.mp hi).symm
  exact ⟨f, hf⟩

end Equiv
