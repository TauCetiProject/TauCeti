/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Combinatorics.Enumerative.Stirling.Surjection
import TauCeti.Data.Setoid.Finite

/-!
# Equivalence relations counted by Stirling and Bell numbers

An equivalence relation on a finite type `α` is a set partition of `α`, its classes being the
blocks. This file counts them: the equivalence relations with exactly `j` classes number
`S(#α, j)`, the Stirling number of the second kind `Nat.stirlingSecond`; those with at most `n`
classes number `∑_{j ≤ n} S(#α, j)`; and all of them number the Bell number `B(#α)`.
With `Nat.sum_range_stirlingSecond_eq_bell_iff`, the count with at most `n` classes is `B(#α)`
exactly when `#α ≤ n`.

Equivalence relations with a bounded number of classes index, for instance, the equality
patterns of tuples with values in an `n`-element set: such a pattern is the kernel of a tuple, and
an equivalence relation is the kernel of a map into an `n`-element set exactly when it has at
most `n` classes. Counting them counts the patterns.

The count goes through surjections. A surjection `f : α → β` is its kernel `ker f` together with
the bijection `Quotient (ker f) ≃ β` it induces (`Setoid.surjectiveKerEqEquiv`). So the
surjections onto a `j`-element type number `j!` times the equivalence relations with `j` classes,
and they number `j! S(#α, j)` by `TauCeti.card_surjective_eq_factorial_mul_stirlingSecond`.

## Main declarations

* `Setoid.surjectiveKerEqEquiv`: the surjections `α → β` with kernel `r` correspond to the
  bijections `Quotient r ≃ β`.
* `Setoid.card_subtype_card_quotient_eq`: a finite type `α` has `S(#α, j)` equivalence relations
  with exactly `j` classes.
* `Setoid.card_subtype_card_quotient_le`: it has `∑_{j ≤ n} S(#α, j)` equivalence relations with
  at most `n` classes.
* `Nat.card_setoid`: it has `B(#α)` equivalence relations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9 (the Twelvefold Way, entries 7 and 9, and the Bell numbers).
-/

public section

open Finset Function

namespace Setoid

variable {α β : Type*}

/-- The surjections `α → β` with kernel `r` correspond to the bijections `Quotient r ≃ β`: such a
surjection factors through the quotient map of `r` by a bijection, and conversely a bijection
composed with the quotient map is a surjection with kernel `r`. -/
noncomputable def surjectiveKerEqEquiv (r : Setoid α) :
    {f : α → β // Surjective f ∧ ker f = r} ≃ (Quotient r ≃ β) where
  toFun f := Equiv.ofBijective (Quotient.lift f.val fun a b (hab : r a b) ↦ by
      rwa [← f.property.2] at hab)
    ⟨(lift_injective_iff_ker_eq_of_le _).2 f.property.2, fun b ↦
      (f.property.1 b).elim fun a ha ↦ ⟨Quotient.mk r a, ha⟩⟩
  invFun e := ⟨e ∘ Quotient.mk r, e.surjective.comp Quotient.mk_surjective,
    Setoid.ext fun a b ↦ by simp [ker_def, Quotient.eq]⟩
  left_inv _ := rfl
  right_inv e := Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- The bijection induced by a surjection `f` sends the class of `a` to `f a`. -/
@[simp]
theorem surjectiveKerEqEquiv_apply_mk (r : Setoid α)
    (f : {f : α → β // Surjective f ∧ ker f = r}) (a : α) :
    surjectiveKerEqEquiv r f (Quotient.mk r a) = f.val a :=
  (rfl)

/-- The surjection attached to a bijection `e : Quotient r ≃ β` is `e` after the quotient map. -/
@[simp]
theorem coe_surjectiveKerEqEquiv_symm_apply (r : Setoid α) (e : Quotient r ≃ β) :
    ((surjectiveKerEqEquiv r).symm e : α → β) = e ∘ Quotient.mk r :=
  (rfl)

/-- **Equivalence relations with `j` classes** (Stanley, §1.9, the Twelvefold Way, entry 9):
a finite type `α` has `S(#α, j)` equivalence relations with exactly `j` classes. -/
theorem card_subtype_card_quotient_eq (α : Type*) [Finite α] (j : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) = j} =
      Nat.stirlingSecond (Nat.card α) j := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite (Setoid α)
  -- A relation with `j` classes is the kernel of `j!` surjections onto `Fin j`, any other of none.
  have hfib (r : Setoid α) :
      Nat.card {f : {f : α → Fin j // Surjective f} // ker f.val = r} =
        if Nat.card (Quotient r) = j then j.factorial else 0 := by
    rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ (ker · = r)).trans
      (surjectiveKerEqEquiv r))]
    split_ifs with hr
    · have := Fintype.ofFinite (Quotient r)
      rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq (by
        rw [← Nat.card_eq_fintype_card, hr])), ← Nat.card_eq_fintype_card, hr]
    · exact Nat.card_eq_zero.2 <| Or.inl ⟨fun e ↦ hr (by rw [Nat.card_congr e, Nat.card_fin])⟩
  -- Group the surjections onto `Fin j` by their kernels.
  have hsurj := TauCeti.card_surjective_eq_factorial_mul_stirlingSecond α (Fin j)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun f : {f : α → Fin j // Surjective f} ↦ ker f.val),
    Nat.card_sigma] at hsurj
  simp_rw [hfib] at hsurj
  rw [← sum_filter, sum_const, smul_eq_mul, Fintype.card_fin, Fintype.card_eq_nat_card,
    mul_comm] at hsurj
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.eq_of_mul_eq_mul_left j.factorial_pos hsurj

/-- **Equivalence relations with at most `n` classes** (Stanley, §1.9, the Twelvefold Way,
entry 7): a finite type `α` has `∑_{j ≤ n} S(#α, j)` equivalence relations with at most `n`
classes. -/
theorem card_subtype_card_quotient_le (α : Type*) [Finite α] (n : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) ≤ n} =
      ∑ j ∈ range (n + 1), Nat.stirlingSecond (Nat.card α) j := by
  classical
  have := Fintype.ofFinite (Setoid α)
  simp_rw [← card_subtype_card_quotient_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun r : Setoid α ↦ Nat.card (Quotient r))
    (t := range (n + 1)) fun r hr ↦ by simpa [Nat.lt_succ_iff] using hr]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun r _ ↦ ?_)
  have := mem_range.1 hj
  constructor
  · exact fun h ↦ h.2
  · rintro rfl
    exact ⟨by omega, rfl⟩

end Setoid

/-- **Bell numbers count equivalence relations** (Stanley, §1.9): a finite type `α` has `B(#α)`
equivalence relations. -/
theorem Nat.card_setoid (α : Type*) [Finite α] : Nat.card (Setoid α) = Nat.bell (Nat.card α) := by
  rw [Nat.bell_eq_sum_stirlingSecond, ← Setoid.card_subtype_card_quotient_le,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun r ↦
      Nat.card_le_card_of_surjective _ Quotient.mk_surjective)]
