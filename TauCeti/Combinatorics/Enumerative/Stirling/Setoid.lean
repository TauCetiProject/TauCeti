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
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Combinatorics.Enumerative.Stirling.Surjection
import TauCeti.Data.Finite.Equiv
import TauCeti.Data.Setoid.Basic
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

* `Setoid.card_subtype_card_quotient_eq_stirlingSecond`: a finite type `α` has `S(#α, j)`
  equivalence relations with exactly `j` classes.
* `Setoid.card_subtype_card_quotient_le_eq_sum_stirlingSecond`: it has `∑_{j ≤ n} S(#α, j)`
  equivalence relations with at most `n` classes.
* `Setoid.sum_apply_card_quotient`: a sum over the equivalence relations on `α` of a function `f`
  of the number of classes is `∑_{j ≤ #α} S(#α, j) f(j)`.
* `Nat.card_setoid`: it has `B(#α)` equivalence relations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9 (the Twelvefold Way, entries 7 and 9, and the Bell numbers).
-/

public section

open Finset Function

namespace Setoid

/-- **Equivalence relations with `j` classes** (Stanley, §1.9, the Twelvefold Way, entry 9):
a finite type `α` has `S(#α, j)` equivalence relations with exactly `j` classes. -/
theorem card_subtype_card_quotient_eq_stirlingSecond (α : Type*) [Finite α] (j : ℕ) :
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
      (surjectiveKerEqEquiv r)), Nat.card_equiv, Nat.card_fin]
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
theorem card_subtype_card_quotient_le_eq_sum_stirlingSecond (α : Type*) [Finite α] (n : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) ≤ n} =
      ∑ j ∈ range (n + 1), Nat.stirlingSecond (Nat.card α) j := by
  classical
  have := Fintype.ofFinite (Setoid α)
  simp_rw [← card_subtype_card_quotient_eq_stirlingSecond, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simpa only [mem_range, Nat.lt_succ_iff] using (sum_card_fiberwise_eq_card_filter univ
    (range (n + 1)) fun r : Setoid α ↦ Nat.card (Quotient r)).symm

/-- The sum over the equivalence relations `r` on a finite type `α` of a function `f` of the number
of classes of `r` is `∑_{j ≤ #α} S(#α, j) f(j)`. -/
theorem sum_apply_card_quotient {M : Type*} [AddCommMonoid M] (α : Type*)
    [Fintype (Setoid α)] (f : ℕ → M) :
    ∑ r : Setoid α, f (Nat.card (Quotient r)) =
      ∑ j ∈ range (Nat.card α + 1), Nat.stirlingSecond (Nat.card α) j • f j := by
  have := finite_iff.1 (Finite.of_fintype (Setoid α))
  rw [← TauCeti.sum_card_filter_nsmul_eq_sum_comp (t := range (Nat.card α + 1)) fun r _ ↦
    mem_range_succ_iff.2 (Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r)))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← card_subtype_card_quotient_eq_stirlingSecond, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end Setoid

/-- **Bell numbers count equivalence relations** (Stanley, §1.9): a finite type `α` has `B(#α)`
equivalence relations. -/
theorem Nat.card_setoid (α : Type*) [Finite α] : Nat.card (Setoid α) = Nat.bell (Nat.card α) := by
  rw [Nat.bell_eq_sum_stirlingSecond, ← Setoid.card_subtype_card_quotient_le_eq_sum_stirlingSecond,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun r ↦
      Nat.card_le_card_of_surjective _ Quotient.mk_surjective)]
