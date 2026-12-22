/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
public import TauCeti.Combinatorics.Enumerative.Stirling.Bell
public import TauCeti.Data.Setoid.Finite
public import TauCeti.Order.Partition.Setoid

/-!
# Equivalence relations are counted by Stirling and Bell numbers

On a finite type `α` with `m = Nat.card α` elements, the equivalence relations with exactly `j`
classes number `S(m, j)`, the Stirling number of the second kind `Nat.stirlingSecond m j`; those
with at most `n` classes number `∑_{j ≤ n} S(m, j)`; and all of them number the Bell number
`B(m) = Nat.bell m`. Combined with `Nat.sum_range_stirlingSecond_eq_bell_iff`, the equivalence
relations with at most `n` classes are all of them exactly when `m ≤ n`.

An equivalence relation is the same as a partition of `α` into its classes
(`Finpartition.equivSetoid`), so this is `Finset.card_finpartition_filter_card_parts` read on
equivalence relations. That is the form needed when set partitions index the equality patterns
`Setoid.ker` of tuples: a tuple with values in an `n`-element type has an equality pattern with at
most `n` classes.

## Main results

* `Setoid.card_subtype_card_quotient_eq_stirlingSecond`: `S(m, j)` relations with `j` classes.
* `Setoid.card_subtype_card_quotient_le_eq_sum_stirlingSecond`: `∑_{j ≤ n} S(m, j)` relations
  with at most `n` classes.
* `Setoid.card_eq_bell`: `B(m)` relations in all.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., §6.1.
-/

public section

open Finset

namespace Setoid

variable (α : Type*) [Finite α]

/-- **Stirling numbers count equivalence relations.** On a finite type `α`, the equivalence
relations with exactly `j` classes number `S(Nat.card α, j)`, the Stirling number of the second
kind. -/
theorem card_subtype_card_quotient_eq_stirlingSecond (j : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) = j} = Nat.stirlingSecond (Nat.card α) j := by
  classical
  have := Fintype.ofFinite α
  -- Transport the count of partitions of `univ` into `j` parts along `Finpartition.equivSetoid`.
  let e : {P : Finpartition (univ : Finset α) // #P.parts = j} ≃
      {r : Setoid α // Nat.card (Quotient r) = j} :=
    Finpartition.equivSetoid.subtypeEquiv fun P => by
      rw [Finpartition.card_quotient_equivSetoid]
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_finpartition_filter_card_parts, card_univ, Nat.card_eq_fintype_card]

/-- On a finite type `α`, the equivalence relations with at most `n` classes number
`∑_{j ≤ n} S(Nat.card α, j)`. -/
theorem card_subtype_card_quotient_le_eq_sum_stirlingSecond (n : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) ≤ n} =
      ∑ j ∈ range (n + 1), Nat.stirlingSecond (Nat.card α) j := by
  classical
  have := Fintype.ofFinite (Setoid α)
  simp_rw [← card_subtype_card_quotient_eq_stirlingSecond, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun r : Setoid α => Nat.card (Quotient r))
    (t := range (n + 1)) fun r hr => by simpa [Nat.lt_succ_iff] using hr]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun r _ => ?_)
  exact and_iff_right_of_imp fun h => h ▸ Nat.lt_succ_iff.1 (mem_range.1 hj)

/-- **Bell numbers count equivalence relations.** On a finite type `α`, the equivalence
relations number `B(Nat.card α)`, the Bell number. -/
theorem card_eq_bell : Nat.card (Setoid α) = Nat.bell (Nat.card α) := by
  have h (r : Setoid α) : Nat.card (Quotient r) ≤ Nat.card α :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  rw [← Nat.sum_range_stirlingSecond_eq_bell le_rfl,
    ← card_subtype_card_quotient_le_eq_sum_stirlingSecond,
    Nat.card_congr (Equiv.subtypeUnivEquiv h)]

end Setoid
