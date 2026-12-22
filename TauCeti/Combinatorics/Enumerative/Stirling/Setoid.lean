/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Data.Setoid.Finite
import TauCeti.Order.Partition.Setoid

/-!
# Equivalence relations are counted by Stirling and Bell numbers

On a finite type `α` with `m` elements, the equivalence relations with exactly `j` classes number
`S(m, j)`, the Stirling number of the second kind `Nat.stirlingSecond m j`
(`Setoid.card_subtype_card_quotient_eq`). Hence those with at most `n` classes number
`∑_{j ≤ n} S(m, j)` (`Setoid.card_subtype_card_quotient_le`), and all of them number the Bell
number `B(m)` (`Nat.card_setoid`). The partial sum is `B(m)` exactly when `m ≤ n`
(`Nat.sum_range_stirlingSecond_eq_bell_iff`), since an equivalence relation on `α` has at most
`m` classes and the discrete one has `m`.

The equivalence relations are the partitions of `α` (`Finpartition.equivSetoid`), whose count by
number of parts is `Finset.card_finpartition_filter_card_parts`.

Equivalence relations with a bounded number of classes index, for example, the equality patterns
of tuples with values in a set of `n` labels: the pattern of a tuple is the kernel of the tuple,
and a relation is such a kernel exactly when it has at most `n` classes.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9, the Twelvefold Way, entries 9–10, p. 75.
-/

public section

open Finset

namespace Setoid

variable (α : Type*) [Finite α]

/-- On a finite type with `m` elements, the equivalence relations with exactly `j` classes number
`S(m, j)`, the Stirling number of the second kind. -/
theorem card_subtype_card_quotient_eq (j : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) = j} = (Nat.card α).stirlingSecond j := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card (α := α), ← card_univ, ← card_finpartition_filter_card_parts,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Finpartition.equivSetoid.subtypeEquiv fun P => by
    rw [Finpartition.card_quotient_equivSetoid]).symm

/-- On a finite type with `m` elements, the equivalence relations with at most `n` classes number
`∑_{j ≤ n} S(m, j)`. -/
theorem card_subtype_card_quotient_le (n : ℕ) :
    Nat.card {r : Setoid α // Nat.card (Quotient r) ≤ n} =
      ∑ j ∈ range (n + 1), (Nat.card α).stirlingSecond j := by
  classical
  have := Fintype.ofFinite (Setoid α)
  simp_rw [← card_subtype_card_quotient_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun r : Setoid α => Nat.card (Quotient r))
    (t := range (n + 1)) fun r hr => by simpa [Nat.lt_succ_iff] using hr]
  refine sum_congr rfl fun j hj => congrArg card ?_
  rw [filter_filter]
  exact filter_congr fun r _ =>
    and_iff_right_of_imp fun h => h ▸ Nat.lt_succ_iff.1 (mem_range.1 hj)

end Setoid

/-- On a finite type with `m` elements, the equivalence relations number the Bell number
`B(m)`. -/
theorem Nat.card_setoid (α : Type*) [Finite α] : Nat.card (Setoid α) = (Nat.card α).bell := by
  rw [← sum_range_stirlingSecond_eq_bell le_rfl, ← Setoid.card_subtype_card_quotient_le]
  -- Every equivalence relation on `α` has at most `Nat.card α` classes.
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun r =>
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective)).symm
