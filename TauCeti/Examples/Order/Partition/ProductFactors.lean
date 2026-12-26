/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Order.Partition.ProductFactors
import Mathlib.Order.Fin.Tuple

/-!
# Examples: products of partition lattices and their factors

Let `Π_n` be the lattice of partitions of `Fin n`. By `TauCeti.multiset_eq_of_orderIso_pi`, a
product of lattices `Π_n` determines its factors if they are positive and their sum is known. The
examples show that `Π_2 × Π_2` and `Π_3 × Π_1` are not isomorphic, and that neither hypothesis can
be dropped: `Π_2 × Π_1` and `Π_2 × Π_0` are both isomorphic to `Π_2`.
-/

public section

open Finset

namespace TauCeti.Examples.ProductFactors

/-- `Π_2 × Π_2` and `Π_3 × Π_1` are not isomorphic, although `2 + 2 = 3 + 1`. -/
example : IsEmpty (((j : Fin 2) → Finpartition (univ : Finset (Fin (![2, 2] j)))) ≃o
    ((j : Fin 2) → Finpartition (univ : Finset (Fin (![3, 1] j))))) :=
  ⟨fun e => absurd
    (multiset_eq_of_orderIso_pi ![2, 2] ![3, 1] (by decide) (by decide) (by decide) e) (by decide)⟩

/-- A factor `Π_a` with `a ≤ 1` can be dropped from `Π_2 × Π_a`. -/
theorem nonempty_orderIso_of_le_one {a : ℕ} (ha : a ≤ 1) :
    Nonempty (((j : Fin 2) → Finpartition (univ : Finset (Fin (![2, a] j)))) ≃o
      (Fin 1 → Finpartition (univ : Finset (Fin 2)))) := by
  have : Subsingleton (Finpartition (univ : Finset (Fin a))) := by
    refine ⟨fun P Q => ?_⟩
    have hbot (P : Finpartition (univ : Finset (Fin a))) : P = ⊥ :=
      Finpartition.eq_bot_iff_forall_card_eq_one.2 fun B hB => by
        have := card_pos.2 (P.nonempty_of_mem_parts hB)
        have := card_le_univ B
        rw [Fintype.card_fin] at this
        omega
    rw [hbot P, hbot Q]
  let _ : Unique (Finpartition (univ : Finset (Fin a))) := uniqueOfSubsingleton ⊥
  exact ⟨(OrderIso.piFinTwoIso _).trans ((OrderIso.prodUnique
    (Finpartition (univ : Finset (Fin 2))) (Finpartition (univ : Finset (Fin a)))).trans
    (OrderIso.funUnique (Fin 1) _).symm)⟩

/-- The hypothesis on the sums is needed: `Π_2 × Π_1` and `Π_2` are isomorphic, and their factors
are positive. -/
example : Nonempty (((j : Fin 2) → Finpartition (univ : Finset (Fin (![2, 1] j)))) ≃o
    (Fin 1 → Finpartition (univ : Finset (Fin 2)))) :=
  nonempty_orderIso_of_le_one le_rfl

/-- Positivity is needed: `Π_2 × Π_0` and `Π_2` are isomorphic, and `2 + 0 = 2`. -/
example : Nonempty (((j : Fin 2) → Finpartition (univ : Finset (Fin (![2, 0] j)))) ≃o
    (Fin 1 → Finpartition (univ : Finset (Fin 2)))) :=
  nonempty_orderIso_of_le_one zero_le_one

end TauCeti.Examples.ProductFactors
