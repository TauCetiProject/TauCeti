/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Combinatorics.Tree.Plane.Vervaat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# Enumeration of plane trees

This module counts finite rooted plane trees with ordered children by their number of vertices.
Labels do not create additional shapes: the count is stated for `PlaneTree Unit`. Positivity of
the size is essential, since there are no trees of size zero whereas `catalan 0 = 1`.

The proof uses the marked-word bijection `PlaneTree.markedTreeEquivRotatedDegrees`. Fixed-length
natural-number words are converted to finite functions by the vector and subtype equivalences;
stars and bars then counts words of a fixed sum through `Sym.equivNatSumOfFintype` and
`Sym.card_sym_eq_choose`. Multiplication by the positive size is cancelled after applying
`succ_mul_catalan_eq_centralBinom`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Remark 2.2, p. 5, and the marked-word argument in the
  proof of Theorem 14.5, pp. 63–64.
-/

public section

namespace TauCeti.PlaneTree

/-- The natural equivalence between natural-number words of length `n` and sum `m` and functions
on `Fin n` with the same sum. The forward map is indexed lookup; the inverse is `List.ofFn`. -/
private noncomputable def natWordEquivNatSum (n m : ℕ) :
    {w : List ℕ // w.length = n ∧ w.sum = m} ≃ {P : Fin n → ℕ // ∑ i, P i = m} :=
  (((Equiv.vectorEquivFin ℕ n).symm.subtypeEquiv
    (p := fun x => (∑ i, x i) = m)
    (q := fun x : List.Vector ℕ n => x.val.sum = m) (fun x => by
      change ((∑ i, x i) = m) ↔ (List.Vector.ofFn x).toList.sum = m
      rw [List.Vector.toList_ofFn, List.sum_ofFn])).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : List ℕ => x.length = n)
      (fun x => x.sum = m))).symm

/-- Stars and bars counts natural-number words of length `n` and sum `m`. -/
private theorem card_natWord (n m : ℕ) :
    Nat.card {w : List ℕ // w.length = n ∧ w.sum = m} = Nat.choose (n + m - 1) m := by
  calc
    _ = Nat.card {P : Fin n → ℕ // ∑ i, P i = m} :=
      Nat.card_congr (natWordEquivNatSum n m)
    _ = Nat.card (Sym (Fin n) m) :=
      Nat.card_congr (Sym.equivNatSumOfFintype (Fin n) m).symm
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- There are `catalan (n - 1)` plane trees with `n` vertices when `1 ≤ n`.
The `Unit` labels record that only ordered tree shapes are counted. -/
theorem card_planeTree_size {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {t : PlaneTree Unit // t.size = n} = catalan (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcard :
      Nat.card {t : PlaneTree Unit // t.size = k + 1} * (k + 1) = (k + k).choose k := by
    calc
      _ = Nat.card ({t : PlaneTree Unit // t.size = k + 1} × Fin (k + 1)) := by
        rw [Nat.card_prod, Nat.card_fin]
      _ = Nat.card {w : List ℕ // w.length = k + 1 ∧ w.sum + 1 = k + 1} :=
        Nat.card_congr (markedTreeEquivRotatedDegrees (k + 1))
      _ = Nat.card {w : List ℕ // w.length = k + 1 ∧ w.sum = k} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquivRight fun w => by
          constructor <;> rintro ⟨hl, hs⟩ <;> exact ⟨hl, by omega⟩
      _ = ((k + 1) + k - 1).choose k := card_natWord (k + 1) k
      _ = (k + k).choose k := by congr 1; omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  simp only [Nat.succ_sub_one]
  rw [hcard, Nat.mul_comm, succ_mul_catalan_eq_centralBinom, Nat.centralBinom, two_mul]

end TauCeti.PlaneTree
