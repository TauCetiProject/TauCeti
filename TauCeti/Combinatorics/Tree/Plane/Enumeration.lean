/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.Enumerative.StarsAndBars
public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Combinatorics.Tree.Plane.Vervaat

/-!
# Enumeration of plane trees

This module counts finite rooted plane trees with ordered children by their number of vertices.
Labels do not create additional shapes: the count is stated for `PlaneTree Unit`. Positivity of
the size is essential, since there are no trees of size zero whereas `catalan 0 = 1`.

The proof uses the marked-word bijection `PlaneTree.markedTreeEquivRotatedDegrees` and the
stars-and-bars count `List.card_length_sum_eq_choose` for the resulting degree words.
Multiplication by the positive size is cancelled after applying the originating Mathlib result
`succ_mul_catalan_eq_centralBinom`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Remark 2.2, p. 5, and the marked-word argument in the
  proof of Theorem 14.5, pp. 63–64.
-/

public section

namespace TauCeti.PlaneTree

/-- There are `catalan (n - 1)` plane trees with `n` vertices when `1 ≤ n`.
The `Unit` labels record that only ordered tree shapes are counted. -/
theorem card_planeTree_size {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {t : PlaneTree Unit // t.size = n} = catalan (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcard :
      Nat.card {t : PlaneTree Unit // t.size = k + 1} * (k + 1) = k.centralBinom := by
    calc
      _ = Nat.card ({t : PlaneTree Unit // t.size = k + 1} × Fin (k + 1)) := by
        rw [Nat.card_prod, Nat.card_fin]
      _ = Nat.card {w : List ℕ // w.length = k + 1 ∧ w.sum + 1 = k + 1} :=
        Nat.card_congr (markedTreeEquivRotatedDegrees (k + 1))
      _ = Nat.card {w : List ℕ // w.length = k + 1 ∧ w.sum = k} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquivRight fun w => by
          constructor <;> rintro ⟨hl, hs⟩ <;> exact ⟨hl, by omega⟩
      _ = ((k + 1) + k - 1).choose k := List.card_length_sum_eq_choose (k + 1) k
      _ = k.centralBinom := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        congr 1
        omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  simp only [Nat.succ_sub_one]
  calc
    _ = k.centralBinom := hcard
    _ = (k + 1) * catalan k := (succ_mul_catalan_eq_centralBinom k).symm
    _ = catalan k * (k + 1) := Nat.mul_comm (k + 1) (catalan k)

end TauCeti.PlaneTree
