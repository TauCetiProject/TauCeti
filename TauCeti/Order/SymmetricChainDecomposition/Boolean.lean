/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.FinTwo
public import TauCeti.Order.SymmetricChainDecomposition.ProductOfChains
public import Mathlib.Data.Finset.Grade

/-!
# The Boolean symmetric chain decomposition

The Boolean decomposition is the de Bruijn–Tengbergen–Kruyswijk decomposition of binary vectors,
transported to subsets by their characteristic functions. The order of coordinates is fixed by
`Fin n`, so this specifies a particular decomposition, rather than merely proving existence.
Its parts are saturated chains of total rank `n`: each chain's endpoint grades sum to `n`.
Their number is `n.choose (n / 2)`.

## References

* N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk, *On the set of divisors of a
  number*, Nieuw Arch. Wiskunde (2) 23 (1951), 191–193.
-/

public section

open Finset

namespace TauCeti

/-- The Boolean symmetric chain decomposition, obtained from the fixed hook construction on
binary vectors in the coordinate order `0, …, n - 1`. -/
def booleanDecomposition (n : ℕ) : Finpartition (univ : Finset (Finset (Fin n))) :=
  ((deBruijnTengbergenKruyswijk n fun _ ↦ 1).copy
    (image_univ_equiv finTwoOrderIso.toEquiv).symm).comap finTwoOrderIso.toEquiv

/-- Subsets share a part of the Boolean decomposition precisely when their characteristic
vectors share a part of the binary product decomposition. -/
@[simp] theorem mem_part_booleanDecomposition {n : ℕ} {s t : Finset (Fin n)} :
    t ∈ (booleanDecomposition n).part s ↔
      finTwoOrderIso t ∈ (deBruijnTengbergenKruyswijk n fun _ ↦ 1).part
        (finTwoOrderIso s) := by
  rw [booleanDecomposition, Finpartition.part_comap_copy_equiv, mem_map_equiv]
  -- The binary product uses `Fin (1 + 1)`, definitionally equal to `Fin 2`.
  simp only [Equiv.symm_symm, OrderIso.coe_toEquiv]

/-- The Boolean decomposition is a symmetric chain decomposition of total rank `n`. -/
theorem isSymmetricChainDecomposition_booleanDecomposition (n : ℕ) :
    (booleanDecomposition n).IsSymmetricChainDecomposition n := by
  have h := (isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk n fun _ ↦ 1).comap_orderIso
    finTwoOrderIso (fun s ↦ by
      simpa only [Pi.grade_eq_sum, Fin.grade_eq_val, Finset.grade_eq] using sum_finTwoOrderIso s)
  simpa only [Finset.sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one,
    booleanDecomposition] using h

/-- A part of the Boolean decomposition has the same size as its binary-vector part. -/
theorem _root_.Finset.card_part_booleanDecomposition {n : ℕ} (s : Finset (Fin n)) :
    #((booleanDecomposition n).part s) =
      #((deBruijnTengbergenKruyswijk n fun _ ↦ 1).part (finTwoOrderIso s)) := by
  rw [booleanDecomposition, Finpartition.part_comap_copy_equiv, card_map]
  simp only [OrderIso.coe_toEquiv]

/-- The Boolean decomposition has one part for each subset in the middle level. -/
theorem card_parts_booleanDecomposition (n : ℕ) :
    #(booleanDecomposition n).parts = n.choose (n / 2) := by
  rw [(isSymmetricChainDecomposition_booleanDecomposition n).card_parts]
  have hlevel : (univ.filter fun s : Finset (Fin n) ↦ grade ℕ s = n / 2) =
      (univ.filter fun s : Finset (Fin n) ↦ #s = n / 2) := by
    exact filter_congr fun s _ ↦ by rw [Finset.grade_eq]
  rw [hlevel, ← Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]

end TauCeti
