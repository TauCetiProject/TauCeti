/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
public import TauCeti.Combinatorics.SimpleGraph.Contract
import TauCeti.Combinatorics.SimpleGraph.Coloring.DeletionContraction
import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Tree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The chromatic polynomial of a cycle

Deleting the edge between `0` and `m` from the cycle `C_{m+1}` on `Fin (m + 1)` leaves the path
`P_{m+1}`, a tree, and contracting that edge gives a graph isomorphic to `C_m`. By
deletion–contraction, `P_{C_{m+1}} = X (X - 1) ^ m - P_{C_m}`, and induction from
`C_2 = K_2` gives `P_{C_n} = (X - 1) ^ n + (-1) ^ n (X - 1)` for `n ≥ 2`.

## Main results

* `SimpleGraph.cycleGraph_deleteEdges_zero_last`: for `m ≠ 1`, deleting the edge `{0, m}` from
  `C_{m+1}` gives the path graph `P_{m+1}`.
* `SimpleGraph.cycleGraphIsoContract`, `SimpleGraph.cycleGraphIsoContract_apply`: `C_m` is
  isomorphic to the contraction of the edge `{0, m}` of `C_{m+1}`, by `i ↦ i`.
* `SimpleGraph.chromaticPolynomial_cycleGraph`: for `n ≥ 2`, the cycle graph `C_n` has chromatic
  polynomial `(X - 1) ^ n + (-1) ^ n (X - 1)`. For `n = 0, 1` the formula fails: there `C_n` has
  chromatic polynomial `1` and `X`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press, 1993, Chapter 9, pp. 65–66.
-/

public section

open Polynomial

namespace SimpleGraph

/-- **Deleting an edge of a cycle leaves a path.** For `m ≠ 1`, removing the edge between `0` and
`m` from the cycle graph on `Fin (m + 1)` gives the path graph `0 - 1 - ⋯ - m`. For `m = 1` the
cycle graph is `K₂` and the deletion is edgeless. -/
theorem cycleGraph_deleteEdges_zero_last {m : ℕ} (hm : m ≠ 1) :
    (cycleGraph (m + 1)).deleteEdges {s(0, Fin.last m)} = pathGraph (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- both graphs live on the one vertex of `Fin 1`
    ext i j
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  ext i j
  rw [deleteEdges_adj, TauCeti.cycleGraph_adj_iff_val (by omega), pathGraph_adj,
    Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
    Fin.val_zero, Fin.val_last]
  omega

/-- The isomorphism from the cycle graph `C_m` on `Fin m` to the contraction of the edge between
`0` and `m` of the cycle graph `C_{m+1}` on `Fin (m + 1)`, sending `i` to `i`. -/
def cycleGraphIsoContract (m : ℕ) :
    cycleGraph m ≃g (cycleGraph (m + 1)).contract 0 (Fin.last m) where
  toFun i := ⟨i.castSucc, i.castSucc_ne_last⟩
  invFun x := x.val.castPred x.property
  left_inv _ := Fin.castPred_castSucc
  right_inv x := Subtype.ext (Fin.castSucc_castPred x.val x.property)
  map_rel_iff' {i j} := by
    by_cases hij : i = j
    · subst hij
      simp only [Equiv.coe_fn_mk, SimpleGraph.irrefl]
    have hm : 2 ≤ m := by
      have := i.isLt
      have := j.isLt
      omega
    simp only [Equiv.coe_fn_mk, contract_adj, ne_eq, Subtype.mk.injEq,
      TauCeti.cycleGraph_adj_iff_val (show m + 1 ≠ 1 by omega),
      TauCeti.cycleGraph_adj_iff_val (show m ≠ 1 by omega), Fin.ext_iff, Fin.val_castSucc,
      Fin.val_zero, Fin.val_last]
    omega

/-- The isomorphism `cycleGraphIsoContract m` sends `i : Fin m` to `i` in `Fin (m + 1)`. -/
@[simp]
theorem cycleGraphIsoContract_apply (m : ℕ) (i : Fin m) :
    (cycleGraphIsoContract m i : Fin (m + 1)) = i.castSucc :=
  (rfl)

/-- **The chromatic polynomial of a cycle** (Biggs, pp. 65–66). For `n ≥ 2`, the cycle graph `C_n`
has chromatic polynomial `(X - 1) ^ n + (-1) ^ n (X - 1)`; for `n = 2` it is `K₂`. -/
theorem chromaticPolynomial_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).chromaticPolynomial = (X - 1) ^ n + (-1) ^ n * (X - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    -- `C₂` is `K₂`, with chromatic polynomial `X (X - 1)`
    have e : cycleGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) := cycleGraph_two_eq_top ▸ Iso.refl
    rw [e.chromaticPolynomial_eq, chromaticPolynomial_top, Nat.card_fin, descPochhammer_succ_right,
      descPochhammer_one, Nat.cast_one]
    ring
  | succ m hm ih =>
    have hadj : (cycleGraph (m + 1)).Adj 0 (Fin.last m) := by
      rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
      simp
    have e : (cycleGraph (m + 1)).deleteEdges {s(0, Fin.last m)} ≃g pathGraph (m + 1) :=
      cycleGraph_deleteEdges_zero_last (m := m) (by omega) ▸ Iso.refl
    rw [chromaticPolynomial_eq_sub _ hadj, e.chromaticPolynomial_eq,
      (isTree_pathGraph_add_one m).chromaticPolynomial_eq,
      ← (cycleGraphIsoContract m).chromaticPolynomial_eq, ih, Nat.card_fin, Nat.add_sub_cancel]
    ring

end SimpleGraph
