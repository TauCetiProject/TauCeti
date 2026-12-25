/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Logic.Equiv.Fin.Rotate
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

* `TauCeti.cycleGraphIsoContract`: `C_m` is isomorphic to the contraction of the edge `{0, m}`
  of `C_{m+1}`, by `i ↦ i`.
* `TauCeti.cycleGraphColoringEquiv`: for `m ≠ 1`, the proper colourings of `C_m` are the words
  `w : Fin m → α` in which every letter differs from the next one, the last letter being followed
  by the first.
* `SimpleGraph.chromaticPolynomial_cycleGraph`: for `n ≥ 2`, the cycle graph `C_n` has chromatic
  polynomial `(X - 1) ^ n + (-1) ^ n (X - 1)`. For `n = 0, 1` the formula fails: there `C_n` has
  chromatic polynomial `1` and `X`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press, 1993, Chapter 9, pp. 65–66.
-/

public section

open Polynomial

namespace TauCeti

open SimpleGraph

/-- The isomorphism from the cycle graph `C_m` on `Fin m` to the contraction of the edge between
`0` and `m` of the cycle graph `C_{m+1}` on `Fin (m + 1)`, sending `i` to `i`. Its underlying
bijection is `finSuccAboveEquiv (Fin.last m)`. -/
def cycleGraphIsoContract (m : ℕ) :
    cycleGraph m ≃g (cycleGraph (m + 1)).contract 0 (Fin.last m) where
  toEquiv := finSuccAboveEquiv (Fin.last m)
  map_rel_iff' {i j} := by
    by_cases hij : i = j
    · subst hij
      simp only [SimpleGraph.irrefl]
    have hm : 2 ≤ m := by
      have := i.isLt
      have := j.isLt
      omega
    simp only [finSuccAboveEquiv_apply, Fin.succAbove_last, contract_adj, ne_eq,
      Subtype.mk.injEq, cycleGraph_adj_iff_val (show m + 1 ≠ 1 by omega),
      cycleGraph_adj_iff_val (show m ≠ 1 by omega), Fin.ext_iff, Fin.val_castSucc,
      Fin.val_zero, Fin.val_last]
    omega

/-- The isomorphism `cycleGraphIsoContract m` sends `i : Fin m` to `i` in `Fin (m + 1)`. -/
@[simp]
theorem cycleGraphIsoContract_apply (m : ℕ) (i : Fin m) :
    (cycleGraphIsoContract m i : Fin (m + 1)) = i.castSucc := by
  simp [cycleGraphIsoContract, finSuccAboveEquiv_apply]

/-- The inverse of `cycleGraphIsoContract m` sends a vertex `x ≠ m` of the contraction to `x`
in `Fin m`. -/
@[simp]
theorem cycleGraphIsoContract_symm_apply (m : ℕ) (x : {x : Fin (m + 1) // x ≠ Fin.last m}) :
    (cycleGraphIsoContract m).symm x = x.val.castPred x.property :=
  finSuccAboveEquiv_symm_apply_last x

/-- For `m ≠ 1`, the proper colourings of the cycle graph `C_m` with colours in `α` are the words
`w : Fin m → α` in which every letter differs from the next one, `w i ≠ w (finRotate m i)`, the
last letter being followed by the first. For `m = 1` this fails: `C_1` has no edges, while no word
of length one has the property. -/
def cycleGraphColoringEquiv (α : Type*) {m : ℕ} (hm : m ≠ 1) :
    (cycleGraph m).Coloring α ≃ {w : Fin m → α // ∀ i, w i ≠ w (finRotate m i)} where
  toFun C := ⟨C, fun i ↦ C.valid <| by
    obtain _ | _ | n := m
    · exact i.elim0
    · exact absurd rfl hm
    · simp [cycleGraph_adj]⟩
  invFun w := Coloring.mk w.val fun {u v} h ↦ by
    have := u.neZero
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · simpa using w.property u
    · simpa using (w.property v).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The word of a colouring under `cycleGraphColoringEquiv` is the colouring itself. -/
@[simp]
theorem coe_cycleGraphColoringEquiv_apply (α : Type*) {m : ℕ} (hm : m ≠ 1)
    (C : (cycleGraph m).Coloring α) : (cycleGraphColoringEquiv α hm C : Fin m → α) = C :=
  (rfl)

/-- The colouring of a word under `(cycleGraphColoringEquiv α hm).symm` is the word itself. -/
@[simp]
theorem coe_cycleGraphColoringEquiv_symm_apply (α : Type*) {m : ℕ} (hm : m ≠ 1)
    (w : {w : Fin m → α // ∀ i, w i ≠ w (finRotate m i)}) :
    ⇑((cycleGraphColoringEquiv α hm).symm w) = w.val :=
  (rfl)

end TauCeti

namespace SimpleGraph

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
      TauCeti.cycleGraph_deleteEdges_zero_last (m := m) (by omega) ▸ Iso.refl
    rw [chromaticPolynomial_eq_sub _ hadj, e.chromaticPolynomial_eq,
      (isTree_pathGraph_add_one m).chromaticPolynomial_eq,
      ← (TauCeti.cycleGraphIsoContract m).chromaticPolynomial_eq, ih, Nat.card_fin,
      Nat.add_sub_cancel]
    ring

end SimpleGraph
