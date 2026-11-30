/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.Cochain.Binary
public import TauCeti.Combinatorics.CoboundaryExpansion.Cochain.OddTriple
public import TauCeti.GroupTheory.Perm.MovedNorm

/-!
# Transposition moved-norm defect of graph cochains

Specializations of `SimpleGraph.defect_toCochain` to `Equiv.Perm.movedNorm`:

* `SimpleGraph.defect_movedNorm_toCochain`: the moved-point defect of `G.toCochain` at a
  transposition equals `2 * #G.oddTripleFinset`.
* `TauCeti.Cochain.defect_movedNorm_fin_two`: the `Equiv.Perm (Fin 2)` moved-point defect of `α`
  equals `2 * #α.supportGraph.oddTripleFinset`.
-/

public section

open Finset

namespace SimpleGraph

/-- Evaluating the moved-point defect of `G.toCochain ht.mul_self_eq_one` gives twice
`#G.oddTripleFinset`. -/
theorem defect_movedNorm_toCochain {V α : Type*} [Fintype V] [LinearOrder V] [Fintype α]
    [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] {t : Equiv.Perm α} (ht : t.IsSwap) :
    (G.toCochain ht.mul_self_eq_one).defect (Equiv.Perm.movedNorm α) = 2 * #G.oddTripleFinset := by
  rw [G.defect_toCochain (Equiv.Perm.movedNorm α) ht.mul_self_eq_one, ht.movedNorm, mul_comm]

end SimpleGraph

namespace TauCeti

/-- **Binary odd-triple defect bridge**: for any `Equiv.Perm (Fin 2)`-valued `1`-cochain `α` on
`TwoComplex.complete V`, `α.defect (Equiv.Perm.movedNorm (Fin 2))` equals twice the number of odd
triples of its support graph `α.supportGraph`. -/
theorem Cochain.defect_movedNorm_fin_two {V : Type*} [Fintype V] [LinearOrder V]
    (α : Cochain (TwoComplex.complete V) (Equiv.Perm (Fin 2))) :
    α.defect (Equiv.Perm.movedNorm (Fin 2)) =
      2 * #α.supportGraph.oddTripleFinset := by
  conv_lhs => rw [← α.toCochain_supportGraph]
  exact α.supportGraph.defect_movedNorm_toCochain Equiv.Perm.isSwap_swap_zero_one_fin_two

end TauCeti
