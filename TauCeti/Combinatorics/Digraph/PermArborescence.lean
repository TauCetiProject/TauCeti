/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Combinatorics.Digraph.Arborescence
import TauCeti.GroupTheory.Perm.Cycle.SameCycle
import TauCeti.GroupTheory.Perm.Fin

/-!
# Arborescences of the digraph of a permutation

A permutation `σ` of a finite vertex type `V` has a digraph with one arc `v → σ v` out of every
vertex. A weight function `w` lives on this digraph when `w u v = 0` for all distinct `u` and `v`
with `v ≠ σ u`; loops are irrelevant, since they never enter an arborescence. For such weights the
only arborescence converging to `r` that can have nonzero weight is the parent function
`update σ r r`, which follows `σ` everywhere except at the root, and it is an arborescence exactly
when every vertex lies in the cycle of `σ` through `r`. So the arborescence sum at `r` is the
product of the weights `w v (σ v)` over `v ≠ r` when `σ` is a single cycle through all of `V`, and
`0` otherwise.

The prototype is the directed cycle `0 → 1 → ⋯ → n - 1 → 0` on `Fin n`, the digraph of
`finRotate n`: it has exactly one spanning arborescence converging to each vertex.

## Main results

* `TauCeti.arborescenceSum_eq_ite_sameCycle`: for weights on the digraph of `σ`, the arborescence
  sum at `r` is `∏ v ∈ univ.erase r, w v (σ v)` if every vertex lies in the cycle of `σ` through
  `r`, and `0` otherwise.
* `TauCeti.arborescenceSum_eq_prod_of_isCycleOn`: the same product, when `σ` is a single cycle on
  all of `V`; it does not depend on the root except through the omitted arc `r → σ r`.
* `TauCeti.arborescenceSum_ite_finRotate`: the directed cycle on `Fin n` has exactly one spanning
  arborescence converging to each vertex.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Chapter 10, p. 191 (oriented subtrees with root `r`).
-/

public section

open Finset Function Equiv

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommSemiring R]
  {σ : Perm V} {w : V → V → R}

/-- **Arborescences of the digraph of a permutation.** If the weights vanish on every arc `u → v`
between distinct vertices other than `u → σ u`, the arborescence sum at `r` is the product of the
weights `w v (σ v)` over `v ≠ r` when every vertex lies in the cycle of `σ` through `r`, and `0`
otherwise. -/
theorem arborescenceSum_eq_ite_sameCycle (hw : ∀ u v, u ≠ v → v ≠ σ u → w u v = 0) (r : V) :
    arborescenceSum w r = if ∀ v, σ.SameCycle v r then ∏ v ∈ univ.erase r, w v (σ v) else 0 := by
  split_ifs with h
  · exact arborescenceSum_eq_prod_of_forall_iterate_eq hw fun v ↦
      (σ.sameCycle_iff_exists_iterate).1 (h v)
  · exact arborescenceSum_eq_zero_of_not_forall_iterate_eq hw fun h' ↦
      h fun v ↦ (σ.sameCycle_iff_exists_iterate).2 (h' v)

/-- If `σ` is a single cycle through every vertex and the weights vanish on every arc `u → v`
between distinct vertices other than `u → σ u`, the arborescence sum at `r` is the product of the
weights of the arcs `v → σ v` other than `r → σ r`. -/
theorem arborescenceSum_eq_prod_of_isCycleOn (hw : ∀ u v, u ≠ v → v ≠ σ u → w u v = 0)
    (hσ : σ.IsCycleOn Set.univ) (r : V) :
    arborescenceSum w r = ∏ v ∈ univ.erase r, w v (σ v) := by
  rw [arborescenceSum_eq_ite_sameCycle hw,
    ite_eq_left fun v ↦ hσ.2 (Set.mem_univ v) (Set.mem_univ r)]

/-- **The directed cycle.** The directed cycle `0 → 1 → ⋯ → n - 1 → 0` on `Fin n` has exactly one
spanning arborescence converging to each vertex. -/
theorem arborescenceSum_ite_finRotate {n : ℕ} (r : Fin n) :
    arborescenceSum (fun u v : Fin n ↦ if finRotate n u = v then (1 : R) else 0) r = 1 := by
  rw [arborescenceSum_eq_prod_of_isCycleOn (fun u v _ huv ↦ ite_eq_right (Ne.symm huv))
    isCycleOn_finRotate]
  simp

end TauCeti
