/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.CheegerConstant
public import TauCeti.Combinatorics.SimpleGraph.CutMinimal.Basic
public import TauCeti.Combinatorics.SimpleGraph.OddTriple
public import TauCeti.GroupTheory.Perm.MovedNorm
import TauCeti.Combinatorics.CoboundaryExpansion.Swap.Defect
import TauCeti.Combinatorics.CoboundaryExpansion.Swap.Gauge

/-!
# Cut-minimal graphs bound the permutation Cheeger constant

Any cut-minimal simple graph `G` with at least one edge yields an upper bound on
`TauCeti.h1 (TauCeti.TwoComplex.complete V) (Equiv.Perm.movedNorm α)`:

* `SimpleGraph.h1_complete_movedNorm_le_of_isCutMinimal`:
  `TauCeti.h1 (TauCeti.TwoComplex.complete V) (Equiv.Perm.movedNorm α) ≤`
  `#G.oddTripleFinset / #G.edgeFinset`.

## References

* D. N. Kozlov, *The first Cheeger constant of a simplex*, arXiv:1610.07136v2, Section 2.
* Jeromie Beasley, *The Permutation Coboundary Constant of the Complete Complex Is k/3 for Every
  k≥4*, version 7, doi:10.5281/zenodo.23245792, Corollary 7 and Theorem 8.
* Jeromie Beasley, `coboundary-k3-lean` (MIT), https://github.com/dicipler-pixel/coboundary-k3-lean,
  commit `7f5f2c6`: `SimpleGraph.h1_complete_movedNorm_le_of_isCutMinimal` adapts the cut-minimal
  graph Cheeger-constant bound from `CoboundaryK3/Basic.lean` and `CoboundaryK3/Staircase.lean`.
-/

public section

open Finset

namespace SimpleGraph

/-- **Cut-minimal graphs bound the permutation constant.** For a cut-minimal graph `G` on `V` with
at least one edge,
`h1 (complete V) (movedNorm α) ≤ #G.oddTripleFinset / #G.edgeFinset`. -/
theorem h1_complete_movedNorm_le_of_isCutMinimal {V α : Type*} [Fintype V] [LinearOrder V]
    [Fintype α] [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsCutMinimal)
    (hE : 0 < #G.edgeFinset) :
    TauCeti.h1 (TauCeti.TwoComplex.complete V) (Equiv.Perm.movedNorm α) ≤
      (#G.oddTripleFinset : ℝ) / #G.edgeFinset := by
  rcases subsingleton_or_nontrivial α with hα | ⟨a, b, hab⟩
  · rw [TauCeti.h1_subsingleton]
    positivity
  have ht : (Equiv.swap a b).IsSwap := ⟨a, b, hab, rfl⟩
  have hE' : (0 : ℝ) < 2 * #G.edgeFinset := by positivity
  have hgd :
      (G.toCochain ht.mul_self_eq_one).gaugeDist (Equiv.Perm.movedNorm α) = 2 * #G.edgeFinset :=
    (G.isCutMinimal_iff_gaugeDist_movedNorm_toCochain_eq ht).mp hG
  refine (TauCeti.h1_le_div (hgd ▸ hE')).trans_eq ?_
  rw [hgd, G.defect_movedNorm_toCochain ht]
  exact mul_div_mul_left _ _ two_ne_zero

end SimpleGraph
