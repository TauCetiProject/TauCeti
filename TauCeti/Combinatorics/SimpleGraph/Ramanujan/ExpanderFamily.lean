/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.ExpanderFamily
import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Ramanujan
import TauCeti.Combinatorics.SimpleGraph.Ramanujan.Existence

/-!
# Expander families of every degree

For every `d ≥ 3` there is an expander family of degree `d`: the bipartite Ramanujan graphs of
Marcus, Spielman and Srivastava on `2 d 2 ^ m` vertices
(`SimpleGraph.exists_connected_isBipartite_isRamanujan`) form one, since connected `d`-regular
Ramanujan graphs whose orders tend to infinity are expanders for `d ≠ 2`
(`SimpleGraph.isExpanderFamily_of_isRamanujan`).

The bound `3 ≤ d` is sharp. The connected `2`-regular finite graphs are the cycles, whose
isoperimetric constants tend to `0` (`SimpleGraph.not_isExpanderFamily_cycleGraph`), and connected
regular graphs of degree `0` or `1` have at most two vertices.

## Main results

* `SimpleGraph.exists_isExpanderFamily`: for `d ≥ 3` there is an expander family of degree `d`
  whose `m`-th member has `2 d 2 ^ m` vertices.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132v2, Theorem 5.5 (p. 9).
* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  Definition 1.2.2.
-/

public section

open Filter

namespace SimpleGraph

/-- **Expander families of every degree.** For every `d ≥ 3` there is an expander family of
degree `d` whose `m`-th member has `2 d 2 ^ m` vertices. -/
theorem exists_isExpanderFamily {d : ℕ} (hd : 3 ≤ d) :
    ∃ (X : ∀ m : ℕ, SimpleGraph (Fin (2 * d * 2 ^ m))) (_ : ∀ m, DecidableRel (X m).Adj),
      IsExpanderFamily d X := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  choose X hdec hr _ hc hR _ using exists_connected_isBipartite_isRamanujan hd
  refine ⟨X, hdec, isExpanderFamily_of_isRamanujan (by omega) hc hr hR ?_⟩
  simp only [Fintype.card_fin]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop' (by omega)

end SimpleGraph
