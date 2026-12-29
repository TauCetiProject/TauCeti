/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MooreBound
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Moore.DiamTwo
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.HoffmanSingleton

/-!
# Possible degrees of Moore graphs of diameter two

For a graph of diameter two, attaining the Moore bound forces regularity. This lets us
apply the Hoffman–Singleton theorem directly to the degree bound, without first supplying
strongly regular parameters. The pentagon, Petersen graph and Hoffman–Singleton graph
realize the first three degrees. Existence for degree `57` is open.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Theorem 9.1.5, p. 117,
  and §12.7, p. 178.
-/

public section

open TauCeti

namespace SimpleGraph

/-- **Hoffman–Singleton theorem for Moore graphs of diameter two.** If the degrees are
bounded by `k` and the graph has `mooreBound k 2` vertices, then `k` is one of
`2`, `3`, `7` or `57`. -/
theorem hoffman_singleton_of_diam_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) (hdiam : G.diam = 2)
    (hcard : Fintype.card V = mooreBound k 2) :
    k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
  have hreg : G.IsRegularOfDegree k :=
    ((card_eq_mooreBound_iff hdeg (by omega)).mp (by rwa [hdiam])).1
  have : Nontrivial V := nontrivial_of_diam_ne_zero (G := G) (by omega)
  have htop : G ≠ ⊤ := fun h ↦ by
    have := diam_eq_one.mpr h
    omega
  have h := (isSRGWith_of_diam_eq_two hreg hdiam hcard).hoffman_singleton htop
  tauto

end SimpleGraph
