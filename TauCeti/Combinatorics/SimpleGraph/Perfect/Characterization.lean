/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

/-!
# Lovász's characterization of perfect graphs

A graph `G` is perfect if and only if every finite set `s` of vertices satisfies
`#s ≤ α(G[s]) · ω(G[s])`, where `α` is the independence number and `ω` is the clique number.

Necessity is `SimpleGraph.IsPerfect.natCard_le_indepNum_mul_cliqueNum`: an `ω`-colouring of a
perfect graph splits it into `ω` independent sets.
Sufficiency reduces, by taking a minimal imperfect induced subgraph, to Gasparian's bound
`SimpleGraph.IsMinimalImperfect.indepNum_mul_cliqueNum_lt_natCard` on minimal imperfect graphs.

## Main statements

* `SimpleGraph.isPerfect_iff_card_le_indepNum_mul_cliqueNum`,
  `SimpleGraph.isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum`: Lovász's characterization.

## References

* L. Lovász, *A characterization of perfect graphs*, J. Combin. Theory Ser. B **13** (1972),
  95–98.
* R. Diestel, *Graph Theory*, sixth edition, Graduate Texts in Mathematics 173, Springer, 2025,
  Section 5.5, Theorem 5.5.6, pp. 144–145.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Lovász's characterization of perfect graphs**: `G` is perfect if and only if every finite
set `s` of vertices satisfies `#s ≤ α(G[s]) · ω(G[s])`. -/
theorem isPerfect_iff_card_le_indepNum_mul_cliqueNum :
    G.IsPerfect ↔ ∀ s : Finset V,
      #s ≤ (G.induce (s : Set V)).indepNum * (G.induce (s : Set V)).cliqueNum := by
  refine ⟨fun hG s ↦ ?_, fun h ↦ ?_⟩
  · simpa using (hG.induce (s : Set V)).natCard_le_indepNum_mul_cliqueNum
  by_contra hnp
  obtain ⟨s, hmin⟩ := exists_finset_isMinimalImperfect_induce hnp
  exact (h s).not_gt (by simpa using hmin.indepNum_mul_cliqueNum_lt_natCard)

/-- **Lovász's characterization of perfect graphs** over arbitrary sets of vertices: `G` is perfect
if and only if every set `s` of vertices satisfies `Nat.card s ≤ α(G[s]) · ω(G[s])` (trivially
when `s` is infinite, since then `Nat.card s = 0`). -/
theorem isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum :
    G.IsPerfect ↔ ∀ s : Set V, Nat.card s ≤ (G.induce s).indepNum * (G.induce s).cliqueNum :=
  ⟨fun hG s ↦ (hG.induce s).natCard_le_indepNum_mul_cliqueNum,
    fun h ↦ isPerfect_iff_card_le_indepNum_mul_cliqueNum.2 fun s ↦ by simpa using h s⟩

end SimpleGraph
