/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Orientation
public import Mathlib.Data.ZMod.Defs
import TauCeti.Combinatorics.Digraph.Tournament.Camion

/-!
# Spanning paths of small tournaments

By Rédei's theorem every finite tournament has an odd number of spanning paths
(`Digraph.IsTournament.odd_card_isSpanningPath`). This file computes these numbers for small
tournaments, and compares them with strong connectivity and spanning cycles.

* The cyclic triangle, on `ZMod 3` with an arc from each `i` to `i + 1`, has three spanning
  paths. It is strongly connected, so by Camion's theorem it has a spanning cycle. The transitive
  tournaments, with exactly one spanning path and no spanning cycle, are treated in general by
  `Digraph.card_isSpanningPath_lt` and `Digraph.not_isSpanningCycle_lt`.
* Of the `2 ^ 6 = 64` labelled tournaments on `Fin 4`, counted by `Digraph.card_isTournament`,
  `24` have one spanning path, `16` have three and `24` have five, and no other number occurs.
  The tournaments with five spanning paths are exactly the strongly connected ones, which by
  Camion's theorem are exactly those with a spanning cycle.
* Each of the `2 ^ 10 = 1024` labelled tournaments on `Fin 5` has at most `15` spanning paths,
  and the rotational tournament on `ZMod 5`, with arcs from each `i` to `i + 1` and `i + 2`, has
  `15`.

Each count is proved by enumeration. A tournament on `Fin n` is `Digraph.ofForwardPairs` of a
finset of increasing pairs, and its spanning paths are counted by filtering the permutations of
`List.finRange n` (`Digraph.card_isSpanningPath_eq_length_filter_permutations'`). The resulting
finite check is evaluated by the kernel.

## Main results

All in the namespace `TauCeti.Examples.SmallTournaments`:

* `card_isSpanningPath_zmod_three`, `forall_reflTransGen_adj_zmod_three`,
  `exists_isSpanningCycle_zmod_three`: the cyclic triangle has three spanning paths, is strongly
  connected and has a spanning cycle.
* `card_isSpanningPath_eq_one_or_eq_three_or_eq_five_of_fin_four`: a tournament on `Fin 4` has
  one, three or five spanning paths.
* `card_isTournament_card_isSpanningPath_eq_one_fin_four`,
  `card_isTournament_card_isSpanningPath_eq_three_fin_four`,
  `card_isTournament_card_isSpanningPath_eq_five_fin_four`: these numbers occur for `24`, `16`
  and `24` of the tournaments on `Fin 4`.
* `forall_reflTransGen_adj_iff_card_isSpanningPath_eq_five_fin_four`,
  `exists_isSpanningCycle_iff_card_isSpanningPath_eq_five_fin_four`: a tournament on `Fin 4` is
  strongly connected, equivalently has a spanning cycle, exactly when it has five spanning paths.
* `card_isSpanningPath_le_fifteen_of_fin_five`, `card_isSpanningPath_zmod_five`: a tournament on
  `Fin 5` has at most fifteen spanning paths, and the rotational tournament on `ZMod 5` has
  fifteen.

## References

* J. W. Moon, *Topics on Tournaments*, 1968, §1, §4 and §9.
-/

public section

namespace TauCeti.Examples.SmallTournaments

open Digraph Finset

/-! ### Cyclic tournaments -/

/-- The cyclic triangle, on `ZMod 3` with an arc from each `i` to `i + 1`, is a tournament. -/
theorem isTournament_zmod_three :
    ({ Adj := fun i j => j = i + 1 } : Digraph (ZMod 3)).IsTournament :=
  isTournament_iff_forall.2 (by decide)

/-- The cyclic triangle, on `ZMod 3` with an arc from each `i` to `i + 1`, has three spanning
paths. -/
theorem card_isSpanningPath_zmod_three :
    Nat.card {l : List (ZMod 3) //
      ({ Adj := fun i j => j = i + 1 } : Digraph (ZMod 3)).IsSpanningPath l} = 3 := by
  rw [card_isSpanningPath_eq_length_filter_permutations' _ (L := [0, 1, 2]) (by decide)
    (by decide)]
  decide

/-- The cyclic triangle, on `ZMod 3` with an arc from each `i` to `i + 1`, is strongly
connected. -/
theorem forall_reflTransGen_adj_zmod_three (u v : ZMod 3) :
    Relation.ReflTransGen ({ Adj := fun i j => j = i + 1 } : Digraph (ZMod 3)).Adj u v := by
  have hv : v = u ∨ v = u + 1 ∨ v = u + 1 + 1 := by revert u v; decide
  rcases hv with rfl | rfl | rfl
  · exact .refl
  · exact .single rfl
  · exact .tail (.single rfl) rfl

/-- The cyclic triangle, on `ZMod 3` with an arc from each `i` to `i + 1`, has a spanning
cycle. -/
theorem exists_isSpanningCycle_zmod_three :
    ∃ σ, ({ Adj := fun i j => j = i + 1 } : Digraph (ZMod 3)).IsSpanningCycle σ :=
  have : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  isTournament_zmod_three.exists_isSpanningCycle_iff.2 forall_reflTransGen_adj_zmod_three

/-- The rotational tournament on `ZMod 5`, with arcs from each `i` to `i + 1` and `i + 2`, is a
tournament. -/
theorem isTournament_zmod_five :
    ({ Adj := fun i j => j = i + 1 ∨ j = i + 2 } : Digraph (ZMod 5)).IsTournament :=
  isTournament_iff_forall.2 (by decide)

/-- The rotational tournament on `ZMod 5`, with arcs from each `i` to `i + 1` and `i + 2`, has
fifteen spanning paths, the largest number for a tournament on `Fin 5`
(`card_isSpanningPath_le_fifteen_of_fin_five`). -/
theorem card_isSpanningPath_zmod_five :
    Nat.card {l : List (ZMod 5) //
      ({ Adj := fun i j => j = i + 1 ∨ j = i + 2 } : Digraph (ZMod 5)).IsSpanningPath l} = 15 := by
  rw [card_isSpanningPath_eq_length_filter_permutations' _ (L := [0, 1, 2, 3, 4]) (by decide)
    (by decide)]
  decide +kernel

/-! ### All tournaments on four and five vertices -/

/-- The number of spanning paths of `Digraph.ofForwardPairs s` on `Fin n`, as a computable
filter of the permutations of `List.finRange n`. -/
private def pathCount {n : ℕ} (s : Finset {p : Fin n × Fin n // p.1 < p.2}) : ℕ :=
  ((List.finRange n).permutations'.filter fun l =>
    l.IsChain (ofForwardPairs (s : Set {p : Fin n × Fin n // p.1 < p.2})).Adj).length

private theorem card_isSpanningPath_ofForwardPairs {n : ℕ}
    (s : Finset {p : Fin n × Fin n // p.1 < p.2}) :
    Nat.card {l : List (Fin n) //
      (ofForwardPairs (s : Set {p : Fin n × Fin n // p.1 < p.2})).IsSpanningPath l} =
      pathCount s :=
  card_isSpanningPath_eq_length_filter_permutations' _ (List.nodup_finRange n) List.mem_finRange

/-- Each tournament on `Fin n` is `Digraph.ofForwardPairs` of a finset of increasing pairs. -/
private theorem exists_finset_eq_ofForwardPairs {n : ℕ} {T : Digraph (Fin n)}
    (hT : T.IsTournament) :
    ∃ s : Finset {p : Fin n × Fin n // p.1 < p.2}, T = ofForwardPairs (s : Set _) :=
  ⟨Fintype.finsetEquivSet.symm (tournamentEquivForwardPairs ⟨T, hT⟩), by
    rw [← Fintype.coe_finsetEquivSet, Equiv.apply_symm_apply, tournamentEquivForwardPairs_apply,
      ofForwardPairs_setOf_adj hT]⟩

/-- The tournaments on `Fin n` with `k` spanning paths are counted by the finsets of increasing
pairs whose `Digraph.ofForwardPairs` has `k` spanning paths. -/
private theorem card_isTournament_card_isSpanningPath_eq {n : ℕ} (k : ℕ) :
    Nat.card {T : Digraph (Fin n) //
      T.IsTournament ∧ Nat.card {l : List (Fin n) // T.IsSpanningPath l} = k} =
      #{s : Finset {p : Fin n × Fin n // p.1 < p.2} | pathCount s = k} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((tournamentEquivForwardPairs.trans Fintype.finsetEquivSet.symm).subtypeEquiv fun T => ?_))
  rw [← card_isSpanningPath_ofForwardPairs, Equiv.trans_apply, ← Fintype.coe_finsetEquivSet,
    Equiv.apply_symm_apply, tournamentEquivForwardPairs_apply, ofForwardPairs_setOf_adj T.property]

/-- A tournament on `Fin 4` has one, three or five spanning paths. -/
theorem card_isSpanningPath_eq_one_or_eq_three_or_eq_five_of_fin_four {T : Digraph (Fin 4)}
    (hT : T.IsTournament) :
    Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 1 ∨
      Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 3 ∨
        Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 5 := by
  obtain ⟨s, rfl⟩ := exists_finset_eq_ofForwardPairs hT
  rw [card_isSpanningPath_ofForwardPairs]
  clear hT
  revert s
  decide +kernel

/-- Exactly `24` of the `64` tournaments on `Fin 4` have a single spanning path. -/
theorem card_isTournament_card_isSpanningPath_eq_one_fin_four :
    Nat.card {T : Digraph (Fin 4) //
      T.IsTournament ∧ Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 1} = 24 := by
  rw [card_isTournament_card_isSpanningPath_eq]
  decide +kernel

/-- Exactly `16` of the `64` tournaments on `Fin 4` have three spanning paths. -/
theorem card_isTournament_card_isSpanningPath_eq_three_fin_four :
    Nat.card {T : Digraph (Fin 4) //
      T.IsTournament ∧ Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 3} = 16 := by
  rw [card_isTournament_card_isSpanningPath_eq]
  decide +kernel

/-- Exactly `24` of the `64` tournaments on `Fin 4` have five spanning paths; these are the
strongly connected ones (`forall_reflTransGen_adj_iff_card_isSpanningPath_eq_five_fin_four`). -/
theorem card_isTournament_card_isSpanningPath_eq_five_fin_four :
    Nat.card {T : Digraph (Fin 4) //
      T.IsTournament ∧ Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 5} = 24 := by
  rw [card_isTournament_card_isSpanningPath_eq]
  decide +kernel

/-- A tournament on `Fin 4` is strongly connected exactly when it has five spanning
paths. -/
theorem forall_reflTransGen_adj_iff_card_isSpanningPath_eq_five_fin_four {T : Digraph (Fin 4)}
    (hT : T.IsTournament) :
    (∀ u v, Relation.ReflTransGen T.Adj u v) ↔
      Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 5 := by
  rw [hT.forall_reflTransGen_adj_iff_not_exists_dominating_partition,
    Fintype.finsetEquivSet.symm.exists_congr_left]
  obtain ⟨s, rfl⟩ := exists_finset_eq_ofForwardPairs hT
  simp only [Equiv.symm_symm, Fintype.coe_finsetEquivSet, coe_nonempty, ← coe_compl,
    mem_coe, card_isSpanningPath_ofForwardPairs]
  clear hT
  revert s
  decide +kernel

/-- A tournament on `Fin 4` has a spanning cycle exactly when it has five spanning
paths. -/
theorem exists_isSpanningCycle_iff_card_isSpanningPath_eq_five_fin_four {T : Digraph (Fin 4)}
    (hT : T.IsTournament) :
    (∃ σ, T.IsSpanningCycle σ) ↔ Nat.card {l : List (Fin 4) // T.IsSpanningPath l} = 5 :=
  hT.exists_isSpanningCycle_iff.trans
    (forall_reflTransGen_adj_iff_card_isSpanningPath_eq_five_fin_four hT)

/-- A tournament on `Fin 5` has at most fifteen spanning paths. The bound is attained by
the rotational tournament on `ZMod 5` (`card_isSpanningPath_zmod_five`). -/
theorem card_isSpanningPath_le_fifteen_of_fin_five {T : Digraph (Fin 5)} (hT : T.IsTournament) :
    Nat.card {l : List (Fin 5) // T.IsSpanningPath l} ≤ 15 := by
  obtain ⟨s, rfl⟩ := exists_finset_eq_ofForwardPairs hT
  rw [card_isSpanningPath_ofForwardPairs]
  clear hT
  revert s
  decide +kernel

end TauCeti.Examples.SmallTournaments
