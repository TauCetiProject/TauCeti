/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.SimpleGraph.Regularity.Excellent
public import TauCeti.Combinatorics.SimpleGraph.SpecialTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extraction of good sets of prescribed sizes

In a graph without special trees of height `t`, large sets contain good sets of prescribed sizes.
Fix `q, s > 0`. Every set `X` of `q ^ (t - 1) * s` vertices has a `q⁻¹`-good subset of
`q ^ j * s` vertices for some `j < t`, provided `G` has no special tree of height `t` with leaves
in `X`. Removing such good sets one after the other exhausts a finite set `A` up to fewer than
`q ^ (t - 1) * s` vertices.

The proof is the tree argument of Malliaris and Shelah's Claim 5.4, here delivering goodness at
prescribed sizes. Let `#X = q ^ n * s`. If `X` is not `q⁻¹`-good, some vertex `b` disagrees with
either vote on at least `#X / q` vertices of `X`, so both its neighbours and its non-neighbours in
`X` number at least `q ^ (n - 1) * s`. For `n = 0` both sides are nonempty, and `b` with one leaf on
each side is a special tree of height `1`. Otherwise trim each side to `q ^ (n - 1) * s` vertices
and recurse: either one side contains a good subset of a prescribed size, or both sides contain
the leaves of special trees of height `n`, which join under the root `b` into a special tree of
height `n + 1`.

## Main statements

* `SimpleGraph.exists_le_card_of_not_isGood`: a set that is not `η`-good has a vertex whose
  neighbours and non-neighbours in it both number at least `η · #X`.
* `SimpleGraph.exists_isGood_or_hasSpecialTreeIn`: a set of `q ^ n * s` vertices has a
  `q⁻¹`-good subset of `q ^ j * s` vertices for some `j ≤ n`, or contains the leaves of a special
  tree of height `n + 1`.
* `SimpleGraph.exists_isGood_of_not_hasSpecialTreeIn`: without special trees of height `t` with
  leaves in `X`, a set `X` of `q ^ (t - 1) * s` vertices has a `q⁻¹`-good subset of `q ^ j * s`
  vertices for some `j < t`.
* `SimpleGraph.exists_finpartition_isGood_of_not_hasSpecialTreeIn`: without special trees of
  height `t` with leaves in `A`, all but fewer than `q ^ (t - 1) * s` vertices of `A` are
  partitioned into `q⁻¹`-good parts, each of `q ^ j * s` vertices for some `j < t`.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551–1585, Claim 5.4 and the proof of Theorem 5.18.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {q s t : ℕ}

/-- A set `X` that is not `η`-good has a vertex `b` without a vote: both its neighbours and its
non-neighbours in `X` number at least `η · #X`. -/
theorem exists_le_card_of_not_isGood {η : ℝ} {X : Finset V} (h : ¬ G.IsGood η X) :
    ∃ b, η * #X ≤ #{a ∈ X | G.Adj b a} ∧ η * #X ≤ #{a ∈ X | ¬ G.Adj b a} := by
  simp only [isGood_iff, not_forall, not_exists, not_lt] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_, ?_⟩
  · simpa [G.adj_comm] using hb false
  · simpa [G.adj_comm] using hb true

variable (G) in
/-- **Extraction**, tree form (the tree argument of Malliaris–Shelah, Claim 5.4). For `q, s > 0`, a
set of `q ^ n * s` vertices has a `q⁻¹`-good subset of `q ^ j * s` vertices for some `j ≤ n`, or
contains the leaves of a special tree of height `n + 1`. -/
theorem exists_isGood_or_hasSpecialTreeIn (hq : 0 < q) (hs : 0 < s) (n : ℕ) {X : Finset V}
    (hX : #X = q ^ n * s) :
    (∃ j ≤ n, ∃ Y ⊆ X, #Y = q ^ j * s ∧ G.IsGood (q : ℝ)⁻¹ Y) ∨
      G.HasSpecialTreeIn (X : Set V) (n + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction n generalizing X with
  | zero =>
    by_cases hg : G.IsGood (q : ℝ)⁻¹ X
    · exact .inl ⟨0, le_rfl, X, subset_rfl, hX, hg⟩
    right
    obtain ⟨b, h₁, h₀⟩ := exists_le_card_of_not_isGood hg
    -- both sides have at least `s / q > 0` vertices, so they are nonempty
    have hpos : (0 : ℝ) < (q : ℝ)⁻¹ * #X := by
      rw [hX, pow_zero, one_mul]
      exact mul_pos (inv_pos.2 hq') (by exact_mod_cast hs)
    obtain ⟨a₁, ha₁⟩ := card_pos.1 (by exact_mod_cast hpos.trans_le h₁)
    obtain ⟨a₀, ha₀⟩ := card_pos.1 (by exact_mod_cast hpos.trans_le h₀)
    rw [mem_filter] at ha₁ ha₀
    refine hasSpecialTreeIn_succ.2 ⟨b, hasSpecialTreeIn_zero.2 ⟨a₀, ?_⟩,
      hasSpecialTreeIn_zero.2 ⟨a₁, ?_⟩⟩
    · exact ⟨mem_coe.2 ha₀.1, ha₀.2⟩
    · exact ⟨mem_coe.2 ha₁.1, ha₁.2⟩
  | succ n ih =>
    by_cases hg : G.IsGood (q : ℝ)⁻¹ X
    · exact .inl ⟨n + 1, le_rfl, X, subset_rfl, hX, hg⟩
    obtain ⟨b, h₁, h₀⟩ := exists_le_card_of_not_isGood hg
    have hsize : (q : ℝ)⁻¹ * #X = (q ^ n * s : ℕ) := by
      rw [hX]
      push_cast
      field_simp
      ring
    -- each side has at least `q ^ n * s` vertices; trim it to that size and recurse
    have side : ∀ T ⊆ X, q ^ n * s ≤ #T →
        (∃ j ≤ n + 1, ∃ Y ⊆ X, #Y = q ^ j * s ∧ G.IsGood (q : ℝ)⁻¹ Y) ∨
          G.HasSpecialTreeIn (T : Set V) (n + 1) := by
      intro T hTX hT
      obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hT
      refine (ih hS).imp (fun ⟨j, hj, Y, hYS, hY⟩ => ?_) (fun h => h.mono (coe_subset.2 hST))
      exact ⟨j, hj.trans n.le_succ, Y, hYS.trans (hST.trans hTX), hY⟩
    rcases side _ (filter_subset (G.Adj b) X) (by exact_mod_cast hsize ▸ h₁) with h | hT₁
    · exact .inl h
    rcases side _ (filter_subset (¬ G.Adj b ·) X) (by exact_mod_cast hsize ▸ h₀) with h | hT₀
    · exact .inl h
    refine .inr (hasSpecialTreeIn_succ.2 ⟨b, hT₀.mono ?_, hT₁.mono ?_⟩) <;>
      intro a ha <;> simpa using ha

/-- **Extraction of a good set of prescribed size** (Malliaris–Shelah, Claim 5.4, delivering
goodness). For `q, s > 0`, if `G` has no special tree of height `t` with leaves in `X` and
`#X = q ^ (t - 1) * s`, then `X` has a `q⁻¹`-good subset of `q ^ j * s` vertices for some
`j < t`. -/
theorem exists_isGood_of_not_hasSpecialTreeIn (hq : 0 < q) (hs : 0 < s) {X : Finset V}
    (hT : ¬ G.HasSpecialTreeIn (X : Set V) t) (hX : #X = q ^ (t - 1) * s) :
    ∃ j < t, ∃ Y ⊆ X, #Y = q ^ j * s ∧ G.IsGood (q : ℝ)⁻¹ Y := by
  cases t with
  | zero =>
    refine absurd (hasSpecialTreeIn_zero.2 ?_) hT
    exact coe_nonempty.2 (card_pos.1 (hX ▸ Nat.mul_pos (pow_pos hq _) hs))
  | succ n =>
    obtain ⟨j, hj, hY⟩ | h := exists_isGood_or_hasSpecialTreeIn G hq hs n hX
    · exact ⟨j, Nat.lt_succ_of_le hj, hY⟩
    · exact absurd h hT

/-- **Repeated extraction.** For `q, s > 0`, if `G` has no special tree of height `t` with leaves in
`A`, then all but fewer than `q ^ (t - 1) * s` vertices of `A` are partitioned into `q⁻¹`-good
parts, each of `q ^ j * s` vertices for some `j < t`. The good parts are extracted one after the
other by `SimpleGraph.exists_isGood_of_not_hasSpecialTreeIn` until fewer than `q ^ (t - 1) * s`
vertices remain. -/
theorem exists_finpartition_isGood_of_not_hasSpecialTreeIn [DecidableEq V] (hq : 0 < q)
    (hs : 0 < s) {A : Finset V} (hT : ¬ G.HasSpecialTreeIn (A : Set V) t) :
    ∃ B ⊆ A, #(A \ B) < q ^ (t - 1) * s ∧
      ∃ P : Finpartition B, ∀ Y ∈ P.parts, (∃ j < t, #Y = q ^ j * s) ∧ G.IsGood (q : ℝ)⁻¹ Y := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hA : #A < q ^ (t - 1) * s
    · exact ⟨∅, empty_subset _, by simpa using hA, Finpartition.empty (Finset V), by simp⟩
    -- extract a good set `Y` from `q ^ (t - 1) * s` vertices of `A`, and recurse on `A \ Y`
    obtain ⟨X, hXA, hX⟩ := exists_subset_card_eq (not_lt.1 hA)
    obtain ⟨j, hj, Y, hYX, hYc, hYg⟩ :=
      exists_isGood_of_not_hasSpecialTreeIn hq hs (fun h => hT (h.mono (coe_subset.2 hXA))) hX
    have hYA : Y ⊆ A := hYX.trans hXA
    have hY : Y.Nonempty := card_pos.1 (hYc ▸ Nat.mul_pos (pow_pos hq _) hs)
    obtain ⟨B, hBA, hB, P, hP⟩ := ih (A \ Y) (sdiff_ssubset hYA hY)
      fun h => hT (h.mono (coe_subset.2 sdiff_subset))
    refine ⟨B ∪ Y, union_subset (hBA.trans sdiff_subset) hYA, ?_,
      P.extend hY.ne_empty (disjoint_of_subset_left hBA sdiff_disjoint) rfl, ?_⟩
    · rwa [union_comm, ← sdiff_sdiff_left]
    · intro Z hZ
      rcases mem_insert.1 (by simpa using hZ) with rfl | hZ
      · exact ⟨⟨j, hj, hYc⟩, hYg⟩
      · exact hP Z hZ

end SimpleGraph
