/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.SimpleGraph.Regularity.Excellent
import TauCeti.Order.Partition.Extension

/-!
# Redistributing leftover vertices over good blocks

Suppose a set `B` of vertices of a graph is partitioned into `k` blocks of `s` vertices, each
`η`-good, and let `A` be a larger set. Distribute the leftover vertices `A \ B` as evenly as
possible over the blocks. A block receives at most `⌈#(A \ B) / k⌉` of them, and every vertex keeps
its vote on it at the cost of at most one more disagreement for each vertex received. So `A` has an
equipartition into `k` parts, each `(η + ⌈#(A \ B) / k⌉ / s)`-good.

This is the last step in the construction of the partition of Malliaris and Shelah's stable
regularity lemma: the good blocks come from extracting good sets
(`SimpleGraph.exists_finpartition_isGood_of_not_hasSpecialTreeIn`) and splitting them into blocks of
equal size, and exhaust the vertices only up to a small leftover. The bridge from goodness to
excellence (`SimpleGraph.IsGood.isExcellent`) is applied once, to the finished parts: if the new
tolerance is at most `ε (1 - 2 ε)`, all parts are `ε`-excellent and any two of them, equal or not,
form an `ε`-uniform pair.

## Main statements

* `SimpleGraph.exists_isEquipartition_isGood_of_card_eq`: the equipartition of `A` into good parts.
* `SimpleGraph.exists_isEquipartition_isExcellent_of_card_eq`: the same with `ε`-excellent parts,
  any two of which form an `ε`-uniform pair.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551–1585, the proof of Theorem 5.18.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
  {s : ℕ} {η : ℝ}

/-- **Balanced redistribution.** Let the nonempty set `B ⊆ A` be partitioned into `η`-good blocks
of `s` vertices. Then `A` has an equipartition with the same number `k` of parts, each of them
`(η + ⌈#(A \ B) / k⌉ / s)`-good and meeting `B` in one of the blocks. -/
theorem exists_isEquipartition_isGood_of_card_eq (hB : B.Nonempty) (hBA : B ⊆ A)
    (P : Finpartition B) (hs : ∀ X ∈ P.parts, #X = s) (hP : ∀ X ∈ P.parts, G.IsGood η X) :
    ∃ Q : Finpartition A, Q.IsEquipartition ∧ #Q.parts = #P.parts ∧
      ∀ Y ∈ Q.parts, Y ∩ B ∈ P.parts ∧
        G.IsGood (η + ⌈(#(A \ B) : ℝ) / #P.parts⌉₊ / s) Y := by
  have hPe : P.IsEquipartition := fun X Y hX hY => by simp [hs X hX, hs Y hY]
  obtain ⟨Q, hQ, hcard, hQP⟩ := hPe.exists_isEquipartition_inter_mem_parts hB hBA
  refine ⟨Q, hQ, hcard, fun Y hY => ⟨hQP Y hY, ?_⟩⟩
  have hBc : #B = #Q.parts * s := by
    rw [hcard, ← P.sum_card_parts, sum_const_nat hs]
  -- the number of leftover vertices that `Y` receives
  have hle : #(Y \ B) ≤ ⌈(#(A \ B) : ℝ) / #P.parts⌉₊ := by
    have hlt := hQ.card_parts_mul_card_sdiff_lt hBA hBc hY (hs _ (hQP Y hY))
    have hk : (0 : ℝ) < #P.parts := by exact_mod_cast hcard ▸ card_pos.2 ⟨Y, hY⟩
    rw [hcard] at hlt
    have hlt' : (#(Y \ B) : ℝ) < #(A \ B) / #P.parts + 1 := by
      rw [div_add_one hk.ne', lt_div_iff₀ hk, mul_comm]
      exact_mod_cast hlt
    rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℝ), Nat.cast_add_one]
    exact hlt'.trans_le (by gcongr; exact Nat.le_ceil _)
  have hgood := (hP _ (hQP Y hY)).union (Y \ B)
  rw [union_comm, sdiff_union_inter, hs _ (hQP Y hY)] at hgood
  exact hgood.mono (by gcongr)

/-- **Balanced redistribution into excellent parts.** Let the nonempty set `B ⊆ A` be partitioned
into `k` blocks of `s` vertices, each `η`-good, with
`η + ⌈#(A \ B) / k⌉ / s ≤ ε (1 - 2 ε)`. Then `A` has an equipartition into `k` parts, each
`ε`-excellent, and every pair of parts is `ε`-uniform. -/
theorem exists_isEquipartition_isExcellent_of_card_eq (hB : B.Nonempty) (hBA : B ⊆ A)
    (P : Finpartition B) (hs : ∀ X ∈ P.parts, #X = s) (hP : ∀ X ∈ P.parts, G.IsGood η X) {ε : ℝ}
    (hε : η + ⌈(#(A \ B) : ℝ) / #P.parts⌉₊ / s ≤ ε * (1 - 2 * ε)) :
    ∃ Q : Finpartition A, Q.IsEquipartition ∧ #Q.parts = #P.parts ∧
      (∀ Y ∈ Q.parts, G.IsExcellent ε Y) ∧
        ∀ Y ∈ Q.parts, ∀ Z ∈ Q.parts, G.IsUniformPair ε Y Z := by
  have : Nonempty V := hB.to_type
  obtain ⟨Q, hQ, hcard, hQg⟩ := exists_isEquipartition_isGood_of_card_eq hB hBA P hs hP
  have hexc (Y) (hY : Y ∈ Q.parts) : G.IsExcellent ε Y := (hQg Y hY).2.isExcellent hε
  exact ⟨Q, hQ, hcard, hexc, fun Y hY Z hZ => (hexc Y hY).isUniformPair (hexc Z hZ).isGood⟩

end SimpleGraph
