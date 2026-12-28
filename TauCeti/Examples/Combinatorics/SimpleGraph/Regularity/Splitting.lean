/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Regularity.Splitting

/-!
# Regression examples: splitting good sets

Splitting is a statement about good sets, because excellence is not monotone in the tolerance. In
the graph below, on vertices `0, …, 9`, the vertices `i ∈ {0, 1, 2}` and `j + 7 ∈ {7, 8, 9}` are
adjacent exactly when `i ≠ j`, and there are no other edges. The set `{0, …, 6}` is `1/3`-excellent
but not `2/5`-excellent, so an excellent set need not split into even one excellent block at a
larger tolerance.
-/

public section

open Finset SimpleGraph

namespace TauCeti.Examples.Splitting

/-- `i ∈ {0, 1, 2}` and `j + 7 ∈ {7, 8, 9}` are adjacent exactly when `i ≠ j`. -/
def crown : SimpleGraph (Fin 10) where
  Adj i j := (i.val < 3 ∧ 7 ≤ j.val ∧ j.val ≠ i.val + 7) ∨
    (j.val < 3 ∧ 7 ≤ i.val ∧ i.val ≠ j.val + 7)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance : DecidableRel crown.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val < 3 ∧ 7 ≤ j.val ∧ j.val ≠ i.val + 7) ∨
    (j.val < 3 ∧ 7 ≤ i.val ∧ i.val ≠ j.val + 7)))

/-- One of `0`, `1`, `2` votes `false` on every `1/3`-good set, since every vertex misses one of
them. -/
private theorem exists_vote_false {B : Finset (Fin 10)} (hB : crown.IsGood (1 / 3) B) :
    ∃ i ∈ ({0, 1, 2} : Finset (Fin 10)), (#(crown.disagree B i false) : ℝ) < 1 / 3 * #B := by
  by_contra! h
  have htrue : ∀ i ∈ ({0, 1, 2} : Finset (Fin 10)),
      (#(crown.disagree B i true) : ℝ) < 1 / 3 * #B := by
    intro i hi
    obtain ⟨v, hv⟩ := isGood_iff.1 hB i
    cases v
    · exact absurd hv (h i hi).not_gt
    · exact hv
  have hcover : B ⊆ ({0, 1, 2} : Finset (Fin 10)).biUnion (crown.disagree B · true) := by
    have hmiss : ∀ b, ∃ i ∈ ({0, 1, 2} : Finset (Fin 10)), ¬ crown.Adj b i := by decide +kernel
    intro b hb
    obtain ⟨i, hi, hbi⟩ := hmiss b
    exact mem_biUnion.2 ⟨i, hi, by simp [hb, hbi]⟩
  have hle : (#B : ℝ) ≤ ∑ i ∈ ({0, 1, 2} : Finset (Fin 10)), (#(crown.disagree B i true) : ℝ) :=
    mod_cast (card_le_card hcover).trans card_biUnion_le
  have hlt := hle.trans_lt (sum_lt_sum_of_nonempty (insert_nonempty _ _) htrue)
  rw [sum_const, show #({0, 1, 2} : Finset (Fin 10)) = 3 by decide, nsmul_eq_mul] at hlt
  exact hlt.ne (by push_cast; ring)

-- `{0, …, 6}` is `1/3`-excellent.
example : crown.IsExcellent (1 / 3) {0, 1, 2, 3, 4, 5, 6} := by
  refine isExcellent_iff.2 ⟨isGood_iff.2 fun b ↦ ⟨false, ?_⟩, fun B hB ↦
    isUniformPair_iff.2 ⟨false, ?_⟩⟩
  · have h : ∀ b, #(crown.disagree {0, 1, 2, 3, 4, 5, 6} b false) ≤ 2 := by
      simp only [disagree_def]
      decide +kernel
    have h' : (#(crown.disagree {0, 1, 2, 3, 4, 5, 6} b false) : ℝ) ≤ 2 := by exact_mod_cast h b
    have hA : #({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) = 7 := by decide
    rw [hA]
    refine h'.trans_lt ?_
    norm_num
  · have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.nonempty.card_pos
    obtain ⟨i, hi, hiB⟩ := exists_vote_false hB
    -- the other vertices are isolated
    have hsub : ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)).filter
        (fun a ↦ ¬ (#(crown.disagree B a false) : ℝ) < 1 / 3 * #B) ⊆
          ({0, 1, 2} : Finset (Fin 10)).erase i := by
      intro a ha
      obtain ⟨haA, ha⟩ := mem_filter.1 ha
      refine mem_erase.2 ⟨by rintro rfl; exact ha hiB, ?_⟩
      by_contra ha'
      have hiso : ∀ a ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)), a ∉ ({0, 1, 2} : Finset _) →
          ∀ b, ¬ crown.Adj b a := by decide +kernel
      exact ha (by simp [hiso a haA ha', hB0])
    have hcard := card_le_card hsub
    rw [card_erase_of_mem hi, show #({0, 1, 2} : Finset (Fin 10)) = 3 by decide] at hcard
    rw [show #({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) = 7 by decide]
    exact ((Nat.cast_le (α := ℝ)).2 hcard).trans_lt (by norm_num)

-- `{0, …, 6}` is not `2/5`-excellent: `{7, 8, 9}` is `2/5`-good, and `0, 1, 2` vote `true` on it
-- while `3, 4, 5, 6` vote `false`.
example : ¬ crown.IsExcellent (2 / 5) {0, 1, 2, 3, 4, 5, 6} := by
  intro h
  have hB : crown.IsGood (2 / 5) {7, 8, 9} := by
    have h : ∀ b, ∃ v,
        5 * #(crown.disagree {7, 8, 9} b v) < 2 * #({7, 8, 9} : Finset (Fin 10)) := by
      simp only [disagree_def]
      decide +kernel
    refine isGood_iff.2 fun b ↦ (h b).imp fun v hv ↦ ?_
    have := (Nat.cast_lt (α := ℝ)).2 hv
    push_cast at this
    linarith
  obtain ⟨σ, hσ⟩ := isUniformPair_iff.1 (h.isUniformPair hB)
  have hle : ∀ σ, 3 ≤ #(({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)).filter fun a ↦
      ¬ 5 * #(crown.disagree {7, 8, 9} a σ) < 2 * #({7, 8, 9} : Finset (Fin 10))) := by
    simp only [disagree_def]
    decide +kernel
  have heq : (({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)).filter fun a ↦
      ¬ (#(crown.disagree {7, 8, 9} a σ) : ℝ) < 2 / 5 * #({7, 8, 9} : Finset (Fin 10))) =
        ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)).filter fun a ↦
      ¬ 5 * #(crown.disagree {7, 8, 9} a σ) < 2 * #({7, 8, 9} : Finset (Fin 10)) := by
    refine filter_congr fun a _ ↦ not_congr ?_
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro _ <;> linarith
  rw [heq, show #({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) = 7 by decide] at hσ
  exact absurd (((Nat.cast_le (α := ℝ)).2 (hle σ)).trans_lt hσ) (by norm_num)

-- A large `1/10`-good set splits into two `1/3`-excellent halves.
example (k : ℕ) : ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.HasOrderProperty k → ∀ P : Finset V, G.IsGood (1 / 10) P → N ≤ #P → 2 ∣ #P →
      ∃ Q : Finpartition P, Q.IsEquipartition ∧ #Q.parts = 2 ∧
        ∀ B ∈ Q.parts, #B = #P / 2 ∧ G.IsExcellent (1 / 3) B :=
  exists_isEquipartition_isExcellent_of_isGood k 2 (by norm_num)

end TauCeti.Examples.Splitting
