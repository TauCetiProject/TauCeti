/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import TauCeti.Combinatorics.SimpleGraph.Regularity.Excellent
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Uniform pairs are regular

A `u`-uniform pair `(A, B)` in the sense of Malliaris and Shelah (`SimpleGraph.IsUniformPair`) has a
common vote `σ`: fewer than `u · #A` vertices of `A` fail to have the vote `σ` on `B` at tolerance
`u`. This is a much stronger condition than Szemerédi's `ε`-regularity
(`SimpleGraph.IsUniform`): it forces the edges between any two large subsets `A' ⊆ A` and
`B' ⊆ B` to be almost all present, or almost all absent, according to `σ`.

Indeed, if `#A' ≥ ξ · #A` and `#B' ≥ ξ · #B`, then a vertex of `A'` with the vote `σ` disagrees
with `σ` at fewer than `u · #B ≤ (u / ξ) · #B'` vertices of `B'`, and fewer than
`u · #A ≤ (u / ξ) · #A'` vertices of `A'` fail to have the vote `σ`. So fewer than
`(2 u / ξ) · #A' · #B'` pairs of `A' × B'` disagree with `σ`, and the edge density of `(A', B')`
lies within `2 u / ξ` of `0` if `σ` is `false` and of `1` if `σ` is `true`.

Taking `ξ = ε` with `u ≤ ε² / 2`, so that `2 u / ε ≤ ε`, a `u`-uniform pair is `ε`-uniform in
Mathlib's sense, and its large subsets have edge density below `ε` or above `1 - ε`. This turns the
pairwise uniformity of the parts of a stable regularity partition into Szemerédi regularity with
no exceptional pairs.

## Main results

* `SimpleGraph.sum_card_disagree_false` and
  `SimpleGraph.sum_card_disagree_true_add_card_interedges`: the disagreements of the rows of `s` on
  `t` count the edges, respectively the non-edges, from `s` to `t`.
* `SimpleGraph.IsUniformPair.forall_edgeDensity_lt_or_forall_lt_edgeDensity`: in a `u`-uniform
  pair, either every pair of subsets of relative sizes at least `ξ` has edge density below
  `2 u / ξ`, or every such pair has edge density above `1 - 2 u / ξ`.
* `SimpleGraph.IsUniformPair.isUniform`: a `u`-uniform pair is `ε`-uniform when `u ≤ ε² / 2`.
* `SimpleGraph.IsUniformPair.edgeDensity_lt_or_one_sub_lt_edgeDensity`: in a `u`-uniform pair with
  `u ≤ ε² / 2`, subsets of relative sizes at least `ε` have edge density below `ε` or above
  `1 - ε`.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551–1585, Claim 5.17.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {u ε ξ : ℝ} {A B : Finset V}

/-- The disagreements of the rows of `s` with the vote `false` on `t` are the edges from `s` to
`t`. -/
theorem sum_card_disagree_false (s t : Finset V) :
    ∑ a ∈ s, #(G.disagree t a false) = #(G.interedges s t) := by
  rw [card_interedges_eq_sum]
  exact sum_congr rfl fun a _ => by simp [G.adj_comm]

/-- The disagreements of the rows of `s` with the vote `true` on `t` are the non-edges from `s` to
`t`, so together with the edges they number `#s * #t`. -/
theorem sum_card_disagree_true_add_card_interedges (s t : Finset V) :
    ∑ a ∈ s, #(G.disagree t a true) + #(G.interedges s t) = #s * #t := by
  rw [card_interedges_eq_sum, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a _ => ?_
  simp only [disagree_true, G.adj_comm a]
  rw [add_comm]
  exact card_filter_add_card_filter_not _

/-- In a `u`-uniform pair `(A, B)` with common vote `σ`, the rows of a subset `A' ⊆ A` of relative
size at least `ξ` disagree with `σ` on a nonempty subset `B' ⊆ B` of relative size at least `ξ`
fewer than `(2 u / ξ) · #A' · #B'` times. -/
private theorem sum_card_disagree_lt {σ : Bool} {A' B' : Finset V}
    (hσ : (#(A.filter fun a => ¬ ((#(G.disagree B a σ) : ℝ) < u * #B)) : ℝ) < u * #A)
    (hξ : 0 < ξ) (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hAc : (#A : ℝ) * ξ ≤ #A')
    (hBc : (#B : ℝ) * ξ ≤ #B') (hB'ne : B'.Nonempty) :
    (∑ a ∈ A', #(G.disagree B' a σ) : ℝ) < 2 * u / ξ * (#A' * #B') := by
  classical
  have hu : 0 ≤ u := (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hσ) (Nat.cast_nonneg _)).le
  set F := A.filter fun a => ¬ ((#(G.disagree B a σ) : ℝ) < u * #B)
  have hB'pos : (0 : ℝ) < #B' := by exact_mod_cast hB'ne.card_pos
  -- a row with the vote `σ` disagrees fewer than `u #B` times; a failing row at most `#B'` times
  have hrow (a : V) (ha : a ∈ A') :
      (#(G.disagree B' a σ) : ℝ) ≤ u * #B + if a ∈ F then (#B' : ℝ) else 0 := by
    by_cases haF : a ∈ F
    · have : (#(G.disagree B' a σ) : ℝ) ≤ #B' := by
        exact_mod_cast card_le_card (disagree_subset B' a σ)
      simp only [haF, ite_true]
      nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    · have hvote : (#(G.disagree B a σ) : ℝ) < u * #B := by
        simpa [F, hA' ha] using haF
      have hmono : (#(G.disagree B' a σ) : ℝ) ≤ #(G.disagree B a σ) := by
        exact_mod_cast card_le_card (disagree_mono hB' a σ)
      simp only [haF, ite_false, add_zero]
      linarith
  have hsum : (∑ a ∈ A', #(G.disagree B' a σ) : ℝ) ≤ #A' * (u * #B) + #F * #B' :=
    calc (∑ a ∈ A', #(G.disagree B' a σ) : ℝ)
        ≤ ∑ a ∈ A', (u * #B + if a ∈ F then (#B' : ℝ) else 0) := sum_le_sum hrow
      _ = #A' * (u * #B) + #(A' ∩ F) * #B' := by
          rw [sum_add_distrib, sum_const, sum_ite_mem, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ #A' * (u * #B) + #F * #B' := by
          gcongr
          exact inter_subset_right
  -- rescale `#B ≤ #B' / ξ` and `#F < u #A ≤ u #A' / ξ`
  have h1 : u * #B ≤ u / ξ * #B' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hξ]
    nlinarith
  have h2 : u * #A ≤ u / ξ * #A' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hξ]
    nlinarith
  have h3 : 2 * u / ξ * (#A' * #B') = #A' * (u / ξ * #B') + u / ξ * #A' * #B' := by ring
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) #A'),
    mul_lt_mul_of_pos_right hσ hB'pos, mul_le_mul_of_nonneg_right h2 hB'pos.le]

/-- **Large subsets of a uniform pair are all sparse or all dense** (Malliaris–Shelah, Claim 5.17,
with equal tolerances). In a `u`-uniform pair `(A, B)` and for `ξ > 0`, either every pair of
subsets `A' ⊆ A`, `B' ⊆ B` with `#A' ≥ ξ · #A` and `#B' ≥ ξ · #B` has edge density below
`2 u / ξ`, or every such pair has edge density above `1 - 2 u / ξ`, according to the common vote
of the pair. -/
theorem IsUniformPair.forall_edgeDensity_lt_or_forall_lt_edgeDensity (h : G.IsUniformPair u A B)
    (hξ : 0 < ξ) :
    (∀ ⦃A'⦄, A' ⊆ A → ∀ ⦃B'⦄, B' ⊆ B → (#A : ℝ) * ξ ≤ #A' → (#B : ℝ) * ξ ≤ #B' →
      (G.edgeDensity A' B' : ℝ) < 2 * u / ξ) ∨
    (∀ ⦃A'⦄, A' ⊆ A → ∀ ⦃B'⦄, B' ⊆ B → (#A : ℝ) * ξ ≤ #A' → (#B : ℝ) * ξ ≤ #B' →
      1 - 2 * u / ξ < G.edgeDensity A' B') := by
  -- if `B` is empty, every density in question is that of `(A', ∅)`, which is `0`
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · refine Or.inl fun A' _ B' hB' _ _ => ?_
    rw [subset_empty.1 hB', edgeDensity_empty_right, Rat.cast_zero]
    exact div_pos (mul_pos two_pos h.pos) hξ
  have hApos : (0 : ℝ) < #A := by exact_mod_cast h.nonempty.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hBne.card_pos
  obtain ⟨σ, hσ⟩ := isUniformPair_iff.1 h
  -- otherwise `A'` and `B'` are nonempty and few of their pairs disagree with the vote `σ`
  have hgen {A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hAc : (#A : ℝ) * ξ ≤ #A')
      (hBc : (#B : ℝ) * ξ ≤ #B') :
      (0 : ℝ) < #A' * #B' ∧ (#A' * #B' : ℝ) * G.edgeDensity A' B' = #(G.interedges A' B') ∧
        (∑ a ∈ A', #(G.disagree B' a σ) : ℝ) < 2 * u / ξ * (#A' * #B') := by
    have hA'pos : (0 : ℝ) < #A' := (mul_pos hApos hξ).trans_le hAc
    have hB'pos : (0 : ℝ) < #B' := (mul_pos hBpos hξ).trans_le hBc
    exact ⟨mul_pos hA'pos hB'pos, card_mul_card_mul_edgeDensity_real G A' B',
      sum_card_disagree_lt hσ hξ hA' hB' hAc hBc (card_pos.1 (by exact_mod_cast hB'pos))⟩
  cases σ
  · -- the common vote `false`: the disagreements are the edges
    refine Or.inl fun A' hA' B' hB' hAc hBc => ?_
    obtain ⟨hpos, hd, hlt⟩ := hgen hA' hB' hAc hBc
    have hcount : (∑ a ∈ A', #(G.disagree B' a false) : ℝ) = #(G.interedges A' B') := by
      exact_mod_cast sum_card_disagree_false A' B'
    rw [hcount, ← hd] at hlt
    exact lt_of_mul_lt_mul_left (by linarith) hpos.le
  · -- the common vote `true`: the disagreements are the non-edges
    refine Or.inr fun A' hA' B' hB' hAc hBc => ?_
    obtain ⟨hpos, hd, hlt⟩ := hgen hA' hB' hAc hBc
    have hcount : (∑ a ∈ A', #(G.disagree B' a true) : ℝ) + #(G.interedges A' B') =
        #A' * #B' := by
      exact_mod_cast sum_card_disagree_true_add_card_interedges A' B'
    nlinarith

/-- **A uniform pair is regular** (Malliaris–Shelah, Claim 5.17(1), with equal tolerances). A
`u`-uniform pair with `u ≤ ε² / 2` is `ε`-uniform in the sense of Szemerédi's regularity lemma. -/
theorem IsUniformPair.isUniform (h : G.IsUniformPair u A B) (hε : 0 < ε) (hu : u ≤ ε ^ 2 / 2) :
    G.IsUniform ε A B := by
  intro A' hA' B' hB' hAc hBc
  have hApos : (0 : ℝ) < #A := by exact_mod_cast h.nonempty.card_pos
  have hA'A : (#A' : ℝ) ≤ #A := by exact_mod_cast card_le_card hA'
  -- the whole pair is large in itself, since `ε ≤ 1`
  have hε1 : ε ≤ 1 := by nlinarith
  have hAA : (#A : ℝ) * ε ≤ #A := mul_le_of_le_one_right (Nat.cast_nonneg _) hε1
  have hBB : (#B : ℝ) * ε ≤ #B := mul_le_of_le_one_right (Nat.cast_nonneg _) hε1
  have hc : 2 * u / ε ≤ ε := by
    rw [div_le_iff₀ hε]
    nlinarith
  have h0 : (0 : ℝ) ≤ G.edgeDensity A' B' := by exact_mod_cast G.edgeDensity_nonneg A' B'
  have h0' : (0 : ℝ) ≤ G.edgeDensity A B := by exact_mod_cast G.edgeDensity_nonneg A B
  have h1 : (G.edgeDensity A' B' : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A' B'
  have h1' : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
  rw [abs_sub_lt_iff]
  rcases h.forall_edgeDensity_lt_or_forall_lt_edgeDensity hε with H | H
  · have := H hA' hB' hAc hBc
    have := H subset_rfl subset_rfl hAA hBB
    constructor <;> linarith
  · have := H hA' hB' hAc hBc
    have := H subset_rfl subset_rfl hAA hBB
    constructor <;> linarith

/-- **The density dichotomy of a uniform pair** (Malliaris–Shelah, Claim 5.17(2), with equal
tolerances and threshold `ε`). In a `u`-uniform pair `(A, B)` with `u ≤ ε² / 2`, every pair of
subsets `A' ⊆ A`, `B' ⊆ B` with `#A' ≥ ε · #A` and `#B' ≥ ε · #B` has edge density below `ε` or
above `1 - ε`. -/
theorem IsUniformPair.edgeDensity_lt_or_one_sub_lt_edgeDensity (h : G.IsUniformPair u A B)
    (hε : 0 < ε) (hu : u ≤ ε ^ 2 / 2) {A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAc : (#A : ℝ) * ε ≤ #A') (hBc : (#B : ℝ) * ε ≤ #B') :
    (G.edgeDensity A' B' : ℝ) < ε ∨ 1 - ε < G.edgeDensity A' B' := by
  have hc : 2 * u / ε ≤ ε := by
    rw [div_le_iff₀ hε]
    nlinarith
  rcases h.forall_edgeDensity_lt_or_forall_lt_edgeDensity hε with H | H
  · exact Or.inl ((H hA' hB' hAc hBc).trans_le hc)
  · exact Or.inr (by linarith [H hA' hB' hAc hBc])

end SimpleGraph
