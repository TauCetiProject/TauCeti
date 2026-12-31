/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.MaxComponentSize
public import TauCeti.Combinatorics.SimpleGraph.Exploration.Blocks
import Mathlib.Data.Finset.Sort

/-!
# Ranked blocks of the exploration of a finite graph

Sorting the blocks of the exploration of a finite graph `G` by decreasing length, breaking ties
by increasing starting time, orders the connected components from largest to smallest. Extending
this list by `(0, 0)` gives sequences indexed by `ℕ` for the ranked blocks and their lengths,
with zero length, opportunities, and surplus past the number of blocks (including on an empty
graph).

## Main definitions

* `SimpleGraph.rankedExplorationBlocks`: the list of blocks of `G`, sorted by decreasing length
  and then increasing starting time.
* `SimpleGraph.explorationBlock`: the `i`-th ranked block, padded with `(0, 0)`.
* `SimpleGraph.explorationBlockSize`: the length of the `i`-th ranked block.

## Main results

* `SimpleGraph.rankedExplorationBlocks_perm_toList` and
  `SimpleGraph.pairwise_rankedExplorationBlocks`: the ranked list is a permutation of the blocks
  in decreasing-length, increasing-start order, uniquely characterized by
  `SimpleGraph.eq_rankedExplorationBlocks_iff`.
* `SimpleGraph.antitone_explorationBlockSize` and
  `SimpleGraph.explorationBlock_fst_lt_of_explorationBlockSize_eq`: the ranked sizes are
  nonincreasing and ties are broken by increasing starting time.
* `SimpleGraph.sum_explorationBlockSize_range`: summing the first `m` ranked sizes for
  `#G.explorationBlocks ≤ m` yields `Fintype.card V`.
* `SimpleGraph.explorationBlockSize_zero`: rank zero equals `G.maxComponentSize`.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752 (2024), §7.1.
* D. Aldous, *Brownian excursions, critical random graphs and the multiplicative coalescent*,
  Ann. Probab. 25 (1997), §1.3.
-/

public section

open Finset

namespace SimpleGraph

/-- Total order on pairs of natural numbers sorting by decreasing `b.2 - b.1`, breaking ties by
increasing `b.1` and then increasing `b.2`. The last tie-breaker is needed for antisymmetry on all
of `ℕ × ℕ` (e.g. `(2, 1)` vs `(2, 0)`), and is redundant on exploration blocks since `b.1 < b.2`. -/
private def blockRankLE (b c : ℕ × ℕ) : Prop :=
  c.2 - c.1 < b.2 - b.1 ∨
    (b.2 - b.1 = c.2 - c.1 ∧ (b.1 < c.1 ∨ (b.1 = c.1 ∧ b.2 ≤ c.2)))

private instance : DecidableRel blockRankLE :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private instance : IsTrans (ℕ × ℕ) blockRankLE :=
  ⟨fun _ _ _ h₁ h₂ ↦ by unfold blockRankLE at *; omega⟩

private instance : Std.Antisymm blockRankLE :=
  ⟨fun _ _ h₁ h₂ ↦ by unfold blockRankLE at *; exact Prod.ext (by omega) (by omega)⟩

private instance : Std.Total blockRankLE :=
  ⟨fun _ _ ↦ by unfold blockRankLE; omega⟩

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)

/-! ### The sorted list of blocks -/

/-- The exploration blocks of `G`, sorted by decreasing length and then increasing starting
time. -/
noncomputable def rankedExplorationBlocks : List (ℕ × ℕ) :=
  G.explorationBlocks.sort blockRankLE

/-- The ranked block list is a permutation of `G.explorationBlocks.toList`. -/
theorem rankedExplorationBlocks_perm_toList :
    G.rankedExplorationBlocks.Perm G.explorationBlocks.toList :=
  sort_perm_toList _ _

@[simp]
theorem mem_rankedExplorationBlocks {b : ℕ × ℕ} :
    b ∈ G.rankedExplorationBlocks ↔ b ∈ G.explorationBlocks :=
  mem_sort _

@[simp]
theorem length_rankedExplorationBlocks :
    G.rankedExplorationBlocks.length = #G.explorationBlocks :=
  length_sort _

/-- No block appears twice in the ranked list. -/
theorem rankedExplorationBlocks_nodup : G.rankedExplorationBlocks.Nodup :=
  sort_nodup _ _

@[simp]
theorem toFinset_rankedExplorationBlocks :
    G.rankedExplorationBlocks.toFinset = G.explorationBlocks :=
  sort_toFinset _ _

/-- The ranked blocks appear in decreasing length order, with equal lengths ordered by
strictly increasing starting time. -/
theorem pairwise_rankedExplorationBlocks :
    G.rankedExplorationBlocks.Pairwise fun b c ↦
      c.2 - c.1 < b.2 - b.1 ∨ (b.2 - b.1 = c.2 - c.1 ∧ b.1 < c.1) := by
  have hsort : G.rankedExplorationBlocks.Pairwise blockRankLE := pairwise_sort _ _
  have hmem : ∀ b ∈ G.rankedExplorationBlocks, b.1 < b.2 := fun b hb ↦
    (mem_explorationBlocks.1 (G.mem_rankedExplorationBlocks.1 hb)).1
  refine (hsort.and G.rankedExplorationBlocks_nodup).imp_of_mem fun {b c} hb hc ⟨hbc, hne⟩ ↦ ?_
  have := hmem b hb
  have := hmem c hc
  unfold blockRankLE at hbc
  rcases hbc with h | ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h₁, h₂⟩
  · exact (hne (Prod.ext h₂ (by omega))).elim

/-- A list equals `G.rankedExplorationBlocks` exactly when it contains the same elements as
`G.explorationBlocks` and is strictly ordered by decreasing length then increasing start time. -/
theorem eq_rankedExplorationBlocks_iff {l : List (ℕ × ℕ)} :
    l = G.rankedExplorationBlocks ↔
      (∀ b, b ∈ l ↔ b ∈ G.explorationBlocks) ∧
        l.Pairwise fun b c ↦ c.2 - c.1 < b.2 - b.1 ∨ (b.2 - b.1 = c.2 - c.1 ∧ b.1 < c.1) := by
  let r : ℕ × ℕ → ℕ × ℕ → Prop := fun b c ↦
    c.2 - c.1 < b.2 - b.1 ∨ (b.2 - b.1 = c.2 - c.1 ∧ b.1 < c.1)
  have : Std.Irrefl r := ⟨fun _ h ↦ by dsimp only [r] at h; omega⟩
  have : Std.Antisymm r := ⟨fun _ _ h₁ h₂ ↦ by dsimp only [r] at h₁ h₂; omega⟩
  constructor
  · rintro rfl
    exact ⟨fun _ ↦ G.mem_rankedExplorationBlocks, G.pairwise_rankedExplorationBlocks⟩
  · rintro ⟨hmem, hpw⟩
    exact List.Pairwise.eq_of_mem_iff hpw G.pairwise_rankedExplorationBlocks
      fun b ↦ (hmem b).trans G.mem_rankedExplorationBlocks.symm

/-- A graph with no vertices has no ranked blocks. -/
@[simp]
theorem rankedExplorationBlocks_of_isEmpty [IsEmpty V] : G.rankedExplorationBlocks = [] := by
  rw [rankedExplorationBlocks, G.explorationBlocks_eq_empty_iff.2 ‹_›, sort_empty]

/-! ### Indexed blocks with padding -/

/-- The `i`-th exploration block in rank order, padded with `(0, 0)` beyond the number of
blocks. -/
noncomputable def explorationBlock (i : ℕ) : ℕ × ℕ :=
  G.rankedExplorationBlocks.getD i (0, 0)

theorem explorationBlock_def (i : ℕ) :
    G.explorationBlock i = G.rankedExplorationBlocks.getD i (0, 0) :=
  (rfl)

/-- Before the end of the ranked list, `G.explorationBlock i` is its `i`-th entry. -/
theorem explorationBlock_eq_getElem {i : ℕ} (hi : i < #G.explorationBlocks) :
    G.explorationBlock i =
      G.rankedExplorationBlocks[i]'(by rwa [G.length_rankedExplorationBlocks]) := by
  have hi' : i < G.rankedExplorationBlocks.length := by rwa [G.length_rankedExplorationBlocks]
  rw [explorationBlock_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some]

/-- From index `#G.explorationBlocks` onward, `G.explorationBlock` returns the pad `(0, 0)`. -/
theorem explorationBlock_of_le {i : ℕ} (hi : #G.explorationBlocks ≤ i) :
    G.explorationBlock i = (0, 0) := by
  have hi' : G.rankedExplorationBlocks.length ≤ i := by rwa [G.length_rankedExplorationBlocks]
  rw [explorationBlock_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi',
    Option.getD_none]

/-- On an empty graph, every rank is padded with `(0, 0)`. -/
@[simp]
theorem explorationBlock_of_isEmpty [IsEmpty V] (i : ℕ) : G.explorationBlock i = (0, 0) :=
  G.explorationBlock_of_le (by rw [G.explorationBlocks_eq_empty_iff.2 ‹_›, card_empty]; omega)

/-- The `i`-th ranked block is a genuine exploration block exactly when `i` is less than the
number of blocks. -/
theorem explorationBlock_mem_explorationBlocks_iff {i : ℕ} :
    G.explorationBlock i ∈ G.explorationBlocks ↔ i < #G.explorationBlocks := by
  constructor
  · intro h
    by_contra hi
    rw [G.explorationBlock_of_le (not_lt.1 hi)] at h
    exact (mem_explorationBlocks.1 h).1.false
  · intro hi
    rw [G.explorationBlock_eq_getElem hi, ← G.mem_rankedExplorationBlocks]
    exact List.getElem_mem _

/-- Distinct indices below `#G.explorationBlocks` give distinct exploration blocks. -/
theorem injOn_explorationBlock : Set.InjOn G.explorationBlock (Set.Iio #G.explorationBlocks) := by
  intro i hi j hj hij
  rw [G.explorationBlock_eq_getElem hi, G.explorationBlock_eq_getElem hj] at hij
  exact G.rankedExplorationBlocks_nodup.getElem_inj_iff.1 hij

/-- The image of `range #G.explorationBlocks` under `G.explorationBlock` is the set of all
exploration blocks. -/
theorem image_range_explorationBlock :
    (range #G.explorationBlocks).image G.explorationBlock = G.explorationBlocks := by
  ext b
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact G.explorationBlock_mem_explorationBlocks_iff.2 hi
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (G.mem_rankedExplorationBlocks.2 hb)
    have hi' : i < #G.explorationBlocks := by rwa [← G.length_rankedExplorationBlocks]
    exact ⟨i, hi', G.explorationBlock_eq_getElem hi'⟩

/-- Padding blocks have zero surplus opportunities. -/
theorem explorationOpportunities_explorationBlock_of_le {i : ℕ} (hi : #G.explorationBlocks ≤ i) :
    G.explorationOpportunities (G.explorationBlock i) = 0 := by
  rw [G.explorationBlock_of_le hi, G.explorationOpportunities_of_le le_rfl]

/-- Padding blocks have zero surplus edges. -/
theorem explorationSurplus_explorationBlock_of_le {i : ℕ} (hi : #G.explorationBlocks ≤ i) :
    G.explorationSurplus (G.explorationBlock i) = 0 := by
  rw [G.explorationBlock_of_le hi, G.explorationSurplus_of_le le_rfl]

/-! ### Ranked block sizes and the largest component -/

/-- The length of the `i`-th ranked exploration block, padded with `0` beyond the number of
blocks. -/
noncomputable def explorationBlockSize (i : ℕ) : ℕ :=
  (G.explorationBlock i).2 - (G.explorationBlock i).1

theorem explorationBlockSize_def (i : ℕ) :
    G.explorationBlockSize i = (G.explorationBlock i).2 - (G.explorationBlock i).1 :=
  (rfl)

/-- Padding ranks have size `0`. -/
theorem explorationBlockSize_of_le {i : ℕ} (hi : #G.explorationBlocks ≤ i) :
    G.explorationBlockSize i = 0 := by
  simp [explorationBlockSize_def, G.explorationBlock_of_le hi]

/-- The `i`-th ranked size is positive exactly when `i` is below `#G.explorationBlocks`. -/
@[simp]
theorem explorationBlockSize_pos_iff {i : ℕ} :
    0 < G.explorationBlockSize i ↔ i < #G.explorationBlocks := by
  constructor
  · intro h
    by_contra hi
    rw [G.explorationBlockSize_of_le (not_lt.1 hi)] at h
    exact lt_irrefl 0 h
  · intro hi
    have hb := G.explorationBlock_mem_explorationBlocks_iff.2 hi
    have := (mem_explorationBlocks.1 hb).1
    rw [explorationBlockSize_def]
    omega

/-- The ranked exploration block sizes are nonincreasing. -/
theorem antitone_explorationBlockSize : Antitone G.explorationBlockSize := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  by_cases hj : j < #G.explorationBlocks
  · have hi : i < #G.explorationBlocks := hlt.trans hj
    have hpw := (List.pairwise_iff_getElem.1 G.pairwise_rankedExplorationBlocks)
      i j (by rwa [G.length_rankedExplorationBlocks])
      (by rwa [G.length_rankedExplorationBlocks]) hlt
    rw [explorationBlockSize_def, explorationBlockSize_def,
      G.explorationBlock_eq_getElem hi, G.explorationBlock_eq_getElem hj]
    rcases hpw with h | ⟨h, -⟩ <;> omega
  · rw [G.explorationBlockSize_of_le (not_lt.1 hj)]
    exact Nat.zero_le _

/-- Among blocks of equal length, the earlier rank has the strictly smaller starting time. -/
theorem explorationBlock_fst_lt_of_explorationBlockSize_eq {i j : ℕ}
    (hij : i < j) (hj : j < #G.explorationBlocks)
    (h : G.explorationBlockSize i = G.explorationBlockSize j) :
    (G.explorationBlock i).1 < (G.explorationBlock j).1 := by
  have hi : i < #G.explorationBlocks := hij.trans hj
  have hpw := (List.pairwise_iff_getElem.1 G.pairwise_rankedExplorationBlocks)
    i j (by rwa [G.length_rankedExplorationBlocks]) (by rwa [G.length_rankedExplorationBlocks]) hij
  rw [explorationBlockSize_def, explorationBlockSize_def,
    G.explorationBlock_eq_getElem hi, G.explorationBlock_eq_getElem hj] at h
  rw [G.explorationBlock_eq_getElem hi, G.explorationBlock_eq_getElem hj]
  rcases hpw with h' | ⟨-, h'⟩
  · omega
  · exact h'

/-- Summing the first `m` ranked block sizes gives the number of vertices whenever `m` is at least
the number of blocks. -/
theorem sum_explorationBlockSize_range {m : ℕ} (hm : #G.explorationBlocks ≤ m) :
    ∑ i ∈ range m, G.explorationBlockSize i = Fintype.card V := by
  have hsub : ∑ i ∈ range #G.explorationBlocks, G.explorationBlockSize i =
      ∑ i ∈ range m, G.explorationBlockSize i :=
    sum_subset (range_mono hm) fun i _ hi ↦
      G.explorationBlockSize_of_le (not_lt.1 (by simpa [mem_range] using hi))
  have hsum : ∑ b ∈ G.explorationBlocks, (b.2 - b.1) =
      ∑ i ∈ range #G.explorationBlocks, G.explorationBlockSize i := by
    conv_lhs => rw [← G.image_range_explorationBlock]
    rw [sum_image fun i hi j hj hij ↦
      G.injOn_explorationBlock (mem_range.1 hi) (mem_range.1 hj) hij]
    simp_rw [explorationBlockSize_def]
  rw [← hsub, ← hsum, G.sum_explorationBlocks_sub]

variable {G} in
/-- The component size of a vertex in an exploration block equals the length of that block. -/
theorem componentSize_eq_of_mem_explorationBlockVertices {b : ℕ × ℕ}
    (hb : b ∈ G.explorationBlocks) {v : V} (hv : v ∈ G.explorationBlockVertices b) :
    G.componentSize v = b.2 - b.1 := by
  rw [componentSize_def, Nat.card_coe_set_eq, G.ncard_supp_eq_of_mem_explorationBlockVertices hb hv]

/-- Rank zero of the exploration blocks equals the size of the largest connected component,
including on empty graphs. -/
theorem explorationBlockSize_zero : G.explorationBlockSize 0 = G.maxComponentSize := by
  by_cases hV : IsEmpty V
  · simp [explorationBlockSize_def]
  rw [not_isEmpty_iff] at hV
  have hpos : 0 < #G.explorationBlocks := by
    rw [card_pos, ← ne_empty_iff_nonempty, Ne, explorationBlocks_eq_empty_iff]
    exact not_isEmpty_iff.2 hV
  apply le_antisymm
  · have hb : G.explorationBlock 0 ∈ G.explorationBlocks :=
      G.explorationBlock_mem_explorationBlocks_iff.2 hpos
    obtain ⟨v, hv⟩ := G.explorationBlockVertices_nonempty hb
    rw [explorationBlockSize_def, ← componentSize_eq_of_mem_explorationBlockVertices hb hv]
    exact G.componentSize_le_maxComponentSize v
  · refine maxComponentSize_le_iff.2 fun v ↦ ?_
    obtain ⟨b, ⟨hb, hsupp⟩, -⟩ :=
      G.existsUnique_explorationBlockVertices_eq_supp (G.connectedComponentMk v)
    have hv : v ∈ G.explorationBlockVertices b := by
      rw [← mem_coe, hsupp]
      exact ConnectedComponent.connectedComponentMk_mem
    rw [componentSize_eq_of_mem_explorationBlockVertices hb hv]
    rw [← G.image_range_explorationBlock, mem_image] at hb
    obtain ⟨i, -, rfl⟩ := hb
    exact G.antitone_explorationBlockSize (Nat.zero_le i)

end SimpleGraph
