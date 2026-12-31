/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.SimpleGraph.Exploration.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Blocks of the exploration of a finite graph and connected components

The boundaries of the exploration of a finite graph `G` cut the time interval
`[0, Fintype.card V)` into half-open blocks `[l, r)`. This file proves that the exploration
processes one connected component of `G` during each block, so that the component sizes are the
lengths of the blocks, which are read off from the exploration walk.

It also counts the edges of a component. Every vertex of a block other than the first is
discovered exactly once, which accounts for the `r - l - 1` edges of a spanning tree. The other
edges are those joining the current vertex to another waiting vertex; their number is the
*surplus* of the block. At each step there are at most
`TauCeti.ExplorationState.slots` such edges, so the surplus is at most the sum of these heights
of the walk above its running minimum.

## Main definitions

* `SimpleGraph.explorationBlocks`: the pairs of successive boundaries of the exploration.
* `SimpleGraph.explorationBlockVertices`: the vertices processed during a block.
* `TauCeti.ExplorationState.surplusNeighbors`: the neighbours of the current vertex among the
  other waiting vertices.
* `SimpleGraph.explorationSurplus`, `SimpleGraph.explorationOpportunities`: the number of
  surplus edges met during a block, and the number of pairs which could be such edges.

## Main results

* `SimpleGraph.existsUnique_mem_explorationBlocks_of_lt`: the blocks partition the steps.
* `SimpleGraph.coe_explorationBlockVertices_eq_supp`: the vertices processed during a block form
  a connected component.
* `SimpleGraph.existsUnique_explorationBlockVertices_eq_supp`: every connected component is
  processed during exactly one block.
* `SimpleGraph.ncard_supp_eq_of_mem_explorationBlockVertices`: the size of a component is the
  length of its block.
* `SimpleGraph.ncard_edgeSet_induce_explorationBlockVertices`: a component processed during the
  block `[l, r)` has `r - l - 1` edges plus its surplus.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752 (2024), §7.1.
* D. Aldous, *Brownian excursions, critical random graphs and the multiplicative coalescent*,
  Ann. Probab. 25 (1997), §1.3, (4)–(7).
-/

public section

open Finset

namespace TauCeti.ExplorationState

variable {V : Type*} [Fintype V] [LinearOrder V] {s : ExplorationState V} {G : SimpleGraph V}

open scoped Classical in
/-- The neighbours in `G` of the current vertex among the other waiting vertices. The edges to
them are not used to discover a vertex, so they are extra edges of the component. -/
noncomputable def surplusNeighbors (s : ExplorationState V) (G : SimpleGraph V) : Finset V :=
  (s.waiting \ s.current).filter fun v ↦ ∃ u ∈ s.current, G.Adj u v

@[simp]
theorem mem_surplusNeighbors {v : V} :
    v ∈ s.surplusNeighbors G ↔
      (v ∈ s.waiting ∧ v ∉ s.current) ∧ ∃ u ∈ s.current, G.Adj u v := by
  unfold surplusNeighbors
  classical
  rw [mem_filter, mem_sdiff]

/-- The other waiting vertices are the possible surplus neighbours. -/
theorem card_surplusNeighbors_le_slots (s : ExplorationState V) (G : SimpleGraph V) :
    #(s.surplusNeighbors G) ≤ s.slots := by
  rw [slots_def]
  exact card_le_card fun v hv ↦ mem_sdiff.2 (mem_surplusNeighbors.1 hv).1

/-- A discovered vertex was not waiting. -/
theorem disjoint_discoveries_surplusNeighbors (s : ExplorationState V) (G : SimpleGraph V) :
    Disjoint (s.discoveries G) (s.surplusNeighbors G) := by
  rw [disjoint_left]
  intro v hv hw
  exact (mem_unseen.1 (discoveries_subset_unseen G hv)).2.1 (mem_surplusNeighbors.1 hw).1.1

/-- The discoveries and the surplus neighbours together are the neighbours of the current vertex
that are not processed after the step. -/
theorem mem_discoveries_union_surplusNeighbors (h : Disjoint s.processed s.waiting) {v : V} :
    v ∈ s.discoveries G ∪ s.surplusNeighbors G ↔
      v ∉ (s.step G).processed ∧ ∃ u ∈ s.current, G.Adj u v := by
  have : v ∈ s.processed → v ∉ s.waiting := fun hv ↦ disjoint_left.1 h hv
  simp only [mem_union, mem_discoveries, mem_unseen, mem_surplusNeighbors, step_processed,
    ← or_and_right]
  refine and_congr_left' ?_
  by_cases hw : v ∈ s.waiting <;> tauto

end TauCeti.ExplorationState

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)

/-! ### The blocks -/

open scoped Classical in
/-- The blocks of the exploration of `G`: the pairs `(l, r)` of successive boundaries up to the
final step. The pair `(l, r)` stands for the steps `l ≤ k < r`. -/
noncomputable def explorationBlocks : Finset (ℕ × ℕ) :=
  (range (Fintype.card V + 1) ×ˢ range (Fintype.card V + 1)).filter fun b ↦
    b.1 < b.2 ∧ G.IsExplorationBoundary b.1 ∧ G.IsExplorationBoundary b.2 ∧
      ∀ k, b.1 < k → k < b.2 → ¬ G.IsExplorationBoundary k

/-- The vertices processed during the steps `b.1 ≤ k < b.2`. -/
noncomputable def explorationBlockVertices (b : ℕ × ℕ) : Finset V :=
  (G.explorationState b.2).processed \ (G.explorationState b.1).processed

/-- The number of edges joining the current vertex to another waiting vertex, summed over the
steps `b.1 ≤ k < b.2`. For a block these are the edges of the component beyond a spanning
tree, by `SimpleGraph.ncard_edgeSet_induce_explorationBlockVertices`. -/
noncomputable def explorationSurplus (b : ℕ × ℕ) : ℕ :=
  ∑ i ∈ Ico b.1 b.2, #((G.explorationState i).surplusNeighbors G)

/-- The number of pairs of a current vertex and another waiting vertex, over the steps
`b.1 ≤ k < b.2`: the possible surplus edges. -/
noncomputable def explorationOpportunities (b : ℕ × ℕ) : ℕ :=
  ∑ i ∈ Ico b.1 b.2, (G.explorationState i).slots

variable {G} {b : ℕ × ℕ}

@[simp]
theorem mem_explorationBlocks :
    b ∈ G.explorationBlocks ↔
      b.1 < b.2 ∧ b.2 ≤ Fintype.card V ∧ G.IsExplorationBoundary b.1 ∧
        G.IsExplorationBoundary b.2 ∧ ∀ k, b.1 < k → k < b.2 → ¬ G.IsExplorationBoundary k := by
  unfold explorationBlocks
  classical
  rw [mem_filter, mem_product, mem_range, mem_range]
  constructor
  · rintro ⟨⟨-, h₂⟩, h, h'⟩
    exact ⟨h, by omega, h'⟩
  · rintro ⟨h, h₂, h'⟩
    exact ⟨⟨by omega, by omega⟩, h, h'⟩

variable (G) in
theorem explorationSurplus_def (b : ℕ × ℕ) :
    G.explorationSurplus b = ∑ i ∈ Ico b.1 b.2, #((G.explorationState i).surplusNeighbors G) :=
  (rfl)

variable (G) in
theorem explorationOpportunities_def (b : ℕ × ℕ) :
    G.explorationOpportunities b = ∑ i ∈ Ico b.1 b.2, (G.explorationState i).slots :=
  (rfl)

variable (G) in
theorem explorationSurplus_le_explorationOpportunities (b : ℕ × ℕ) :
    G.explorationSurplus b ≤ G.explorationOpportunities b :=
  sum_le_sum fun i _ ↦ (G.explorationState i).card_surplusNeighbors_le_slots G

variable (G) in
/-- A degenerate or reversed interval has no surplus edges. -/
@[simp]
theorem explorationSurplus_of_le {b : ℕ × ℕ} (h : b.2 ≤ b.1) : G.explorationSurplus b = 0 := by
  rw [explorationSurplus_def, Ico_eq_empty_of_le h, sum_empty]

variable (G) in
/-- A degenerate or reversed interval has no surplus opportunities. -/
@[simp]
theorem explorationOpportunities_of_le {b : ℕ × ℕ} (h : b.2 ≤ b.1) :
    G.explorationOpportunities b = 0 := by
  rw [explorationOpportunities_def, Ico_eq_empty_of_le h, sum_empty]

/-- Every step before the final one belongs to exactly one block. -/
theorem existsUnique_mem_explorationBlocks_of_lt {i : ℕ} (hi : i < Fintype.card V) :
    ∃! b, b ∈ G.explorationBlocks ∧ i ∈ Ico b.1 b.2 := by
  classical
  -- The block starts at the last boundary up to `i` and ends at the first one after `i`.
  have hr : ∃ r, i < r ∧ G.IsExplorationBoundary r := ⟨_, hi, G.isExplorationBoundary_card⟩
  have hl₀ := Nat.findGreatest_spec (P := G.IsExplorationBoundary) (Nat.zero_le i)
    G.isExplorationBoundary_zero
  have hl₁ := Nat.findGreatest_le (P := G.IsExplorationBoundary) i
  obtain ⟨hr₁, hr₀⟩ := Nat.find_spec hr
  refine ⟨(Nat.findGreatest G.IsExplorationBoundary i, Nat.find hr),
    ⟨mem_explorationBlocks.2 ⟨by dsimp only; omega,
      Nat.find_min' hr ⟨hi, G.isExplorationBoundary_card⟩, hl₀, hr₀, fun k h₁ h₂ hk ↦ ?_⟩,
      mem_Ico.2 ⟨hl₁, hr₁⟩⟩, ?_⟩
  · rcases le_or_gt k i with hki | hki
    · exact Nat.findGreatest_is_greatest h₁ hki hk
    · exact Nat.find_min hr h₂ ⟨hki, hk⟩
  · rintro ⟨l, r⟩ ⟨hb, hib⟩
    obtain ⟨-, -, hl, hr', hlr⟩ := mem_explorationBlocks.1 hb
    dsimp only at hl hr' hlr hib
    rw [mem_Ico] at hib
    have h₁ : l ≤ Nat.findGreatest G.IsExplorationBoundary i := Nat.le_findGreatest hib.1 hl
    have h₂ : Nat.find hr ≤ r := Nat.find_min' hr ⟨hib.2, hr'⟩
    refine Prod.ext (h₁.eq_of_not_lt fun h ↦ hlr _ h (by omega) hl₀)
      (h₂.eq_of_not_lt fun h ↦ hlr _ (by omega) h hr₀).symm

variable (G) in
/-- The lengths of the blocks add up to the number of vertices. -/
theorem sum_explorationBlocks_sub : ∑ b ∈ G.explorationBlocks, (b.2 - b.1) = Fintype.card V := by
  have h : G.explorationBlocks.biUnion (fun b ↦ Ico b.1 b.2) = range (Fintype.card V) := by
    ext i
    simp only [mem_biUnion, mem_range]
    refine ⟨fun ⟨b, hb, hi⟩ ↦ ?_, fun hi ↦ (existsUnique_mem_explorationBlocks_of_lt hi).exists⟩
    exact (mem_Ico.1 hi).2.trans_le (mem_explorationBlocks.1 hb).2.1
  rw [← card_range (Fintype.card V), ← h, card_biUnion]
  · simp
  · intro b hb b' hb' hne
    refine Finset.disjoint_left.2 fun i hi hi' ↦ hne ?_
    have hi₀ := (mem_Ico.1 hi).2.trans_le (mem_explorationBlocks.1 hb).2.1
    exact (existsUnique_mem_explorationBlocks_of_lt hi₀).unique ⟨hb, hi⟩ ⟨hb', hi'⟩

variable (G) in
/-- There are at most as many blocks as vertices. -/
theorem card_explorationBlocks_le : #G.explorationBlocks ≤ Fintype.card V := by
  calc #G.explorationBlocks
      = ∑ _ ∈ G.explorationBlocks, 1 := by simp
    _ ≤ ∑ b ∈ G.explorationBlocks, (b.2 - b.1) :=
      sum_le_sum fun b hb ↦ by have := (mem_explorationBlocks.1 hb).1; omega
    _ = Fintype.card V := G.sum_explorationBlocks_sub

variable (G) in
/-- There are no exploration blocks exactly when the graph has no vertices. -/
@[simp]
theorem explorationBlocks_eq_empty_iff : G.explorationBlocks = ∅ ↔ IsEmpty V := by
  constructor
  · intro h
    have hcard := G.sum_explorationBlocks_sub
    rw [h, sum_empty] at hcard
    exact Fintype.card_eq_zero_iff.1 hcard.symm
  · intro _
    rw [← card_eq_zero]
    exact Nat.eq_zero_of_le_zero (G.card_explorationBlocks_le.trans (by simp))

/-! ### The vertices of a block -/

variable (G) in
theorem explorationBlockVertices_def (b : ℕ × ℕ) :
    G.explorationBlockVertices b =
      (G.explorationState b.2).processed \ (G.explorationState b.1).processed :=
  (rfl)

/-- The vertices of a block are the vertices current during it. -/
theorem mem_explorationBlockVertices {v : V} :
    v ∈ G.explorationBlockVertices b ↔ ∃ i ∈ Ico b.1 b.2, v ∈ (G.explorationState i).current := by
  simp only [explorationBlockVertices, mem_sdiff, mem_processed_explorationState_iff, mem_Ico]
  constructor
  · rintro ⟨⟨i, hi, hv⟩, h⟩
    exact ⟨i, ⟨not_lt.1 fun hi' ↦ h ⟨i, hi', hv⟩, hi⟩, hv⟩
  · rintro ⟨i, ⟨hi, hi'⟩, hv⟩
    refine ⟨⟨i, hi', hv⟩, fun ⟨j, hj, hv'⟩ ↦ ?_⟩
    exact Finset.disjoint_left.1
      (G.pairwise_disjoint_current_explorationState (by omega : i ≠ j)) hv hv'

/-- As many vertices are processed during a block as it has steps. -/
theorem card_explorationBlockVertices (hb : b.2 ≤ Fintype.card V) :
    #(G.explorationBlockVertices b) = b.2 - b.1 := by
  rcases le_total b.1 b.2 with h | h
  · rw [explorationBlockVertices, card_sdiff_of_subset
      (G.monotone_processed_explorationState h), G.card_processed_explorationState hb,
      G.card_processed_explorationState (h.trans hb)]
  · rw [explorationBlockVertices, sdiff_eq_empty_iff_subset.2
      (G.monotone_processed_explorationState h), card_empty, Nat.sub_eq_zero_of_le h]

theorem explorationBlockVertices_nonempty (hb : b ∈ G.explorationBlocks) :
    (G.explorationBlockVertices b).Nonempty := by
  obtain ⟨h, h', -⟩ := mem_explorationBlocks.1 hb
  rw [← card_pos, card_explorationBlockVertices h']
  omega

/-- At a boundary, the vertices reachable from a processed vertex are processed: no edge joins the
components already explored to the rest of the graph. -/
theorem IsExplorationBoundary.mem_processed_of_reachable {k : ℕ}
    (hk : G.IsExplorationBoundary k) {u v : V}
    (hu : u ∈ (G.explorationState k).processed) (huv : G.Reachable u v) :
    v ∈ (G.explorationState k).processed :=
  huv.imp_of_adj (fun a b hab ha ↦ by
    simpa [(G.waiting_explorationState_eq_empty_iff hk.le_card).2 hk] using
      G.mem_processed_union_waiting_explorationState_of_adj ha hab) hu

/-- A vertex reachable from a vertex of a block belongs to the block. -/
theorem mem_explorationBlockVertices_of_reachable (hb : b ∈ G.explorationBlocks) {u v : V}
    (hu : u ∈ G.explorationBlockVertices b) (huv : G.Reachable u v) :
    v ∈ G.explorationBlockVertices b := by
  obtain ⟨-, -, hl, hr, -⟩ := mem_explorationBlocks.1 hb
  rw [explorationBlockVertices, mem_sdiff] at hu ⊢
  exact ⟨hr.mem_processed_of_reachable hu.1 huv,
    fun hv ↦ hu.2 (hl.mem_processed_of_reachable hv huv.symm)⟩

/-- During a block, every vertex found since its start is reachable from its first vertex. -/
private theorem reachable_of_mem_of_mem_explorationBlocks (hb : b ∈ G.explorationBlocks) {w : V}
    (hw : w ∈ (G.explorationState b.1).current) {k : ℕ} (hk : b.1 ≤ k) (hk' : k < b.2) {v : V}
    (hv : v ∈ (G.explorationState k).processed ∪ (G.explorationState k).waiting ∪
      (G.explorationState k).current) (hv' : v ∉ (G.explorationState b.1).processed) :
    G.Reachable w v := by
  obtain ⟨-, hbV, hl, -, hlr⟩ := mem_explorationBlocks.1 hb
  induction k, hk using Nat.le_induction generalizing v with
  | base =>
    rw [(G.waiting_explorationState_eq_empty_iff (by omega)).2 hl, union_empty, mem_union] at hv
    rw [card_le_one_iff.1 ExplorationState.card_current_le_one hw (hv.resolve_left hv')]
  | succ k hk ih =>
    -- Something is waiting inside the block, so the current vertex was discovered before.
    have hne : (G.explorationState (k + 1)).waiting.Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, G.waiting_explorationState_eq_empty_iff (by omega)]
      exact hlr _ (by omega) hk'
    rw [union_eq_left.2 ((ExplorationState.current_subset_waiting hne).trans subset_union_right),
      explorationState_succ, ExplorationState.step_processed, ExplorationState.step_waiting] at hv
    by_cases hd : v ∈ (G.explorationState k).discoveries G
    · obtain ⟨-, u, hu, huv⟩ := ExplorationState.mem_discoveries.1 hd
      refine (ih (by omega) (mem_union_right _ hu) fun hu' ↦ ?_).trans huv.reachable
      exact Finset.disjoint_left.1 (G.disjoint_current_processed_explorationState k) hu
        (G.monotone_processed_explorationState hk hu')
    · refine ih (by omega) ?_ hv'
      simp only [mem_union, mem_sdiff] at hv ⊢
      tauto

/-- Any two vertices of a block are joined by a path. -/
theorem reachable_of_mem_explorationBlockVertices (hb : b ∈ G.explorationBlocks) {u v : V}
    (hu : u ∈ G.explorationBlockVertices b) (hv : v ∈ G.explorationBlockVertices b) :
    G.Reachable u v := by
  obtain ⟨h, h', -⟩ := mem_explorationBlocks.1 hb
  obtain ⟨w, hw⟩ := card_pos.1
    ((G.card_current_explorationState (h.trans_le h')).symm ▸ Nat.one_pos)
  have key {x : V} (hx : x ∈ G.explorationBlockVertices b) : G.Reachable w x := by
    obtain ⟨i, hi, hxi⟩ := mem_explorationBlockVertices.1 hx
    rw [mem_Ico] at hi
    exact reachable_of_mem_of_mem_explorationBlocks hb hw hi.1 hi.2 (mem_union_right _ hxi)
      (mem_sdiff.1 hx).2
  exact (key hu).symm.trans (key hv)

/-- The vertices processed during a block form the connected component of any of them. -/
theorem coe_explorationBlockVertices_eq_supp (hb : b ∈ G.explorationBlocks) {v : V}
    (hv : v ∈ G.explorationBlockVertices b) :
    (G.explorationBlockVertices b : Set V) = (G.connectedComponentMk v).supp := by
  ext w
  rw [mem_coe, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ⟨fun hw ↦ reachable_of_mem_explorationBlockVertices hb hw hv,
    fun hw ↦ mem_explorationBlockVertices_of_reachable hb hv hw.symm⟩

/-- The size of a connected component is the length of the block processing it. -/
theorem ncard_supp_eq_of_mem_explorationBlockVertices (hb : b ∈ G.explorationBlocks) {v : V}
    (hv : v ∈ G.explorationBlockVertices b) :
    (G.connectedComponentMk v).supp.ncard = b.2 - b.1 := by
  rw [← coe_explorationBlockVertices_eq_supp hb hv, Set.ncard_coe_finset,
    card_explorationBlockVertices (mem_explorationBlocks.1 hb).2.1]

/-- Every connected component is processed during exactly one block. -/
theorem existsUnique_explorationBlockVertices_eq_supp (c : G.ConnectedComponent) :
    ∃! b, b ∈ G.explorationBlocks ∧ (G.explorationBlockVertices b : Set V) = c.supp := by
  induction c using ConnectedComponent.ind with | _ v
  obtain ⟨i, hi, hv⟩ : ∃ i < Fintype.card V, v ∈ (G.explorationState i).current := by
    rw [← G.mem_processed_explorationState_iff, G.processed_explorationState_of_le le_rfl]
    exact mem_univ v
  obtain ⟨b, ⟨hb, hib⟩, huniq⟩ := existsUnique_mem_explorationBlocks_of_lt (G := G) hi
  refine ⟨b, ⟨hb, coe_explorationBlockVertices_eq_supp hb
    (mem_explorationBlockVertices.2 ⟨i, hib, hv⟩)⟩, fun b' ⟨hb', h⟩ ↦ huniq b' ⟨hb', ?_⟩⟩
  have hv' : v ∈ (G.explorationBlockVertices b' : Set V) :=
    h ▸ ConnectedComponent.connectedComponentMk_mem
  obtain ⟨j, hj, hvj⟩ := mem_explorationBlockVertices.1 (mem_coe.1 hv')
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.1 (G.pairwise_disjoint_current_explorationState hne) hv hvj
  exact hij ▸ hj

/-! ### The edges of a block -/

/-- Inside a block, the number of waiting vertices is the number of discoveries since the start
of the block, minus the number of steps after the first. -/
private theorem card_waiting_add_eq_sum_card_discoveries (hb : b ∈ G.explorationBlocks) {k : ℕ}
    (hk : b.1 + 1 ≤ k) (hk' : k ≤ b.2) :
    #(G.explorationState k).waiting + (k - b.1 - 1) =
      ∑ i ∈ Ico b.1 k, #((G.explorationState i).discoveries G) := by
  obtain ⟨-, hbV, hl, -, hlr⟩ := mem_explorationBlocks.1 hb
  have hstep (j : ℕ) : #(G.explorationState (j + 1)).waiting =
      #(G.explorationState j).waiting - 1 + #((G.explorationState j).discoveries G) := by
    rw [explorationState_succ, ExplorationState.card_step_waiting,
      ExplorationState.slots_eq_card_waiting_sub_one]
  induction k, hk using Nat.le_induction with
  | base =>
    rw [hstep, (G.waiting_explorationState_eq_empty_iff (by omega)).2 hl]
    simp
  | succ k hk ih =>
    have hne : #(G.explorationState k).waiting ≠ 0 := by
      rw [Ne, card_eq_zero, G.waiting_explorationState_eq_empty_iff (by omega)]
      exact hlr _ (by omega) (by omega)
    have := hstep k
    rw [sum_Ico_succ_top (by omega), ← ih (by omega)]
    omega

/-- The numbers of vertices discovered at the steps of a block add up to one less than the length
of the block. -/
theorem sum_card_discoveries_of_mem_explorationBlocks (hb : b ∈ G.explorationBlocks) :
    ∑ i ∈ Ico b.1 b.2, #((G.explorationState i).discoveries G) = b.2 - b.1 - 1 := by
  obtain ⟨h, h', -, hr, -⟩ := mem_explorationBlocks.1 hb
  rw [← card_waiting_add_eq_sum_card_discoveries hb h le_rfl,
    (G.waiting_explorationState_eq_empty_iff h').2 hr, card_empty, zero_add]

variable (G) in
/-- The edges from the vertex current at step `i` to vertices processed at a later step. -/
private noncomputable def laterEdges (i : ℕ) : Finset (Sym2 V) :=
  ((G.explorationState i).current ×ˢ ((G.explorationState i).discoveries G ∪
    (G.explorationState i).surplusNeighbors G)).image fun x ↦ s(x.1, x.2)

private theorem mem_laterEdges {i : ℕ} {e : Sym2 V} :
    e ∈ G.laterEdges i ↔ ∃ u ∈ (G.explorationState i).current,
      ∃ v ∉ (G.explorationState (i + 1)).processed, G.Adj u v ∧ s(u, v) = e := by
  simp only [laterEdges, mem_image, mem_product, Prod.exists,
    ExplorationState.mem_discoveries_union_surplusNeighbors
      (G.disjoint_processed_waiting_explorationState i), explorationState_succ]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, u', hu', h⟩, rfl⟩
    exact ⟨u, hu, v, hv, card_le_one_iff.1 ExplorationState.card_current_le_one hu' hu ▸ h, rfl⟩
  · rintro ⟨u, hu, v, hv, h, rfl⟩
    exact ⟨u, v, ⟨hu, hv, u, hu, h⟩, rfl⟩

private theorem card_laterEdges {i : ℕ} (hi : i < Fintype.card V) :
    #(G.laterEdges i) = #((G.explorationState i).discoveries G) +
      #((G.explorationState i).surplusNeighbors G) := by
  obtain ⟨u, hu⟩ := card_eq_one.1 (G.card_current_explorationState hi)
  rw [laterEdges, hu, card_image_of_injOn, card_product, card_singleton, one_mul,
    card_union_of_disjoint (ExplorationState.disjoint_discoveries_surplusNeighbors _ G)]
  rintro ⟨x, v⟩ hx ⟨y, w⟩ hy (h : s(x, v) = s(y, w))
  simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff] at hx hy
  obtain ⟨rfl, -⟩ := hx
  obtain ⟨rfl, -⟩ := hy
  rw [Sym2.congr_right.1 h]

/-- Every edge is met once, at the step processing the first of its ends. -/
private theorem pairwise_disjoint_laterEdges : Pairwise fun i j ↦
    Disjoint (G.laterEdges i) (G.laterEdges j) := by
  refine Pairwise.of_lt fun i j hij ↦ Finset.disjoint_left.2 fun e hi hj ↦ ?_
  obtain ⟨u, hu, v, -, -, rfl⟩ := mem_laterEdges.1 hi
  obtain ⟨u', hu', v', hv', -, h⟩ := mem_laterEdges.1 hj
  -- The first end `u` is processed before step `j`, so it is neither `u'` nor `v'`.
  have hu₁ : u ∈ (G.explorationState j).processed :=
    G.mem_processed_explorationState_iff.2 ⟨i, hij, hu⟩
  rcases Sym2.mem_iff.1 (h ▸ Sym2.mem_mk_left u v : u ∈ s(u', v')) with rfl | rfl
  · exact Finset.disjoint_left.1 (G.disjoint_current_processed_explorationState j) hu' hu₁
  · exact hv' (G.monotone_processed_explorationState j.le_succ hu₁)

/-- The edges with both ends in a block are the edges met while processing it. -/
private theorem mem_biUnion_laterEdges (hb : b ∈ G.explorationBlocks) {u v : V} :
    s(u, v) ∈ (Ico b.1 b.2).biUnion G.laterEdges ↔ G.Adj u v ∧
      u ∈ G.explorationBlockVertices b ∧ v ∈ G.explorationBlockVertices b := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨x, hx, y, -, hxy, he⟩ := mem_laterEdges.1 he
    have hx' := mem_explorationBlockVertices.2 ⟨i, hi, hx⟩
    have hy' := mem_explorationBlockVertices_of_reachable hb hx' hxy.reachable
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hxy, hx', hy'⟩, ⟨hxy.symm, hy', hx'⟩]
  · rintro ⟨huv, hu, hv⟩
    obtain ⟨i, hi, hui⟩ := mem_explorationBlockVertices.1 hu
    obtain ⟨j, hj, hvj⟩ := mem_explorationBlockVertices.1 hv
    have key {x y : V} {i j : ℕ} (hij : i < j) (hx : x ∈ (G.explorationState i).current)
        (hy : y ∈ (G.explorationState j).current) (hxy : G.Adj x y) : s(x, y) ∈ G.laterEdges i :=
      mem_laterEdges.2 ⟨x, hx, y, fun hy' ↦ Finset.disjoint_left.1
        (G.disjoint_current_processed_explorationState j) hy
        (G.monotone_processed_explorationState hij hy'), hxy, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ⟨i, hi, key hij hui hvj huv⟩
    · exact (huv.ne (card_le_one_iff.1 ExplorationState.card_current_le_one hui hvj)).elim
    · exact ⟨j, hj, Sym2.eq_swap ▸ key hij hvj hui huv.symm⟩

/-- The number of edges of the component processed during a block: one for each vertex but the
first, and the surplus. -/
theorem ncard_edgeSet_induce_explorationBlockVertices (hb : b ∈ G.explorationBlocks) :
    (G.induce (G.explorationBlockVertices b : Set V)).edgeSet.ncard =
      b.2 - b.1 - 1 + G.explorationSurplus b := by
  classical
  have hedges : G.edgeFinset ∩ (G.explorationBlockVertices b).sym2 =
      (Ico b.1 b.2).biUnion G.laterEdges := by
    ext e
    induction e using Sym2.ind with | _ u v
    simp [mem_biUnion_laterEdges hb, -mem_biUnion]
  have hcard := congrArg card
    (map_edgeFinset_induce (s := (G.explorationBlockVertices b : Set V)) (G := G))
  rw [card_map, toFinset_coe, hedges,
    card_biUnion fun i _ j _ hij ↦ pairwise_disjoint_laterEdges hij] at hcard
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_card_discoveries_of_mem_explorationBlocks hb,
    explorationSurplus, ← sum_add_distrib, ← sum_congr rfl fun i hi ↦ card_laterEdges
      ((mem_Ico.1 hi).2.trans_le (mem_explorationBlocks.1 hb).2.1)]
  convert hcard

end SimpleGraph
