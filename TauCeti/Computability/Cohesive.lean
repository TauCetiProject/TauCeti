/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Preorder.Finite

/-!
# Cohesive sets

A set `G` of naturals is cohesive for a sequence of sets `R 0, R 1, …` when it is infinite and,
for each `i`, either almost all of `G` lies in `R i` or almost all of `G` lies outside `R i`.
Cohesive sets are the solutions of the cohesiveness principle `COH` of reverse mathematics, a
consequence of Ramsey's theorem for pairs.

Every sequence has a cohesive set (`Set.exists_isCohesive`): refining `ℕ` successively by the
sets `R i`, keeping an infinite part at each step, gives a decreasing sequence of infinite sets,
and the set of the `n`-th elements of the `n`-th stages is almost contained in every stage.

## Main definitions

* `Set.IsCohesive`: the set `G` is cohesive for the sequence `R`.

## Main results

* `Set.exists_isCohesive`: every sequence of sets of naturals has a cohesive set.
* `Set.IsCohesive.mono`: an infinite subset of a cohesive set is cohesive.
* `Set.IsCohesive.eventually_mem_or_eventually_notMem`,
  `Set.IsCohesive.exists_eventually_decide_mem`: membership along a sequence tending to infinity
  and eventually inside a cohesive set eventually stabilizes in each column.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Section 8.4.
-/

public section

namespace Set

/-- The set `G` is **cohesive** for the sequence of sets `R`: `G` is infinite, and for each `i`
it is almost contained in `R i` or almost disjoint from it. -/
def IsCohesive (G : Set ℕ) (R : ℕ → Set ℕ) : Prop :=
  G.Infinite ∧ ∀ i, (G ∩ R i).Finite ∨ (G \ R i).Finite

theorem isCohesive_iff {G : Set ℕ} {R : ℕ → Set ℕ} :
    IsCohesive G R ↔ G.Infinite ∧ ∀ i, (G ∩ R i).Finite ∨ (G \ R i).Finite :=
  Iff.rfl

/-- A cohesive set is infinite. -/
theorem IsCohesive.infinite {G : Set ℕ} {R : ℕ → Set ℕ} (h : IsCohesive G R) : G.Infinite :=
  h.1

/-- A cohesive set is almost contained in each `R i` or almost disjoint from it. -/
theorem IsCohesive.finite_inter_or_finite_diff {G : Set ℕ} {R : ℕ → Set ℕ} (h : IsCohesive G R)
    (i : ℕ) : (G ∩ R i).Finite ∨ (G \ R i).Finite :=
  h.2 i

/-- An infinite subset of a cohesive set is cohesive. -/
theorem IsCohesive.mono {G H : Set ℕ} {R : ℕ → Set ℕ} (h : IsCohesive G R) (hHG : H ⊆ G)
    (hH : H.Infinite) : IsCohesive H R :=
  ⟨hH, fun i => (h.2 i).imp (fun hi => hi.subset (inter_subset_inter_left _ hHG))
    fun hi => hi.subset (sdiff_subset_sdiff_left hHG)⟩

/-- If `G` is cohesive for `R` and `p : ℕ → ℕ` tends to infinity while eventually lying in `G`,
then for each `i` either `p n ∈ R i` eventually holds or `p n ∉ R i` eventually holds. -/
theorem IsCohesive.eventually_mem_or_eventually_notMem {G : Set ℕ} {R : ℕ → Set ℕ}
    (h : IsCohesive G R) {p : ℕ → ℕ} (hp : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hmem : ∀ᶠ n in Filter.atTop, p n ∈ G) (i : ℕ) :
    (∀ᶠ n in Filter.atTop, p n ∈ R i) ∨ (∀ᶠ n in Filter.atTop, p n ∉ R i) := by
  rcases h.finite_inter_or_finite_diff i with h0 | h1
  · obtain ⟨M, hM⟩ := h0.bddAbove
    exact Or.inr <|
      Filter.Eventually.mono (Filter.inter_mem (hp (Filter.eventually_gt_atTop M)) hmem)
        fun n ⟨hn, hnG⟩ hR => absurd (hM ⟨hnG, hR⟩) (not_le_of_gt hn)
  · obtain ⟨M, hM⟩ := h1.bddAbove
    exact Or.inl <|
      Filter.Eventually.mono (Filter.inter_mem (hp (Filter.eventually_gt_atTop M)) hmem)
        fun n ⟨hn, hnG⟩ => by_contra fun hR => absurd (hM ⟨hnG, hR⟩) (not_le_of_gt hn)

/-- If `G` is cohesive for `R` and `p : ℕ → ℕ` tends to infinity while eventually lying in `G`,
then there is a Boolean sequence `d : ℕ → Bool` such that `decide (p n ∈ R i)` eventually equals
`d i` for every `i`. -/
theorem IsCohesive.exists_eventually_decide_mem {G : Set ℕ} {R : ℕ → Set ℕ}
    (h : IsCohesive G R) {p : ℕ → ℕ} (hp : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hmem : ∀ᶠ n in Filter.atTop, p n ∈ G) [∀ i, DecidablePred (· ∈ R i)] :
    ∃ d : ℕ → Bool, ∀ i, ∀ᶠ n in Filter.atTop, decide (p n ∈ R i) = d i := by
  have hev : ∀ i, ∃ b : Bool, ∀ᶠ n in Filter.atTop, decide (p n ∈ R i) = b := fun i =>
    (h.eventually_mem_or_eventually_notMem hp hmem i).elim
      (fun h1 => ⟨true, h1.mono fun _ hn => decide_eq_true hn⟩)
      (fun h0 => ⟨false, h0.mono fun _ hn => decide_eq_false hn⟩)
  exact ⟨fun i => (hev i).choose, fun i => (hev i).choose_spec⟩

/-- One refinement step towards a cohesive set: the part of `G` inside `T` if it is infinite,
and the part of `G` outside `T` otherwise. -/
private noncomputable def cohesiveStep (G T : Set ℕ) : Set ℕ :=
  open Classical in if (G ∩ T).Infinite then G ∩ T else G \ T

private theorem cohesiveStep_subset (G T : Set ℕ) : cohesiveStep G T ⊆ G := by
  unfold cohesiveStep
  split_ifs
  exacts [inter_subset_left, sdiff_subset]

private theorem infinite_cohesiveStep {G : Set ℕ} (hG : G.Infinite) (T : Set ℕ) :
    (cohesiveStep G T).Infinite := by
  unfold cohesiveStep
  split_ifs with h
  · exact h
  · rw [← sdiff_self_inter]
    exact hG.sdiff (not_infinite.1 h)

/-- The decreasing sequence of infinite sets obtained by refining `ℕ` successively by the sets
`R 0, R 1, …`. -/
private noncomputable def cohesiveNest (R : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => univ
  | i + 1 => cohesiveStep (cohesiveNest R i) (R i)

private theorem infinite_cohesiveNest (R : ℕ → Set ℕ) (i : ℕ) : (cohesiveNest R i).Infinite := by
  induction i with
  | zero => exact infinite_univ
  | succ i ih => exact infinite_cohesiveStep ih (R i)

private theorem antitone_cohesiveNest (R : ℕ → Set ℕ) : Antitone (cohesiveNest R) :=
  antitone_nat_of_succ_le fun _ => cohesiveStep_subset _ _

/-- Each later stage of the nest lies inside `R i` or outside it, with the choice made at
stage `i + 1`. -/
private theorem cohesiveNest_subset_or (R : ℕ → Set ℕ) (i : ℕ) :
    cohesiveNest R (i + 1) ⊆ R i ∨ cohesiveNest R (i + 1) ⊆ (R i)ᶜ := by
  simp only [cohesiveNest, cohesiveStep]
  split_ifs
  exacts [Or.inl inter_subset_right, Or.inr fun _ hx => hx.2]

/-- **Every sequence of sets of naturals has a cohesive set.** -/
theorem exists_isCohesive (R : ℕ → Set ℕ) : ∃ G, IsCohesive G R := by
  set N := cohesiveNest R
  have hN := infinite_cohesiveNest R
  -- `g n` is the `n`-th element of the `n`-th stage, so `n ≤ g n` and `g n ∈ N n`
  set g : ℕ → ℕ := fun n => Nat.nth (· ∈ N n) n
  have hgN (n : ℕ) : g n ∈ N n := Nat.nth_mem_of_infinite (hN n) n
  have hle (n : ℕ) : n ≤ g n := (Nat.nth_strictMono (hN n)).id_le n
  -- all but finitely many elements of `range g` lie in each stage
  have hfin (i : ℕ) : (range g \ N i).Finite := by
    refine ((finite_Iio i).image g).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, mem_Iio.2 (lt_of_not_ge fun hin => hn ?_), rfl⟩
    exact antitone_cohesiveNest R hin (hgN n)
  refine ⟨range g, infinite_of_forall_exists_gt fun a => ?_, fun i => ?_⟩
  · exact ⟨g (a + 1), ⟨a + 1, rfl⟩, (Nat.lt_succ_self a).trans_le (hle _)⟩
  · rcases cohesiveNest_subset_or R i with h | h
    · exact Or.inr ((hfin (i + 1)).subset fun x hx => ⟨hx.1, fun hxN => hx.2 (h hxN)⟩)
    · exact Or.inl ((hfin (i + 1)).subset fun x hx => ⟨hx.1, fun hxN => h hxN hx.2⟩)

end Set
