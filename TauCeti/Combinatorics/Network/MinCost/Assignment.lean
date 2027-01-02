/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.MinCost.Transportation

import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.Finset.Swap
import TauCeti.Algebra.Order.Group.ZMultiples
import TauCeti.Algebra.Order.Monoid.Unbundled.MinMax
import TauCeti.Combinatorics.Network.Cycle.Weights
import TauCeti.Combinatorics.Network.Potential

/-!
# The assignment problem and Egerváry's theorem

For weights on two finite sets with values in a linearly ordered additive commutative group,
the greatest weight of a partial matching equals the least total of a weighted vertex cover.
Weights may have any sign, the sides may differ in size, and an optimal cover can be chosen in
any additive subgroup containing the weights. This follows from the assignment problem, which
asks for a cheapest bijection between equally large sets.

* `TauCeti.matchingWeight`, `TauCeti.IsWeightCover` and `TauCeti.weightCoverTotals`: the weight
  of a partial bijection, weighted vertex covers and the set of their totals.
* `TauCeti.exists_equiv_forall_add_eq`: a cheapest bijection has prices tight on its pairs.
* `TauCeti.Transportation.exists_equiv_sum_eq_prices`: over an ordered ring this bijection is
  optimal among all transport plans with unit marginals.
* `TauCeti.IsWeightCover.matchingWeight_le` is weak duality, and
  `TauCeti.IsWeightCover.isGreatest_isLeast` certifies optimal pairs.
* `TauCeti.egervary`: the min–max equality, with a cover in a given subgroup.
* `TauCeti.exists_isLeast_weightCoverTotals_of_eq_zero_or_eq`: weights in `{0, b}` have an
  optimal cover in `{0, b}`.

## References

* J. Egerváry (1931), as cited by A. Schrijver, *A Course in Combinatorial Optimization*
  (2017), Corollary 3.7b and Theorem 3.8, pp. 52–53, for real and integer weights.
-/

public section

namespace TauCeti

open Finset Sum

variable {ι κ K : Type*}

/-! ## Prices of a cheapest bijection -/

section Prices

variable [Fintype ι] [AddCommGroup K]

-- Closing up a path gives a permutation that moves its vertices along the arrows.
private theorem exists_perm_sum_eq {d : ι → ι → K} (hd : ∀ i, d i i = 0) {s t : ι}
    {q : ArrowWalk (fun _ _ : ι ↦ Unit) s t} (hq : q.IsPath) :
    ∃ τ : Equiv.Perm ι, τ t = s ∧ (∀ x ∉ q.vertices, τ x = x) ∧
      walkWeight (fun x y _ ↦ d x y) q + d t s = ∑ x, d x (τ x) := by
  classical
  induction q with
  | nil => exact ⟨.refl ι, rfl, fun _ _ ↦ rfl, by simp [hd]⟩
  | @cons b b' q e ih =>
    obtain ⟨τ, hτ, hfix, hsum⟩ := ih hq.of_cons
    have hb : b ∈ ArrowWalk.vertices q := @Quiver.Path.end_mem_vertices ι ⟨_⟩ _ _ q
    have hb' := hq.target_notMem_vertices_of_cons
    refine ⟨(Equiv.swap b b').trans τ, by simp [hτ], fun x hx ↦ ?_, ?_⟩
    · simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton, not_or] at hx
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hb hx.1).symm hx.2, hfix x hx.1]
    · -- Only the last two vertices of the path change their images.
      have h := sum_swap_apply_add (fun x y ↦ d x (τ y)) (mem_univ b) (mem_univ b')
      simp only [hτ, hfix _ hb', hd, add_zero, ← hsum] at h
      simp only [Equiv.trans_apply, eq_sub_of_add_eq h, walkWeight_cons]
      abel

/-- For equally large finite sets some bijection has feasible prices that are tight on each of
its pairs, so its cost is least among all bijections. The prices lie in any additive subgroup
containing the costs. -/
theorem exists_equiv_forall_add_eq [Fintype κ] [LinearOrder K] [IsOrderedAddMonoid K]
    (c : ι → κ → K) (H : AddSubgroup K) (hc : ∀ i j, c i j ∈ H)
    (hcard : Fintype.card ι = Fintype.card κ) :
    ∃ (σ : ι ≃ κ) (u : ι → K) (p : κ → K), (∀ i, u i ∈ H) ∧ (∀ j, p j ∈ H) ∧
      (∀ i j, u i + p j ≤ c i j) ∧ ∀ i, u i + p (σ i) = c i (σ i) := by
  classical
  have : Nonempty (ι ≃ κ) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_min fun σ : ι ≃ κ ↦ ∑ i, c i (σ i)
  -- Along an arrow from `i` to `i'` the partner of `i'` is handed to `i`.
  let w : Assignment (fun _ _ : ι ↦ Unit) K := fun i i' _ ↦ c i (σ i') - c i (σ i)
  have hw : IsConservative w := isConservative_iff_forall_isCycle.2 fun s z hz ↦ by
    cases z with
    | nil => simp
    | cons q e =>
      obtain ⟨τ, -, -, hτ⟩ := exists_perm_sum_eq (d := fun i i' ↦ c i (σ i') - c i (σ i))
        (fun _ ↦ sub_self _) hz.isPath_of_cons
      rw [walkWeight_cons, hτ, sum_sub_distrib]
      exact sub_nonneg.2 (hσ (τ.trans σ))
  obtain ⟨y, hy, hyH⟩ := hw.exists_isPotential_mem H fun i i' _ ↦ H.sub_mem (hc _ _) (hc _ _)
  refine ⟨σ, fun i ↦ c i (σ i) - y i, fun j ↦ y (σ.symm j), fun i ↦ H.sub_mem (hc _ _) (hyH i),
    fun j ↦ hyH _, fun i j ↦ ?_, fun i ↦ by simp⟩
  have h := isPotential_def.1 hy (u := i) (v := σ.symm j) ()
  simp only [w, σ.apply_symm_apply] at h
  rwa [← le_sub_iff_add_le', ← sub_add, add_comm]

end Prices

/-- **The assignment problem.** For equally large finite sets a bijection attains the least
cost among all transport plans with unit marginals. There are feasible prices of the same
value in any additive subgroup containing the costs. -/
theorem Transportation.exists_equiv_sum_eq_prices [Fintype ι] [Fintype κ] [Ring K] [LinearOrder K]
    [IsOrderedRing K] (c : ι → κ → K) (H : AddSubgroup K) (hc : ∀ i j, c i j ∈ H)
    (hcard : Fintype.card ι = Fintype.card κ) :
    ∃ (σ : ι ≃ κ) (u : ι → K) (p : κ → K), (∀ i, u i ∈ H) ∧ (∀ j, p j ∈ H) ∧
      (∀ i j, u i + p j ≤ c i j) ∧ ∑ i, c i (σ i) = ∑ i, u i + ∑ j, p j ∧
      IsLeast {x | ∃ X, IsTransportPlan 1 1 X ∧ transportCost c X = x} (∑ i, c i (σ i)) := by
  classical
  obtain ⟨σ, u, p, hu, hp, hle, htight⟩ := exists_equiv_forall_add_eq c H hc hcard
  have hsum : ∑ i, c i (σ i) = ∑ i, u i + ∑ j, p j := by
    simp only [← htight, sum_add_distrib, σ.sum_comp p]
  refine ⟨σ, u, p, hu, hp, hle, hsum, ⟨_, σ.isTransportPlan_toMatrix_toPEquiv,
    transportCost_toMatrix_toPEquiv c σ⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact hsum.trans_le (by simpa using hX.dual_le_transportCost hle)

/-! ## Matchings and weighted covers -/

/-- Sum the weights of the pairs of a partial bijection. Only the left side needs to be
finite since each left vertex has at most one partner. -/
def matchingWeight [Fintype ι] [AddCommMonoid K] (w : ι → κ → K) (M : ι ≃. κ) : K :=
  ∑ i, ∑ j ∈ (M i).toFinset, w i j

/-- A weighted vertex cover assigns nonnegative values to both sides, with each pair's
weight bounded by the sum at its endpoints. Nonnegativity lets us count unmatched vertices. -/
@[mk_iff]
structure IsWeightCover [Zero K] [Add K] [LE K] (w : ι → κ → K) (u : ι → K) (p : κ → K) : Prop where
  /-- The values on the left are nonnegative. -/
  nonneg_left : ∀ i, 0 ≤ u i
  /-- The values on the right are nonnegative. -/
  nonneg_right : ∀ j, 0 ≤ p j
  /-- The endpoints cover the weight of each pair. -/
  le_add : ∀ i j, w i j ≤ u i + p j

/-- Exchanging the two sides keeps the cover inequalities. -/
theorem isWeightCover_swap_iff [Zero K] [AddCommMagma K] [LE K]
    {w : ι → κ → K} {u : ι → K} {p : κ → K} :
    IsWeightCover (fun j i ↦ w i j) p u ↔ IsWeightCover w u p := by
  simp only [isWeightCover_iff, add_comm (p _), forall_comm (α := κ) (β := ι), and_left_comm]

/-- A cover pulls back along maps on both sides and still covers any smaller weights. -/
theorem IsWeightCover.comp_of_le [Zero K] [Add K] [LE K] [IsTrans K (· ≤ ·)]
    {w : ι → κ → K} {u : ι → K} {p : κ → K} (h : IsWeightCover w u p)
    {ι' κ' : Type*} {v : ι' → κ' → K} (f : ι' → ι) (g : κ' → κ)
    (hv : ∀ i j, v i j ≤ w (f i) (g j)) : IsWeightCover v (u ∘ f) (p ∘ g) :=
  ⟨fun i ↦ h.nonneg_left (f i), fun j ↦ h.nonneg_right (g j),
    fun i j ↦ Trans.trans (hv i j) (h.le_add (f i) (g j))⟩

/-- Capping both sides of a cover at a nonnegative upper bound on the weights
preserves the cover inequalities. -/
theorem IsWeightCover.min_const [AddZeroClass K] [LinearOrder K] [AddLeftMono K] [AddRightMono K]
    {w : ι → κ → K} {u : ι → K} {p : κ → K} (h : IsWeightCover w u p)
    {b : K} (hb : 0 ≤ b) (hw : ∀ i j, w i j ≤ b) :
    IsWeightCover w (fun i ↦ min (u i) b) (fun j ↦ min (p j) b) := by
  refine ⟨fun i ↦ le_min (h.nonneg_left i) hb, fun j ↦ le_min (h.nonneg_right j) hb, ?_⟩
  intro i j
  simpa only [min_eq_left (hw i j)] using
    min_le_min_add_min (h.nonneg_left i) (h.nonneg_right j) hb (h.le_add i j)

section Weight

variable [Fintype ι] [AddCommMonoid K] (w : ι → κ → K)

theorem matchingWeight_def (M : ι ≃. κ) :
    matchingWeight w M = ∑ i, ∑ j ∈ (M i).toFinset, w i j :=
  (rfl)

@[simp] theorem _root_.PEquiv.matchingWeight_zero (M : ι ≃. κ) :
    matchingWeight (0 : ι → κ → K) M = 0 := by
  simp [matchingWeight_def]

@[simp] theorem matchingWeight_add (v : ι → κ → K) (M : ι ≃. κ) :
    matchingWeight (w + v) M = matchingWeight w M + matchingWeight v M := by
  simp [matchingWeight_def, sum_add_distrib]

/-- Raising the weights does not lower the weight of a matching. -/
@[gcongr] theorem matchingWeight_mono [Preorder K] [AddLeftMono K] {w v : ι → κ → K}
    (h : w ≤ v) (M : ι ≃. κ) : matchingWeight w M ≤ matchingWeight v M := by
  simp only [matchingWeight_def]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i j

@[simp] theorem matchingWeight_bot : matchingWeight w ⊥ = 0 := by
  simp [matchingWeight_def]

@[simp] theorem matchingWeight_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) :
    matchingWeight w (PEquiv.single i j) = w i j := by
  rw [matchingWeight_def, sum_eq_single_of_mem i (mem_univ i) fun k _ hk ↦ by
    simp [PEquiv.single_apply_of_ne hk.symm]]
  simp

@[simp] theorem matchingWeight_toPEquiv (σ : ι ≃ κ) :
    matchingWeight w σ.toPEquiv = ∑ i, w i (σ i) := by
  simp [matchingWeight_def]

@[simp] theorem matchingWeight_refl (w : ι → ι → K) :
    matchingWeight w (PEquiv.refl ι) = ∑ i, w i i := by
  simpa only [Equiv.toPEquiv_refl, Equiv.refl_apply] using matchingWeight_toPEquiv w (Equiv.refl ι)

/-- Reversing all matched pairs and transposing the weights preserves the total. -/
@[simp] theorem matchingWeight_symm [Fintype κ] (M : κ ≃. ι) :
    matchingWeight w M.symm = matchingWeight (fun j i ↦ w i j) M := by
  simp only [matchingWeight_def]
  exact sum_comm' fun i j ↦ by simp [PEquiv.eq_some_iff]

end Weight

/-- The weight of a matching is the sum of the weights against its `0`–`1` matrix. -/
theorem matchingWeight_eq_sum_mul_toMatrix [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring K] (w : ι → κ → K) (M : ι ≃. κ) :
    matchingWeight w M = ∑ i, ∑ j, w i j * M.toMatrix i j := by
  rw [matchingWeight_def]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : M i <;> simp [h]

/-- The attainable totals of weighted vertex covers. Finiteness of both sides lets us
charge each vertex once, whether matched or unmatched. -/
def weightCoverTotals [Fintype ι] [Fintype κ] [AddCommMonoid K] [LE K] (w : ι → κ → K) : Set K :=
  {x | ∃ u p, IsWeightCover w u p ∧ ∑ i, u i + ∑ j, p j = x}

@[simp] theorem mem_weightCoverTotals [Fintype ι] [Fintype κ] [AddCommMonoid K] [LE K]
    {w : ι → κ → K} {x : K} :
    x ∈ weightCoverTotals w ↔ ∃ u p, IsWeightCover w u p ∧ ∑ i, u i + ∑ j, p j = x :=
  Iff.rfl

/-- Exchanging the two sides keeps the attainable totals. -/
theorem weightCoverTotals_swap [Fintype ι] [Fintype κ] [AddCommMonoid K] [LE K]
    (w : ι → κ → K) : weightCoverTotals (fun j i ↦ w i j) = weightCoverTotals w := by
  ext x
  rw [mem_weightCoverTotals, exists_comm]
  simp only [mem_weightCoverTotals, isWeightCover_swap_iff, add_comm]

section WeakDuality

variable [AddCommMonoid K] [Preorder K] [AddLeftMono K] [Fintype ι]

/-- Counting a nonnegative value at each matched left vertex gives at most its total. -/
theorem matchingWeight_le_sum_left {u : ι → K} (hu : ∀ i, 0 ≤ u i) (M : ι ≃. κ) :
    matchingWeight (fun i _ ↦ u i) M ≤ ∑ i, u i := by
  rw [matchingWeight_def]
  refine sum_le_sum fun i _ ↦ ?_
  cases M i <;> simp [hu]

variable [Fintype κ] {w : ι → κ → K} {u : ι → K} {p : κ → K}

/-- The same bound for the right vertices, each of which has at most one partner. -/
theorem matchingWeight_le_sum_right (hp : ∀ j, 0 ≤ p j) (M : ι ≃. κ) :
    matchingWeight (fun _ j ↦ p j) M ≤ ∑ j, p j := by
  simpa only [matchingWeight_symm] using matchingWeight_le_sum_left hp M.symm

/-- **Weak duality.** Every matching weighs at most the total of every weighted cover. -/
theorem IsWeightCover.matchingWeight_le (h : IsWeightCover w u p) (M : ι ≃. κ) :
    matchingWeight w M ≤ ∑ i, u i + ∑ j, p j := by
  refine (matchingWeight_mono h.le_add M).trans ((matchingWeight_add _ _ M).trans_le ?_)
  exact add_le_add (matchingWeight_le_sum_left h.nonneg_left M)
    (matchingWeight_le_sum_right h.nonneg_right M)

/-- A matching and a cover of the same value certify both extrema. -/
theorem IsWeightCover.isGreatest_isLeast (h : IsWeightCover w u p) {M : ι ≃. κ} {m : K}
    (hM : matchingWeight w M = m) (ht : ∑ i, u i + ∑ j, p j = m) :
    IsGreatest (Set.range (matchingWeight w)) m ∧ IsLeast (weightCoverTotals w) m := by
  refine ⟨⟨⟨M, hM⟩, Set.forall_mem_range.2 fun N ↦ (h.matchingWeight_le N).trans_eq ht⟩,
    mem_weightCoverTotals.2 ⟨u, p, h, ht⟩, fun _ hx ↦ ?_⟩
  obtain ⟨v, q, hvq, rfl⟩ := mem_weightCoverTotals.1 hx
  exact hM.ge.trans (hvq.matchingWeight_le M)

end WeakDuality

/-! ## From assignments to partial matchings -/

variable [Fintype ι] [Fintype κ]

/-- For nonnegative weights on equally large finite sets, a perfect matching and a cover
with values in any additive subgroup containing the weights can attain the same value. -/
theorem exists_equiv_isWeightCover_of_nonneg [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] (w : ι → κ → K) (H : AddSubgroup K) (hw : ∀ i j, w i j ∈ H)
    (h0 : ∀ i j, 0 ≤ w i j) (hcard : Fintype.card ι = Fintype.card κ) :
    ∃ (σ : ι ≃ κ) (u : ι → K) (p : κ → K), IsWeightCover w u p ∧ (∀ i, u i ∈ H) ∧ (∀ j, p j ∈ H) ∧
      ∑ i, w i (σ i) = ∑ i, u i + ∑ j, p j := by
  obtain ⟨σ, u, p, hu, hp, hle, heq⟩ :=
    exists_equiv_forall_add_eq (fun i j ↦ -w i j) H (fun i j ↦ H.neg_mem (hw i j)) hcard
  -- Shift by the largest column price to make the cover nonnegative on both sides.
  obtain ⟨s, hs, hs₁, hs₂⟩ : ∃ s ∈ H, (∀ i, s ≤ -u i) ∧ ∀ j, p j ≤ s := by
    cases isEmpty_or_nonempty κ
    · exact ⟨0, H.zero_mem, fun i ↦ isEmptyElim (σ i), isEmptyElim⟩
    · obtain ⟨j, hj⟩ := Finite.exists_max p
      exact ⟨p j, hp j, fun i ↦ le_neg_iff_add_nonpos_left.mpr
        ((hle i j).trans (neg_nonpos.mpr (h0 i j))), hj⟩
  refine ⟨σ, fun i ↦ -u i - s, fun j ↦ s - p j,
    ⟨fun i ↦ sub_nonneg.mpr (hs₁ i), fun j ↦ sub_nonneg.mpr (hs₂ j), ?_⟩,
    fun i ↦ H.sub_mem (H.neg_mem (hu i)) hs, fun j ↦ H.sub_mem hs (hp j), ?_⟩
  · intro i j
    simpa only [sub_add_sub_cancel, neg_add'] using le_neg_of_le_neg (hle i j)
  · rw [← σ.sum_comp fun j ↦ s - p j, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sub_add_sub_cancel, ← neg_add', heq i, neg_neg]

private def paddedWeight [Zero K] [Max K] (w : ι → κ → K) : ι ⊕ κ → κ ⊕ ι → K :=
  Sum.elim (fun i ↦ Sum.elim (fun j ↦ max (w i j) 0) 0) 0

-- Read an assignment on the enlarged sets as a partial bijection by keeping just
-- the positive pairs in the original rectangle.
private theorem exists_matchingWeight_eq_padded [AddCommMonoid K] [LinearOrder K]
    (w : ι → κ → K) (σ : ι ⊕ κ ≃ κ ⊕ ι) :
    ∃ M : ι ≃. κ, matchingWeight w M = ∑ x, paddedWeight w x (σ x) := by
  refine ⟨⟨fun i ↦ (σ (inl i)).getLeft?.filter fun j ↦ decide (0 < w i j),
    fun j ↦ (σ.symm (inl j)).getLeft?.filter fun i ↦ decide (0 < w i j), ?_⟩, ?_⟩
  · intro i j
    simp only [Option.filter_eq_some_iff, getLeft?_eq_some_iff, σ.symm_apply_eq]
    rw [eq_comm]
  · rw [matchingWeight_def, Fintype.sum_sum_type]
    simp only [PEquiv.coe_mk_apply, paddedWeight, Sum.elim_inr, Pi.zero_apply, sum_const_zero,
      add_zero, Sum.elim_inl]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases σ (inl i) with j | _
    · rcases lt_or_ge 0 (w i j) with h | h
      · simp [Option.filter_some, h, h.le]
      · simp [Option.filter_some, h, not_lt.2 h]
    · simp

/-- **Egerváry's theorem.** For any weights on two finite sets, the greatest weight of a
partial matching equals the least total of a weighted vertex cover. An optimal cover can be
chosen in any additive subgroup containing the weights. -/
theorem egervary [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (w : ι → κ → K) (H : AddSubgroup K) (hw : ∀ i j, w i j ∈ H) :
    ∃ m : K, IsGreatest (Set.range (matchingWeight w)) m ∧ IsLeast (weightCoverTotals w) m ∧
      ∃ u p, IsWeightCover w u p ∧ (∀ i, u i ∈ H) ∧ (∀ j, p j ∈ H) ∧ ∑ i, u i + ∑ j, p j = m := by
  have hmem (x y) : paddedWeight w x y ∈ H := by
    cases x <;> cases y <;> simp [paddedWeight, max_rec' (· ∈ H) (hw _ _) H.zero_mem]
  have h0 (x y) : 0 ≤ paddedWeight w x y := by cases x <;> cases y <;> simp [paddedWeight]
  obtain ⟨σ, u, p, h, hu, hp, heq⟩ := exists_equiv_isWeightCover_of_nonneg
    (paddedWeight w) H hmem h0 (Fintype.card_congr (Equiv.sumComm ι κ))
  obtain ⟨M, hM⟩ := exists_matchingWeight_eq_padded w σ
  have hc : IsWeightCover w (u ∘ inl) (p ∘ inl) :=
    h.comp_of_le inl inl fun i j ↦ by simp [paddedWeight]
  have ht : ∑ i, u (inl i) + ∑ j, p (inl j) = matchingWeight w M := by
    refine le_antisymm ?_ (hc.matchingWeight_le M)
    rw [hM, heq, Fintype.sum_sum_type, Fintype.sum_sum_type p]
    exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ h.nonneg_left _))
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ h.nonneg_right _))
  obtain ⟨hmax, hmin⟩ := hc.isGreatest_isLeast (M := M) rfl ht
  exact ⟨_, hmax, hmin, _, _, hc, fun i ↦ hu _, fun j ↦ hp _, ht⟩

/-- If each weight is zero or a fixed positive `b`, such as one, then some minimum cover takes
only the values zero and `b`. -/
theorem exists_isLeast_weightCoverTotals_of_eq_zero_or_eq [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] {b : K} (hb : 0 < b) (w : ι → κ → K)
    (hw : ∀ i j, w i j = 0 ∨ w i j = b) :
    ∃ (u : ι → K) (p : κ → K), IsWeightCover w u p ∧ (∀ i, u i = 0 ∨ u i = b) ∧
      (∀ j, p j = 0 ∨ p j = b) ∧ IsLeast (weightCoverTotals w) (∑ i, u i + ∑ j, p j) := by
  obtain ⟨m, -, hmin, u, p, h, hu, hp, ht⟩ := egervary w (AddSubgroup.zmultiples b) (by
    intro i j
    rcases hw i j with e | e <;> simp [e, AddSubgroup.mem_zmultiples])
  have hc := h.min_const hb.le fun i j ↦ (hw i j).elim (fun e ↦ e.trans_le hb.le) Eq.le
  have hpos := fun {x : K} ↦ le_of_mem_zmultiples (b := x) hb
  refine ⟨_, _, hc, ?_, ?_, mem_weightCoverTotals.mpr ⟨_, _, hc, rfl⟩, fun _ hx ↦
    (add_le_add (sum_le_sum fun _ _ ↦ min_le_left _ _) (sum_le_sum fun _ _ ↦ min_le_left _ _)).trans
      (ht.trans_le (hmin.2 hx))⟩
  all_goals grind [IsWeightCover]

end TauCeti
