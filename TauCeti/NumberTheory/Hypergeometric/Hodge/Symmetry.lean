/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.NumberTheory.Hypergeometric.Hodge.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swap and negation symmetries of the weight and Hodge vector

A closed zigzag walk satisfies two fundamental reflection symmetries:

* **Swap symmetry**: exchanging `(α, β) ↦ (β, α)` negates the walk, which pairs down-steps from
  `-h` to `-h - 1` with up-steps from `-h - 1` to `-h`. Hence the recorded heights transform by
  `h ↦ -1 - h`, preserving the weight and reversing the Hodge vector.
* **Negation symmetry**: replacing `(α, β) ↦ (-α, -β)` reverses the interior of the sorted list
  while keeping the `2`-torsion classes `0` and `1/2` in place, transforming recorded heights by
  `h ↦ β.count 0 - α.count 0 - 1 - h`. When `-P = P` (in particular, for every cyclotomic
  datum), the Hodge vector is palindromic (`h_p = h_{w - p}`), invariant under `swap`, and for
  positive degree the extremal heights satisfy `minHeight + maxHeight = β.count 0 - α.count 0 - 1`.

## Main declarations

* `TauCeti.Hypergeometric.Parameters.recordedHeights_swap`,
  `TauCeti.Hypergeometric.Parameters.weight_swap`,
  `TauCeti.Hypergeometric.Parameters.hodgeVector_swap`: swap reverses the Hodge vector and
  preserves the weight.
* `TauCeti.Hypergeometric.Parameters.recordedHeights_neg`,
  `TauCeti.Hypergeometric.Parameters.hodgeVector_neg`,
  `TauCeti.Hypergeometric.Parameters.hodgeNumber_symm`,
  `TauCeti.Hypergeometric.Parameters.minHeight_add_maxHeight_of_neg_eq`: negation reverses the
  Hodge vector, yielding palindromic Hodge symmetry and the height-reflection identity for
  negation-stable pairs.
* `TauCeti.Hypergeometric.CyclotomicData.weight_swap`,
  `TauCeti.Hypergeometric.CyclotomicData.hodgeVector_swap`,
  `TauCeti.Hypergeometric.CyclotomicData.hodgeNumber_symm`,
  `TauCeti.Hypergeometric.CyclotomicData.reverse_hodgeVector`: swap invariance and palindromic
  Hodge symmetry for every cyclotomic datum.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022), §2.
* F. Beukers, H. Cohen and A. Mellit, *Finite hypergeometric functions*, Pure Appl. Math. Q. 11
  (2015), §1.
-/

public section

namespace TauCeti.Hypergeometric

namespace Parameters

variable (P : Parameters) {h : ℤ} {p : ℕ}

/-! ### Helper identities on `recordedHeights` and reflection -/

/-- The indices `i < 2d` at which the zigzag walk takes an up-step. -/
private noncomputable def upStepIndices : Finset ℕ :=
  (Finset.range (2 * P.degree)).filter fun i ↦ P.height (i + 1) = P.height i + 1

private theorem mem_upStepIndices {i : ℕ} :
    i ∈ P.upStepIndices ↔ ∃ hi : i < P.sortedReps.length,
      (P.sortedReps[i] : AddCircle (1 : ℚ)) ∈ P.α := by
  simp only [upStepIndices, Finset.mem_filter, Finset.mem_range, ← P.length_sortedReps]
  refine ⟨fun ⟨hi, hstep⟩ ↦ ⟨hi, by_contra fun hα ↦ ?_⟩, fun ⟨hi, hα⟩ ↦ ⟨hi, ?_⟩⟩
  · rw [P.height_succ hi, P.step_of_notMem hα] at hstep
    omega
  · rw [P.height_succ hi, P.step_of_mem hα]

/-- The interval of indices in `sortedReps` occupied by the copies of `a` coming from `α`. -/
private noncomputable def αBlock (a : AddCircle (1 : ℚ)) : Finset ℕ :=
  Finset.Ico (P.blockStart a) (P.blockStart a + P.α.count a)

private theorem mem_αBlock {a : AddCircle (1 : ℚ)} (ha : a ∈ P.α) {i : ℕ}
    (hi : i ∈ P.αBlock a) : ∃ hi' : i < P.sortedReps.length, P.sortedReps[i] = rep a := by
  have hblock := P.take_count_drop_blockStart a
  rw [P.count_add_of_mem_α ha] at hblock
  have hlen := congrArg List.length hblock
  rw [List.length_take, List.length_drop, List.length_replicate, min_eq_left_iff] at hlen
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
  refine ⟨by omega, ?_⟩
  have hget := List.getElem_of_eq hblock (i := i - P.blockStart a)
    (by rw [List.length_take, List.length_drop]; omega)
  simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate,
    Nat.add_sub_cancel' hi₁] at hget
  exact hget

private theorem biUnion_αBlock_eq_upStepIndices :
    P.α.toFinset.biUnion P.αBlock = P.upStepIndices := by
  ext i
  simp only [Finset.mem_biUnion, Multiset.mem_toFinset, mem_upStepIndices]
  constructor
  · rintro ⟨a, ha, hi⟩
    obtain ⟨hi', hget⟩ := P.mem_αBlock ha hi
    exact ⟨hi', by rwa [hget, coe_rep]⟩
  · rintro ⟨hi', hα⟩
    refine ⟨(P.sortedReps[i] : AddCircle (1 : ℚ)), hα, Finset.mem_Ico.mpr ⟨P.blockStart_le hi',
      ?_⟩⟩
    simpa [P.count_add_of_mem_α hα] using P.lt_blockStart_add_count hi'

private theorem height_blockStart_add_sub_of_mem_α {a : AddCircle (1 : ℚ)} (ha : a ∈ P.α)
    {j : ℕ} (hj : j < P.α.count a) :
    P.height (P.blockStart a + (P.α.count a - 1 - j)) =
      P.countingFunction (rep a) - 1 - j := by
  rw [P.height_blockStart_add_of_mem_α ha (by omega)]
  omega

/-- Each entry of `recordedHeights` counts one up-step of the zigzag walk at that height. -/
private theorem count_recordedHeights (h : ℤ) :
    P.recordedHeights.count h = (P.upStepIndices.filter fun i ↦ P.height i = h).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (P.α.toFinset : Set (AddCircle (1 : ℚ))) P.αBlock := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun i hia hib ↦ hab ?_
    obtain ⟨_, hgeta⟩ := P.mem_αBlock (Multiset.mem_toFinset.mp ha) hia
    obtain ⟨_, hgetb⟩ := P.mem_αBlock (Multiset.mem_toFinset.mp hb) hib
    exact rep_injective (hgeta.symm.trans hgetb)
  rw [← P.biUnion_αBlock_eq_upStepIndices, Finset.filter_biUnion,
    Finset.card_biUnion (fun a ha b hb hab ↦
      (hdisj ha hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [recordedHeights_def, Multiset.count_sum']
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' : a ∈ P.α := Multiset.mem_toFinset.mp ha
  rw [Multiset.count_map, ← Finset.range_val, ← Finset.filter_val, ← Finset.card_def]
  refine Finset.card_bij (fun j _ ↦ P.blockStart a + (P.α.count a - 1 - j)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, αBlock] at hj ⊢
    refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
    rw [P.height_blockStart_add_sub_of_mem_α ha' hj.1, hj.2]
  · intro j₁ hj₁ j₂ hj₂ _
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, αBlock] at hi
    refine ⟨P.α.count a - 1 - (i - P.blockStart a), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hht := P.height_blockStart_add_sub_of_mem_α ha'
      (j := P.α.count a - 1 - (i - P.blockStart a)) (by omega)
    rw [show P.blockStart a + (P.α.count a - 1 - (P.α.count a - 1 - (i - P.blockStart a))) = i
      by omega, hi.2] at hht
    exact hht

/-- A closed unit-step walk takes equally many down-steps from `-h` to `-h - 1` and up-steps from
`-h - 1` to `-h`. -/
private theorem card_downSteps_eq_card_upSteps (h : ℤ) :
    ((Finset.range (2 * P.degree)).filter fun i ↦
        P.height i = -h ∧ P.height (i + 1) = -h - 1).card =
      ((Finset.range (2 * P.degree)).filter fun i ↦
        P.height i = -h - 1 ∧ P.height (i + 1) = -h).card := by
  have htel : ∑ i ∈ Finset.range (2 * P.degree),
      ((if P.height (i + 1) ≤ -h - 1 then (1 : ℤ) else 0) -
        (if P.height i ≤ -h - 1 then (1 : ℤ) else 0)) = 0 := by
    rw [Finset.sum_range_sub (fun i ↦ if P.height i ≤ -h - 1 then (1 : ℤ) else 0) (2 * P.degree),
      P.height_two_mul_degree, P.height_zero, sub_self]
  have hterm : ∑ i ∈ Finset.range (2 * P.degree),
      ((if P.height (i + 1) ≤ -h - 1 then (1 : ℤ) else 0) -
        (if P.height i ≤ -h - 1 then (1 : ℤ) else 0)) =
      ∑ i ∈ Finset.range (2 * P.degree),
        ((if P.height i = -h ∧ P.height (i + 1) = -h - 1 then (1 : ℤ) else 0) -
          (if P.height i = -h - 1 ∧ P.height (i + 1) = -h then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases P.height_succ_eq_add_one_or_sub_one (Finset.mem_range.mp hi) with hstep | hstep <;>
      split_ifs <;> omega
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_eq_zero] at htel
  exact_mod_cast htel

private theorem degree_of_recordedHeights_eq_map {Q : Parameters} (c : ℤ)
    (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.degree = P.degree := by
  rw [← Q.card_recordedHeights, hrec, Multiset.card_map, P.card_recordedHeights]

private theorem minHeight_of_recordedHeights_eq_map {Q : Parameters} (hd : 0 < P.degree)
    (c : ℤ) (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.minHeight = c - P.maxHeight := by
  have hQd : 0 < Q.degree := (P.degree_of_recordedHeights_eq_map c hrec).symm ▸ hd
  refine (Q.isLeast_minHeight hQd).unique ⟨?_, ?_⟩
  · exact hrec ▸ Multiset.mem_map.mpr ⟨P.maxHeight, P.maxHeight_mem hd, rfl⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp (hrec ▸ hx)
    linarith [P.le_maxHeight hk]

private theorem maxHeight_of_recordedHeights_eq_map {Q : Parameters} (hd : 0 < P.degree)
    (c : ℤ) (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.maxHeight = c - P.minHeight := by
  have hQd : 0 < Q.degree := (P.degree_of_recordedHeights_eq_map c hrec).symm ▸ hd
  refine (Q.isGreatest_maxHeight hQd).unique ⟨?_, ?_⟩
  · exact hrec ▸ Multiset.mem_map.mpr ⟨P.minHeight, P.minHeight_mem hd, rfl⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp (hrec ▸ hx)
    linarith [P.minHeight_le hk]

private theorem weight_of_recordedHeights_eq_map {Q : Parameters} (c : ℤ)
    (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.weight = P.weight := by
  have hdeg := P.degree_of_recordedHeights_eq_map c hrec
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [Q.weight_of_degree_eq_zero (hdeg.trans hd), P.weight_of_degree_eq_zero hd]
  · simp [weight_def, P.minHeight_of_recordedHeights_eq_map hd c hrec,
      P.maxHeight_of_recordedHeights_eq_map hd c hrec]

private theorem hodgeNumber_of_recordedHeights_eq_map {Q : Parameters} (c : ℤ)
    (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) (hp : p ≤ P.weight) :
    Q.hodgeNumber p = P.hodgeNumber (P.weight - p) := by
  have hdeg := P.degree_of_recordedHeights_eq_map c hrec
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [Q.hodgeNumber_of_degree_eq_zero (hdeg.trans hd) p,
      P.hodgeNumber_of_degree_eq_zero hd]
  · rw [hodgeNumber_def, hodgeNumber_def, hrec, P.minHeight_of_recordedHeights_eq_map hd c hrec]
    have heq : c - P.maxHeight + (p : ℤ) = c - (P.minHeight + ((P.weight - p : ℕ) : ℤ)) := by
      have hw : (P.weight : ℤ) = P.maxHeight - P.minHeight := P.natCast_weight
      rw [Nat.cast_sub hp, hw]
      ring
    rw [heq, Multiset.count_map_eq_count' _ _ sub_right_injective]

private theorem hodgeVector_of_recordedHeights_eq_map {Q : Parameters} (c : ℤ)
    (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.hodgeVector = P.hodgeVector.reverse := by
  have hw : Q.weight = P.weight := P.weight_of_recordedHeights_eq_map c hrec
  refine List.ext_getElem (by simp [hw]) fun i hi₁ hi₂ ↦ ?_
  have hi : i ≤ P.weight := by
    simp only [length_hodgeVector, hw] at hi₁
    omega
  rw [List.getElem_reverse, getElem_hodgeVector, getElem_hodgeVector,
    P.hodgeNumber_of_recordedHeights_eq_map c hrec hi]
  congr 2
  simp only [length_hodgeVector]
  omega

/-! ### Swap symmetry -/

/-- Swapping `α` and `β` reflects the multiset of recorded heights via `h ↦ -1 - h`. -/
@[simp]
theorem recordedHeights_swap :
    P.swap.recordedHeights = P.recordedHeights.map (-1 - ·) := by
  classical
  have hinv : Function.Involutive (fun x : ℤ ↦ -1 - x) := fun x ↦ by ring
  refine Multiset.ext.mpr fun h ↦ ?_
  rw [count_recordedHeights]
  conv_rhs => rw [← hinv h]
  rw [Multiset.count_map_eq_count' _ _ hinv.injective, count_recordedHeights]
  have hswap : (P.swap.upStepIndices.filter fun i ↦ P.swap.height i = h) =
      (Finset.range (2 * P.degree)).filter fun i ↦
        P.height i = -h ∧ P.height (i + 1) = -h - 1 := by
    ext i
    simp only [Finset.mem_filter, upStepIndices, Finset.mem_range, degree_swap, height_swap]
    omega
  have hself : (P.upStepIndices.filter fun i ↦ P.height i = -1 - h) =
      (Finset.range (2 * P.degree)).filter fun i ↦
        P.height i = -h - 1 ∧ P.height (i + 1) = -h := by
    ext i
    simp only [Finset.mem_filter, upStepIndices, Finset.mem_range]
    omega
  rw [hswap, hself, P.card_downSteps_eq_card_upSteps h]

/-- Swapping `α` and `β` reflects the minimum recorded height via `h ↦ -1 - h`. -/
theorem minHeight_swap (hd : 0 < P.degree) : P.swap.minHeight = -1 - P.maxHeight :=
  P.minHeight_of_recordedHeights_eq_map hd (-1) P.recordedHeights_swap

/-- Swapping `α` and `β` reflects the maximum recorded height via `h ↦ -1 - h`. -/
theorem maxHeight_swap (hd : 0 < P.degree) : P.swap.maxHeight = -1 - P.minHeight :=
  P.maxHeight_of_recordedHeights_eq_map hd (-1) P.recordedHeights_swap

/-- Swapping `α` and `β` preserves the weight. -/
@[simp]
theorem weight_swap : P.swap.weight = P.weight :=
  P.weight_of_recordedHeights_eq_map (-1) P.recordedHeights_swap

/-- Swapping `α` and `β` reverses the Hodge numbers: `swap.hodgeNumber p = hodgeNumber (w - p)`
for `p ≤ w`. -/
theorem hodgeNumber_swap (hp : p ≤ P.weight) :
    P.swap.hodgeNumber p = P.hodgeNumber (P.weight - p) :=
  P.hodgeNumber_of_recordedHeights_eq_map (-1) P.recordedHeights_swap hp

/-- Swapping `α` and `β` reverses the Hodge vector. -/
@[simp]
theorem hodgeVector_swap : P.swap.hodgeVector = P.hodgeVector.reverse :=
  P.hodgeVector_of_recordedHeights_eq_map (-1) P.recordedHeights_swap

/-! ### Negation symmetry and Hodge symmetry -/

/-- For `a ∈ α`, the counting function of `-P` at `rep (-a)` is
`β.count 0 - α.count 0 - Z(rep a) + α.count a`. -/
private theorem countingFunction_neg (a : AddCircle (1 : ℚ)) (ha : a ∈ P.α) :
    (-P).countingFunction (rep (-a)) =
      (P.β.count 0 : ℤ) - P.α.count 0 - P.countingFunction (rep a) + P.α.count a := by
  classical
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [neg_zero, rep_zero, (-P).countingFunction_of_one_le le_rfl,
      P.countingFunction_of_one_le le_rfl,
      Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α ha)]
    ring
  rw [countingFunction_def, neg_α, neg_β, rep_neg_of_ne_zero ha0]
  have hα := card_filter_map_neg_rep_le_add_card_filter_rep_lt_add_count_zero P.α a
  have hβ := card_filter_map_neg_rep_le_add_card_filter_rep_lt_add_count_zero P.β a
  have hα' := (card_filter_rep_le P.α a).symm
  have hβ' := (card_filter_rep_le P.β a).symm
  have hcard : P.α.card = P.β.card := P.card_eq
  have hβa : P.β.count a = 0 := Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α ha)
  rw [countingFunction_def]
  omega

private theorem multiset_map_sum {ι α β : Type*} (f : α → β) (s : Finset ι) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem multiset_range_map_sub (n : ℕ) :
    (Multiset.range n).map (n - 1 - ·) = Multiset.range n := by
  refine (Multiset.Nodup.ext ?_ (Multiset.nodup_range n)).mpr fun k ↦ ?_
  · exact (Multiset.nodup_range n).map_on fun x hx y hy h ↦ by
      simp only [Multiset.mem_range] at hx hy; omega
  · simp only [Multiset.mem_map, Multiset.mem_range]
    exact ⟨fun ⟨x, hx, h⟩ ↦ by omega, fun hk ↦ ⟨n - 1 - k, by omega, by omega⟩⟩

/-- Negating a parameter pair reflects its recorded heights via
`h ↦ β.count 0 - α.count 0 - 1 - h`. -/
@[simp]
theorem recordedHeights_neg :
    (-P).recordedHeights =
      P.recordedHeights.map (((P.β.count 0 : ℤ) - P.α.count 0 - 1) - ·) := by
  classical
  rw [recordedHeights_def, recordedHeights_def, neg_α, Multiset.toFinset_map,
    Finset.sum_image (fun x _ y _ h ↦ neg_injective h), multiset_map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' : a ∈ P.α := Multiset.mem_toFinset.mp ha
  rw [Multiset.count_map_eq_count' _ _ neg_injective]
  nth_rw 1 [← multiset_range_map_sub (P.α.count a)]
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun j hj ↦ ?_
  have hj' : j < P.α.count a := Multiset.mem_range.mp hj
  rw [Function.comp_apply, Function.comp_apply, P.countingFunction_neg a ha']
  omega

/-- Negation reflects the minimum recorded height via `h ↦ β.count 0 - α.count 0 - 1 - h`. -/
theorem minHeight_neg (hd : 0 < P.degree) :
    (-P).minHeight = (P.β.count 0 : ℤ) - P.α.count 0 - 1 - P.maxHeight :=
  P.minHeight_of_recordedHeights_eq_map hd _ P.recordedHeights_neg

/-- Negation reflects the maximum recorded height via `h ↦ β.count 0 - α.count 0 - 1 - h`. -/
theorem maxHeight_neg (hd : 0 < P.degree) :
    (-P).maxHeight = (P.β.count 0 : ℤ) - P.α.count 0 - 1 - P.minHeight :=
  P.maxHeight_of_recordedHeights_eq_map hd _ P.recordedHeights_neg

/-- Negation preserves the weight. -/
@[simp]
theorem weight_neg : (-P).weight = P.weight :=
  P.weight_of_recordedHeights_eq_map _ P.recordedHeights_neg

/-- Negation reverses the Hodge numbers: `(-P).hodgeNumber p = P.hodgeNumber (w - p)`
for `p ≤ w`. -/
theorem hodgeNumber_neg (hp : p ≤ P.weight) :
    (-P).hodgeNumber p = P.hodgeNumber (P.weight - p) :=
  P.hodgeNumber_of_recordedHeights_eq_map _ P.recordedHeights_neg hp

/-- Negating a parameter pair reverses its Hodge vector. -/
@[simp]
theorem hodgeVector_neg : (-P).hodgeVector = P.hodgeVector.reverse :=
  P.hodgeVector_of_recordedHeights_eq_map _ P.recordedHeights_neg

/-- **Hodge symmetry**: for a negation-stable parameter pair, `h_p = h_{w - p}` for `p ≤ w`. -/
theorem hodgeNumber_symm {P : Parameters} (hneg : -P = P) (hp : p ≤ P.weight) :
    P.hodgeNumber p = P.hodgeNumber (P.weight - p) := by
  rw [← P.hodgeNumber_neg hp, hneg]

/-- The Hodge vector of a negation-stable parameter pair is palindromic. -/
theorem reverse_hodgeVector {P : Parameters} (hneg : -P = P) :
    P.hodgeVector.reverse = P.hodgeVector := by
  rw [← P.hodgeVector_neg, hneg]

/-- Swapping preserves the Hodge vector of a negation-stable parameter pair. -/
theorem hodgeVector_swap_of_neg_eq {P : Parameters} (hneg : -P = P) :
    P.swap.hodgeVector = P.hodgeVector := by
  rw [P.hodgeVector_swap, reverse_hodgeVector hneg]

/-- Height-reflection identity: for a negation-stable parameter pair of positive degree
`0 < P.degree`, `minHeight + maxHeight = β.count 0 - α.count 0 - 1`. -/
theorem minHeight_add_maxHeight_of_neg_eq {P : Parameters} (hneg : -P = P) (hd : 0 < P.degree) :
    P.minHeight + P.maxHeight = (P.β.count 0 : ℤ) - P.α.count 0 - 1 := by
  have h := P.minHeight_neg hd
  rw [hneg] at h
  omega

end Parameters

/-! ### Cyclotomic data: swap invariance and Hodge symmetry -/

namespace CyclotomicData

variable (D : CyclotomicData)

/-- Swapping preserves the weight. -/
@[simp]
theorem weight_swap : D.swap.weight = D.weight := by
  simp [weight_def]

/-- Swapping preserves the Hodge vector of a cyclotomic datum, since its parameter pair is
negation-stable. -/
@[simp]
theorem hodgeVector_swap : D.swap.hodgeVector = D.hodgeVector := by
  simp only [hodgeVector_def, toParameters_swap]
  exact Parameters.hodgeVector_swap_of_neg_eq D.neg_toParameters

/-- **Hodge symmetry** for cyclotomic data: `h_p = h_{w - p}` for `p ≤ D.weight`. -/
theorem hodgeNumber_symm {p : ℕ} (hp : p ≤ D.weight) :
    D.toParameters.hodgeNumber p = D.toParameters.hodgeNumber (D.weight - p) := by
  rw [weight_def] at hp ⊢
  exact Parameters.hodgeNumber_symm D.neg_toParameters hp

/-- The Hodge vector of every cyclotomic datum is palindromic. -/
@[simp]
theorem reverse_hodgeVector : D.hodgeVector.reverse = D.hodgeVector := by
  rw [hodgeVector_def]
  exact Parameters.reverse_hodgeVector D.neg_toParameters

end CyclotomicData

end TauCeti.Hypergeometric
