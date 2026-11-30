/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.NumberTheory.Hypergeometric.HodgeVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetries and parity laws for the weight and Hodge vector

A closed zigzag walk satisfies two fundamental reflection symmetries:

* **Swap symmetry**: exchanging `(α, β) ↦ (β, α)` negates the walk, which pairs down-steps from
  `-h` to `-h - 1` with up-steps from `-h - 1` to `-h`. Hence the recorded heights transform by
  `h ↦ -1 - h`, preserving the weight and reversing the Hodge vector.
* **Negation symmetry**: replacing `(α, β) ↦ (-α, -β)` reverses the interior of the sorted list
  while keeping the `2`-torsion classes `0` and `1/2` in place, transforming recorded heights by
  `h ↦ β.count 0 - α.count 0 - 1 - h`. When `-P = P` (in particular, for every cyclotomic
  datum), the Hodge vector is palindromic (`h_p = h_{w - p}`), invariant under `swap`, and the
  extremal heights satisfy `minHeight + maxHeight = β.count 0 - α.count 0 - 1`.

For negation-stable pairs of positive degree, this height-reflection identity yields both parity
laws and the Hodge twist `δ`:

* **First parity law**: `w` is even if and only if `m_A + m_B` is odd, where `m_A`, `m_B` are the
  multiplicities of `1` in `A`, `B` (the multiplicities of `0` in `α`, `β`). Consequently
  `w + 1 - m_A - m_B` is even and nonnegative, defining the Hodge-normalisation exponent
  `δ = (w + 1 - m_A - m_B) / 2`, which satisfies `2δ + m_A + m_B = w + 1`, `δ(swap D) = δ(D)`,
  and `δ = -minHeight` whenever `1 ∉ A`.
* **Second parity law and type**: when `w` is odd, `m_A + m_B` is even; disjointness forces both
  `m_A` and `m_B` to be even, and pairing non-`2`-torsion classes with their negatives modulo the
  unique nonzero `2`-torsion class `1/2` forces the degree `d` to be even. The LMFDB type is
  `MotiveType.orthogonal` when `w` is even and `MotiveType.symplectic` when `w` is odd.

## Main declarations

* `TauCeti.Hypergeometric.Parameters.recordedHeights_swap`,
  `TauCeti.Hypergeometric.Parameters.weight_swap`,
  `TauCeti.Hypergeometric.Parameters.hodgeVector_swap`: swap reverses the Hodge vector and
  preserves the weight.
* `TauCeti.Hypergeometric.Parameters.recordedHeights_neg`,
  `TauCeti.Hypergeometric.Parameters.hodgeNumber_symm`: negation reverses the Hodge vector,
  yielding palindromic Hodge symmetry for negation-stable pairs.
* `TauCeti.Hypergeometric.Parameters.even_weight_iff_odd_count_zero`,
  `TauCeti.Hypergeometric.Parameters.even_degree_of_odd_weight`: the two parity laws for
  negation-stable pairs.
* `TauCeti.Hypergeometric.CyclotomicData.even_weight_iff`,
  `TauCeti.Hypergeometric.CyclotomicData.hodgeTwist`, `two_mul_hodgeTwist`,
  `hodgeTwist_eq_neg_minHeight`: the first parity law and Hodge twist for cyclotomic data.
* `TauCeti.Hypergeometric.MotiveType`, `TauCeti.Hypergeometric.CyclotomicData.type`,
  `TauCeti.Hypergeometric.CyclotomicData.even_degree_of_odd_weight`: the second parity law and
  the orthogonal/symplectic type of a cyclotomic datum.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022), §2.
* F. Beukers, H. Cohen and A. Mellit, *Finite hypergeometric functions*, Pure Appl. Math. Q. 11
  (2015), §1, §3.
-/

public section

namespace TauCeti.Hypergeometric

namespace Parameters

variable (P : Parameters) {h : ℤ} {p : ℕ}

/-! ### Helper identities on `recordedHeights` and `minHeight` -/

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
    have hht := P.height_blockStart_add_of_mem_α ha' (j := P.α.count a - 1 - j) (by omega)
    rw [hht, hj.2]
    push_cast [Nat.cast_sub (by omega : 1 + j ≤ P.α.count a), Nat.sub_sub]
    ring
  · intro j₁ hj₁ j₂ hj₂ _
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, αBlock] at hi
    refine ⟨P.α.count a - 1 - (i - P.blockStart a), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hht := P.height_blockStart_add_of_mem_α ha' (j := i - P.blockStart a) (by omega)
    rw [Nat.add_sub_cancel' hi.1.1] at hht
    rw [← hi.2, hht]
    push_cast [Nat.cast_sub (by omega : 1 + (i - P.blockStart a) ≤ P.α.count a), Nat.sub_sub]
    ring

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

/-- Swapping `α` and `β` reflects the multiset of recorded heights via `h ↦ -1 - h`. -/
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

private theorem minHeight_of_recordedHeights_eq_map {Q : Parameters} (hd : 0 < P.degree)
    (hQd : 0 < Q.degree) (c : ℤ) (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.minHeight = c - P.maxHeight := by
  refine (Q.isLeast_minHeight hQd).unique ⟨?_, ?_⟩
  · exact hrec ▸ Multiset.mem_map.mpr ⟨P.maxHeight, P.maxHeight_mem hd, rfl⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp (hrec ▸ hx)
    linarith [P.le_maxHeight hk]

private theorem maxHeight_of_recordedHeights_eq_map {Q : Parameters} (hd : 0 < P.degree)
    (hQd : 0 < Q.degree) (c : ℤ) (hrec : Q.recordedHeights = P.recordedHeights.map (c - ·)) :
    Q.maxHeight = c - P.minHeight := by
  refine (Q.isGreatest_maxHeight hQd).unique ⟨?_, ?_⟩
  · exact hrec ▸ Multiset.mem_map.mpr ⟨P.minHeight, P.minHeight_mem hd, rfl⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp (hrec ▸ hx)
    linarith [P.minHeight_le hk]

/-! ### Swap symmetry -/

theorem minHeight_swap (hd : 0 < P.degree) : P.swap.minHeight = -1 - P.maxHeight :=
  P.minHeight_of_recordedHeights_eq_map hd (by rwa [degree_swap]) (-1) P.recordedHeights_swap

theorem maxHeight_swap (hd : 0 < P.degree) : P.swap.maxHeight = -1 - P.minHeight :=
  P.maxHeight_of_recordedHeights_eq_map hd (by rwa [degree_swap]) (-1) P.recordedHeights_swap

@[simp]
theorem weight_swap : P.swap.weight = P.weight := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.swap.weight_of_degree_eq_zero (by rwa [degree_swap]), P.weight_of_degree_eq_zero hd]
  · simp [weight_def, P.minHeight_swap hd, P.maxHeight_swap hd]

theorem hodgeNumber_swap (hp : p ≤ P.weight) :
    P.swap.hodgeNumber p = P.hodgeNumber (P.weight - p) := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.swap.hodgeNumber_of_degree_eq_zero (by rwa [degree_swap]) p,
      P.hodgeNumber_of_degree_eq_zero hd]
  · rw [hodgeNumber_def, hodgeNumber_def, P.recordedHeights_swap, P.minHeight_swap hd]
    have heq : -1 - P.maxHeight + (p : ℤ) = -1 - (P.minHeight + ((P.weight - p : ℕ) : ℤ)) := by
      have hw : (P.weight : ℤ) = P.maxHeight - P.minHeight := P.natCast_weight
      rw [Nat.cast_sub hp, hw]
      ring
    rw [heq, Multiset.count_map_eq_count' _ _ sub_right_injective]

/-- Swapping `α` and `β` reverses the Hodge vector. -/
theorem hodgeVector_swap : P.swap.hodgeVector = P.hodgeVector.reverse := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i ≤ P.weight := by
    simp only [length_hodgeVector, weight_swap] at hi₁
    omega
  rw [List.getElem_reverse, getElem_hodgeVector, getElem_hodgeVector, P.hodgeNumber_swap hi]
  congr 2
  simp only [length_hodgeVector]
  omega

/-! ### Negation symmetry and Hodge symmetry -/

private theorem rep_neg_of_ne_zero {x : AddCircle (1 : ℚ)} (hx : x ≠ 0) :
    rep (-x) = 1 - rep x := by
  rw [rep_neg, rep_eq_rep0 hx]

private theorem count_filter_rep_neg_le (s : Multiset (AddCircle (1 : ℚ)))
    {a : AddCircle (1 : ℚ)} (ha : a ≠ 0) :
    ((s.map Neg.neg).filter fun y ↦ rep y ≤ 1 - rep a).card +
        (s.filter fun x ↦ rep x < rep a).card + s.count 0 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons,
      Multiset.card_cons]
    by_cases hx : x = 0
    · subst hx
      have h1 : ¬rep (-(0 : AddCircle (1 : ℚ))) ≤ 1 - rep a := by
        simpa [neg_zero, rep_zero] using rep_pos a
      have h2 : ¬rep (0 : AddCircle (1 : ℚ)) < rep a := by
        simpa [rep_zero] using rep_le_one a
      simp only [h1, ↓reduceIte, h2, Multiset.zero_add]
      omega
    · have ha1 : rep a < 1 := (rep_le_one a).lt_of_ne (mt rep_eq_one_iff.mp ha)
      rw [rep_neg_of_ne_zero hx]
      simp only [Multiset.card_add]
      split_ifs with h₁ h₂ h₃ <;> simp_all <;> linarith

/-- How the counting function behaves under negation at nonzero parameters. -/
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
  have hα := count_filter_rep_neg_le P.α ha0
  have hβ := count_filter_rep_neg_le P.β ha0
  have hlt (s : Multiset (AddCircle (1 : ℚ))) :
      (s.filter fun c ↦ rep c < rep a).card + s.count a =
        (s.filter fun c ↦ rep c ≤ rep a).card := by
    have hne (c : AddCircle (1 : ℚ)) : ¬(rep c < rep a ∧ a = c) := fun ⟨h, hc⟩ ↦ (hc ▸ h).false
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add, Multiset.filter_add_filter]
    simp [le_iff_lt_or_eq, rep_inj, eq_comm, hne]
  have hα' := hlt P.α
  have hβ' := hlt P.β
  have hcard : P.α.card = P.β.card := P.card_eq
  have hβa : P.β.count a = 0 := Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α ha)
  rw [countingFunction_def]
  omega

private theorem multiset_range_map_sub (c : ℕ) :
    (Multiset.range c).map (fun j : ℕ ↦ c - 1 - j) = Multiset.range c := by
  rw [← Multiset.coe_range, Multiset.map_coe, Multiset.coe_eq_coe]
  have hrev : (List.range c).map (fun j : ℕ ↦ c - 1 - j) = (List.range c).reverse := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_map, List.length_range] at hi₁
    simp [List.getElem_reverse]
  rw [hrev]
  exact List.reverse_perm _

/-- Negating a parameter pair reflects its recorded heights via
`h ↦ β.count 0 - α.count 0 - 1 - h`. -/
theorem recordedHeights_neg :
    (-P).recordedHeights =
      P.recordedHeights.map (((P.β.count 0 : ℤ) - P.α.count 0 - 1) - ·) := by
  classical
  rw [recordedHeights_def, recordedHeights_def, neg_α, Multiset.toFinset_map,
    Finset.sum_image (fun x _ y _ h ↦ neg_injective h),
    ← Multiset.mapAddMonoidHom_apply (((P.β.count 0 : ℤ) - P.α.count 0 - 1) - ·), map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' : a ∈ P.α := Multiset.mem_toFinset.mp ha
  rw [Multiset.count_map_eq_count' _ _ neg_injective, Multiset.mapAddMonoidHom_apply,
    Multiset.map_map]
  conv_lhs => rw [← multiset_range_map_sub (P.α.count a)]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun j hj ↦ ?_
  have hj' : j < P.α.count a := Multiset.mem_range.mp hj
  rw [Function.comp_apply, Function.comp_apply, P.countingFunction_neg a ha']
  push_cast [Nat.cast_sub (by omega : 1 + j ≤ P.α.count a), Nat.sub_sub]
  ring

theorem minHeight_neg (hd : 0 < P.degree) :
    (-P).minHeight = (P.β.count 0 : ℤ) - P.α.count 0 - 1 - P.maxHeight :=
  P.minHeight_of_recordedHeights_eq_map hd (by rwa [degree_neg]) _ P.recordedHeights_neg

theorem maxHeight_neg (hd : 0 < P.degree) :
    (-P).maxHeight = (P.β.count 0 : ℤ) - P.α.count 0 - 1 - P.minHeight :=
  P.maxHeight_of_recordedHeights_eq_map hd (by rwa [degree_neg]) _ P.recordedHeights_neg

@[simp]
theorem weight_neg : (-P).weight = P.weight := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [(-P).weight_of_degree_eq_zero (by rwa [degree_neg]), P.weight_of_degree_eq_zero hd]
  · simp [weight_def, P.minHeight_neg hd, P.maxHeight_neg hd]

theorem hodgeNumber_neg (hp : p ≤ P.weight) :
    (-P).hodgeNumber p = P.hodgeNumber (P.weight - p) := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [(-P).hodgeNumber_of_degree_eq_zero (by rwa [degree_neg]) p,
      P.hodgeNumber_of_degree_eq_zero hd]
  · rw [hodgeNumber_def, hodgeNumber_def, P.recordedHeights_neg, P.minHeight_neg hd]
    have heq : (P.β.count 0 : ℤ) - P.α.count 0 - 1 - P.maxHeight + (p : ℤ) =
        ((P.β.count 0 : ℤ) - P.α.count 0 - 1) -
          (P.minHeight + ((P.weight - p : ℕ) : ℤ)) := by
      have hw : (P.weight : ℤ) = P.maxHeight - P.minHeight := P.natCast_weight
      rw [Nat.cast_sub hp, hw]
      ring
    rw [heq, Multiset.count_map_eq_count' _ _ sub_right_injective]

/-- Negating a parameter pair reverses its Hodge vector. -/
theorem hodgeVector_neg : (-P).hodgeVector = P.hodgeVector.reverse := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i ≤ P.weight := by
    simp only [length_hodgeVector, weight_neg] at hi₁
    omega
  rw [List.getElem_reverse, getElem_hodgeVector, getElem_hodgeVector, P.hodgeNumber_neg hi]
  congr 2
  simp only [length_hodgeVector]
  omega

/-- **Hodge symmetry**: for a negation-stable parameter pair, `h_p = h_{w - p}` for `p ≤ w`. -/
theorem hodgeNumber_symm {P : Parameters} (hneg : -P = P) (hp : p ≤ P.weight) :
    P.hodgeNumber p = P.hodgeNumber (P.weight - p) := by
  rw [← P.hodgeNumber_neg hp, hneg]

theorem reverse_hodgeVector {P : Parameters} (hneg : -P = P) :
    P.hodgeVector.reverse = P.hodgeVector := by
  rw [← P.hodgeVector_neg, hneg]

theorem hodgeVector_swap_of_neg_eq {P : Parameters} (hneg : -P = P) :
    P.swap.hodgeVector = P.hodgeVector := by
  rw [P.hodgeVector_swap, reverse_hodgeVector hneg]

theorem minHeight_add_maxHeight_of_neg_eq {P : Parameters} (hneg : -P = P) (hd : 0 < P.degree) :
    P.minHeight + P.maxHeight = (P.β.count 0 : ℤ) - P.α.count 0 - 1 := by
  have h := P.minHeight_neg hd
  rw [hneg] at h
  omega

/-! ### Parity laws for negation-stable parameter pairs -/

/-- `minHeight + α.count 0 ≤ 0`: either `0 ∈ α` (whose copies are recorded at
`-α.count 0, …, -1`), or the walk records `0` at step `0`, or it dips to `-1` and climbs back up
from `-1`, or `degree = 0` (where both terms vanish). -/
theorem minHeight_add_count_zero_le_zero : P.minHeight + (P.α.count 0 : ℤ) ≤ 0 := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.minHeight_of_degree_eq_zero hd, (P.degree_eq_zero_iff.mp hd).1, Multiset.count_zero]
    norm_num
  by_cases h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α
  · have hmem : -(P.α.count 0 : ℤ) ∈ P.recordedHeights := by
      rw [P.mem_recordedHeights]
      refine ⟨0, h0, P.α.count 0 - 1, Nat.sub_lt (Multiset.count_pos.mpr h0) one_pos, ?_⟩
      rw [rep_zero, P.countingFunction_of_one_le le_rfl]
      have hc : 1 ≤ P.α.count 0 := Multiset.count_pos.mpr h0
      push_cast [Nat.cast_sub hc]
      ring
    linarith [P.minHeight_le hmem]
  · rw [Multiset.count_eq_zero.mpr h0, Nat.cast_zero, add_zero]
    have hlen : 0 < P.sortedReps.length := by simpa [P.length_sortedReps] using hd
    by_cases hα0 : (P.sortedReps[0] : AddCircle (1 : ℚ)) ∈ P.α
    · have hmem : (0 : ℤ) ∈ P.recordedHeights :=
        P.mem_recordedHeights_iff_exists_height.mpr ⟨0, hlen, hα0, P.height_zero⟩
      exact P.minHeight_le hmem
    · have h1 : P.height 1 = -1 := by
        rw [P.height_succ hlen, P.height_zero, P.step_of_notMem hα0, zero_add]
      obtain ⟨k, -, hk, hkh, hkh1⟩ := P.exists_height_eq_of_le_of_lt (h := -1) (b := 1)
        (by omega : 1 ≤ 2 * P.degree) (le_refl (2 * P.degree))
        (by omega) (by rw [P.height_two_mul_degree]; omega)
      have hmem : (-1 : ℤ) ∈ P.recordedHeights :=
        P.mem_recordedHeights_iff_exists_height_succ.mpr ⟨k, hk, hkh, hkh1⟩
      linarith [P.minHeight_le hmem]

theorem minHeight_le_zero : P.minHeight ≤ 0 := by
  have := P.minHeight_add_count_zero_le_zero
  omega

private theorem count_zero_le_weight_add_one : P.α.count 0 ≤ P.weight + 1 := by
  by_cases h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α
  · have hc : 1 ≤ P.α.count 0 := Multiset.count_pos.mpr h0
    have hmin_mem : -(P.α.count 0 : ℤ) ∈ P.recordedHeights := by
      rw [P.mem_recordedHeights]
      refine ⟨0, h0, P.α.count 0 - 1, Nat.sub_lt hc one_pos, ?_⟩
      rw [rep_zero, P.countingFunction_of_one_le le_rfl]
      push_cast [Nat.cast_sub hc]
      ring
    have hmax_mem : (-1 : ℤ) ∈ P.recordedHeights := by
      rw [P.mem_recordedHeights]
      refine ⟨0, h0, 0, hc, ?_⟩
      rw [rep_zero, P.countingFunction_of_one_le le_rfl]
      ring
    have hmin := P.minHeight_le hmin_mem
    have hmax := P.le_maxHeight hmax_mem
    have hw := P.natCast_weight
    omega
  · rw [Multiset.count_eq_zero.mpr h0]
    exact Nat.zero_le _

/-- The total multiplicity of `0` in `α + β` cannot exceed `w + 1`. -/
theorem count_zero_add_count_zero_le_weight_add_one :
    P.α.count 0 + P.β.count 0 ≤ P.weight + 1 := by
  by_cases h0 : (0 : AddCircle (1 : ℚ)) ∈ P.α
  · rw [Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α h0), add_zero]
    exact P.count_zero_le_weight_add_one
  · rw [Multiset.count_eq_zero.mpr h0, zero_add]
    simpa [swap_α, weight_swap] using P.swap.count_zero_le_weight_add_one

private theorem two_dvd_weight_add_one_sub_count_zero {P : Parameters} (hneg : -P = P)
    (hd : 0 < P.degree) :
    (P.weight : ℤ) + 1 - P.α.count 0 - P.β.count 0 = 2 * (-P.minHeight - P.α.count 0) := by
  have hw : (P.weight : ℤ) = P.maxHeight - P.minHeight := P.natCast_weight
  have hsum := minHeight_add_maxHeight_of_neg_eq hneg hd
  linarith

/-- **First parity law** for negation-stable parameter pairs of positive degree: the weight is even
if and only if `0` occurs an odd number of times in `α + β`. -/
theorem even_weight_iff_odd_count_zero {P : Parameters} (hneg : -P = P) (hd : 0 < P.degree) :
    Even P.weight ↔ Odd (P.α.count 0 + P.β.count 0) := by
  have hid := two_dvd_weight_add_one_sub_count_zero hneg hd
  rw [Nat.even_iff, Nat.odd_iff]
  omega

private theorem card_eq_card_lt_half_add_gt_half_add_count (s : Multiset (AddCircle (1 : ℚ))) :
    s.card = (s.filter fun x ↦ rep x < 1 / 2).card +
      (s.filter fun x ↦ 1 / 2 < rep x ∧ rep x < 1).card +
      s.count 0 + s.count ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  let half : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hhalf : rep half = 1 / 2 := rep_coe_of_mem (by norm_num)
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons, Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons,
      Multiset.count_cons]
    have hxmem := rep_mem_Ioc x
    rcases lt_trichotomy (rep x) (1 / 2) with hlt | heq | hgt
    · have hx0 : (0 : AddCircle (1 : ℚ)) ≠ x := fun h ↦ by
        rw [← h, rep_zero] at hlt; norm_num at hlt
      have hxh : half ≠ x := fun h ↦ by rw [← h, hhalf] at hlt; norm_num at hlt
      rw [ite_eq_left hlt, ite_eq_right (not_and_of_not_left _ (not_lt.mpr hlt.le)),
        ite_eq_right hx0, ite_eq_right hxh]
      simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_zero]
      omega
    · have hxh : half = x := (rep_injective (heq.trans hhalf.symm)).symm
      have hx0 : (0 : AddCircle (1 : ℚ)) ≠ x := fun h ↦ by
        rw [← h, rep_zero] at heq; norm_num at heq
      rw [ite_eq_right (not_lt.mpr heq.ge),
        ite_eq_right (not_and_of_not_left _ (not_lt.mpr heq.le)),
        ite_eq_right hx0, ite_eq_left hxh]
      simp only [Multiset.card_add, Multiset.card_zero]
      omega
    · rcases eq_or_lt_of_le hxmem.2 with hx1 | hxlt1
      · have hx0 : (0 : AddCircle (1 : ℚ)) = x := (rep_eq_one_iff.mp hx1).symm
        have hxh : half ≠ x := fun h ↦ by rw [← h, hhalf] at hgt; exact lt_irrefl _ hgt
        rw [ite_eq_right (not_lt.mpr hgt.le),
          ite_eq_right (not_and_of_not_right _ (not_lt.mpr hx1.ge)),
          ite_eq_left hx0, ite_eq_right hxh]
        simp only [Multiset.card_add, Multiset.card_zero]
        omega
      · have hx0 : (0 : AddCircle (1 : ℚ)) ≠ x := fun h ↦ by
          rw [← h, rep_zero] at hxlt1; exact lt_irrefl _ hxlt1
        have hxh : half ≠ x := fun h ↦ by rw [← h, hhalf] at hgt; exact lt_irrefl _ hgt
        rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left ⟨hgt, hxlt1⟩,
          ite_eq_right hx0, ite_eq_right hxh]
        simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_zero]
        omega

/-- Partitioning a negation-stable multiset in `ℚ/ℤ` around `1/2` pairs elements outside
`{0, 1/2}` with their negatives, so `s.card ≡ s.count 0 + s.count (1/2) (mod 2)`. -/
private theorem card_eq_two_mul_add_count_zero_add_half {s : Multiset (AddCircle (1 : ℚ))}
    (hs : s.map Neg.neg = s) :
    s.card = 2 * (s.filter fun x ↦ rep x < 1 / 2).card +
      s.count 0 + s.count ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  have hmap : (s.map Neg.neg).filter (fun y ↦ rep y < 1 / 2) =
      (s.filter fun x ↦ 1 / 2 < rep x ∧ rep x < 1).map Neg.neg := by
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun x _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases hx : x = 0
    · subst hx
      simp only [neg_zero, rep_zero]
      norm_num
    · rw [rep_neg_of_ne_zero hx]
      have hx1 : rep x < 1 := (rep_le_one x).lt_of_ne (mt rep_eq_one_iff.mp hx)
      exact ⟨fun h ↦ ⟨by linarith, hx1⟩, fun h ↦ by linarith⟩
  have hupper := congrArg Multiset.card hmap
  rw [hs, Multiset.card_map, eq_comm] at hupper
  have hpart := card_eq_card_lt_half_add_gt_half_add_count s
  rw [hupper] at hpart
  linarith

/-- **Second parity law** for negation-stable parameter pairs: odd weight forces even degree. -/
theorem even_degree_of_odd_weight {P : Parameters} (hneg : -P = P) (hw : Odd P.weight) :
    Even P.degree := by
  have hd : 0 < P.degree := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [P.weight_of_degree_eq_zero h] at hw
    exact Nat.not_odd_zero hw
  have hodd : ¬ Odd (P.α.count 0 + P.β.count 0) :=
    (even_weight_iff_odd_count_zero hneg hd).not.mp (Nat.not_even_iff_odd.mpr hw)
  have heven0 : Even (P.α.count 0 + P.β.count 0) := Nat.not_odd_iff_even.mp hodd
  have hdisj0 : P.α.count 0 = 0 ∨ P.β.count 0 = 0 := by
    by_cases h : (0 : AddCircle (1 : ℚ)) ∈ P.α
    · exact .inr (Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α h))
    · exact .inl (Multiset.count_eq_zero.mpr h)
  have hα0 : Even (P.α.count 0) := by
    rcases hdisj0 with h | h
    · exact h ▸ Even.zero
    · rwa [h, add_zero] at heven0
  have hβ0 : Even (P.β.count 0) := by
    rcases hdisj0 with h | h
    · rwa [h, zero_add] at heven0
    · exact h ▸ Even.zero
  have hnegα : P.α.map Neg.neg = P.α := congrArg Parameters.α hneg
  have hnegβ : P.β.map Neg.neg = P.β := congrArg Parameters.β hneg
  have hcα := card_eq_two_mul_add_count_zero_add_half hnegα
  have hcβ := card_eq_two_mul_add_count_zero_add_half hnegβ
  let half : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hdisjh : P.α.count half = 0 ∨ P.β.count half = 0 := by
    by_cases h : half ∈ P.α
    · exact .inr (Multiset.count_eq_zero.mpr (P.notMem_β_of_mem_α h))
    · exact .inl (Multiset.count_eq_zero.mpr h)
  rcases hdisjh with h | h
  · rw [← card_α, hcα, h, add_zero]
    exact (even_two_mul _).add hα0
  · rw [← card_β, hcβ, h, add_zero]
    exact (even_two_mul _).add hβ0

end Parameters

/-! ### Cyclotomic data: Hodge symmetry, parity laws, twist, and type -/

/-- The type of a hypergeometric motive of a cyclotomic datum: orthogonal in even weight and
symplectic in odd weight. -/
inductive MotiveType
  | orthogonal
  | symplectic
  deriving DecidableEq, Repr

namespace CyclotomicData

variable (D : CyclotomicData)

@[simp]
theorem weight_swap : D.swap.weight = D.weight := by
  simp [weight_def]

@[simp]
theorem hodgeVector_swap : D.swap.hodgeVector = D.hodgeVector := by
  simp only [hodgeVector_def, toParameters_swap]
  exact Parameters.hodgeVector_swap_of_neg_eq D.neg_toParameters

theorem hodgeNumber_symm {p : ℕ} (hp : p ≤ D.weight) :
    D.toParameters.hodgeNumber p = D.toParameters.hodgeNumber (D.weight - p) := by
  rw [weight_def] at hp ⊢
  exact Parameters.hodgeNumber_symm D.neg_toParameters hp

@[simp]
theorem reverse_hodgeVector : D.hodgeVector.reverse = D.hodgeVector := by
  rw [hodgeVector_def]
  exact Parameters.reverse_hodgeVector D.neg_toParameters

private theorem count_zero_toParameters_α : D.toParameters.α.count 0 = D.multOneA := by
  classical
  rw [toParameters_α, count_primitiveClasses]
  simp [count_one_A]

private theorem count_zero_toParameters_β : D.toParameters.β.count 0 = D.multOneB := by
  classical
  rw [toParameters_β, count_primitiveClasses]
  simp [count_one_B]

theorem multOneA_add_multOneB_le_weight_add_one : D.multOneA + D.multOneB ≤ D.weight + 1 := by
  rw [← D.count_zero_toParameters_α, ← D.count_zero_toParameters_β, weight_def]
  exact D.toParameters.count_zero_add_count_zero_le_weight_add_one

/-- **First parity law**: for positive degree, the weight `w` is even if and only if `m_A + m_B`
is odd. -/
theorem even_weight_iff (hd : 0 < D.degree) : Even D.weight ↔ Odd (D.multOneA + D.multOneB) := by
  rw [weight_def, ← D.count_zero_toParameters_α, ← D.count_zero_toParameters_β]
  exact Parameters.even_weight_iff_odd_count_zero D.neg_toParameters (by rwa [degree_toParameters])

/-- The Hodge-normalisation exponent `δ = (w + 1 - m_A - m_B) / 2`: the power of `q` turning the
finite hypergeometric sum `H_q` into the Frobenius trace of the Hodge-normalised motive. For
positive degree the division is exact (`two_mul_hodgeTwist`), and for degree `0` it gives `0`. -/
noncomputable def hodgeTwist : ℕ := (D.weight + 1 - D.multOneA - D.multOneB) / 2

theorem hodgeTwist_def : D.hodgeTwist = (D.weight + 1 - D.multOneA - D.multOneB) / 2 := (rfl)

@[simp]
theorem hodgeTwist_default : (default : CyclotomicData).hodgeTwist = 0 := by
  simp [hodgeTwist_def, weight_def, Parameters.weight_of_degree_eq_zero]

theorem hodgeTwist_eq_zero_of_degree_eq_zero (hd : D.degree = 0) : D.hodgeTwist = 0 := by
  obtain ⟨hA, hB⟩ := D.degree_eq_zero_iff.mp hd
  have hmA : D.multOneA = 0 := D.multOneA_eq_zero_iff.mpr (by simp [hA])
  have hmB : D.multOneB = 0 := D.multOneB_eq_zero_iff.mpr (by simp [hB])
  rw [hodgeTwist_def, weight_def, D.toParameters.weight_of_degree_eq_zero (by simpa using hd), hmA,
    hmB]

@[simp]
theorem hodgeTwist_swap : D.swap.hodgeTwist = D.hodgeTwist := by
  rw [hodgeTwist_def, hodgeTwist_def, weight_swap, multOneA_swap, multOneB_swap, Nat.sub_sub,
    add_comm D.multOneB D.multOneA, ← Nat.sub_sub]

/-- For positive degree, the division defining `hodgeTwist` is exact:
`2 * δ + m_A + m_B = w + 1`. -/
theorem two_mul_hodgeTwist (hd : 0 < D.degree) :
    2 * D.hodgeTwist + D.multOneA + D.multOneB = D.weight + 1 := by
  have hle := D.multOneA_add_multOneB_le_weight_add_one
  have hev : Even (D.weight + 1 - (D.multOneA + D.multOneB)) := by
    by_cases hw : Even D.weight
    · have hodd := (D.even_weight_iff hd).mp hw
      rw [Nat.even_iff]
      rw [Nat.even_iff] at hw
      rw [Nat.odd_iff] at hodd
      omega
    · have hev' : Even (D.multOneA + D.multOneB) :=
        Nat.not_odd_iff_even.mp ((D.even_weight_iff hd).not.mp hw)
      have hodd : Odd D.weight := Nat.not_even_iff_odd.mp hw
      rw [Nat.even_iff] at hev' ⊢
      rw [Nat.odd_iff] at hodd
      omega
  rw [hodgeTwist_def, Nat.sub_sub, Nat.mul_div_cancel' hev.two_dvd]
  omega

/-- General form of the minimum-height identity for `hodgeTwist`: `δ = -minHeight - m_A`. -/
theorem hodgeTwist_eq_neg_minHeight_sub_multOneA :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight - D.multOneA := by
  rcases Nat.eq_zero_or_pos D.degree with hd | hd
  · obtain ⟨hA, _⟩ := D.degree_eq_zero_iff.mp hd
    rw [D.hodgeTwist_eq_zero_of_degree_eq_zero hd,
      D.toParameters.minHeight_of_degree_eq_zero (by simpa using hd),
      D.multOneA_eq_zero_iff.mpr (by simp [hA])]
    simp
  · have h2 := congrArg (Nat.cast : ℕ → ℤ) (D.two_mul_hodgeTwist hd)
    have hsum := Parameters.minHeight_add_maxHeight_of_neg_eq D.neg_toParameters
      (by rwa [degree_toParameters])
    have hw : (D.weight : ℤ) = D.toParameters.maxHeight - D.toParameters.minHeight := by
      rw [weight_def]
      exact D.toParameters.natCast_weight
    rw [D.count_zero_toParameters_α, D.count_zero_toParameters_β] at hsum
    push_cast at h2
    linarith

/-- When `1 ∉ A`, the Hodge twist equals minus the least recorded height of the zigzag. -/
theorem hodgeTwist_eq_neg_minHeight (hA : 1 ∉ D.A) :
    (D.hodgeTwist : ℤ) = -D.toParameters.minHeight := by
  rw [D.hodgeTwist_eq_neg_minHeight_sub_multOneA, D.multOneA_eq_zero_iff.mpr hA, Nat.cast_zero,
    sub_zero]

/-- **Second parity law**: odd weight forces even degree. -/
theorem even_degree_of_odd_weight (hw : Odd D.weight) : Even D.degree := by
  rw [← degree_toParameters]
  rw [weight_def] at hw
  exact Parameters.even_degree_of_odd_weight D.neg_toParameters hw

/-- The type of a cyclotomic datum: orthogonal for even weight and symplectic for odd weight. -/
noncomputable def type : MotiveType := if Even D.weight then .orthogonal else .symplectic

theorem type_def : D.type = if Even D.weight then .orthogonal else .symplectic := (rfl)

@[simp]
theorem type_default : (default : CyclotomicData).type = .orthogonal := by
  simp [type_def, weight_def, Parameters.weight_of_degree_eq_zero]

theorem type_of_degree_eq_zero (hd : D.degree = 0) : D.type = .orthogonal := by
  simp [type_def, weight_def, D.toParameters.weight_of_degree_eq_zero (by simpa using hd)]

@[simp]
theorem type_swap : D.swap.type = D.type := by
  simp [type_def]

theorem type_eq_orthogonal_iff : D.type = .orthogonal ↔ Even D.weight := by
  rw [type_def]
  split_ifs with hw
  · exact iff_of_true rfl hw
  · exact iff_of_false (by decide) hw

theorem type_eq_symplectic_iff : D.type = .symplectic ↔ Odd D.weight := by
  rw [type_def]
  split_ifs with hw
  · exact iff_of_false (by decide) (Nat.not_odd_iff_even.mpr hw)
  · exact iff_of_true rfl (Nat.not_even_iff_odd.mp hw)

theorem type_eq_orthogonal_iff_odd_multOne (hd : 0 < D.degree) :
    D.type = .orthogonal ↔ Odd (D.multOneA + D.multOneB) := by
  rw [D.type_eq_orthogonal_iff, D.even_weight_iff hd]

theorem type_eq_symplectic_iff_even_multOne (hd : 0 < D.degree) :
    D.type = .symplectic ↔ Even (D.multOneA + D.multOneB) := by
  rw [D.type_eq_symplectic_iff, ← Nat.not_even_iff_odd, D.even_weight_iff hd, Nat.not_odd_iff_even]

theorem even_degree_of_type_eq_symplectic (ht : D.type = .symplectic) : Even D.degree :=
  D.even_degree_of_odd_weight (D.type_eq_symplectic_iff.mp ht)

end CyclotomicData

end TauCeti.Hypergeometric
