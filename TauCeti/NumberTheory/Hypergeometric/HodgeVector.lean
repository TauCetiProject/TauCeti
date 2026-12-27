/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.NumberTheory.Hypergeometric.Zigzag
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The weight and the Hodge vector of a hypergeometric parameter pair

The zigzag walk of a parameter pair `(α, β)` records each class of `α` at the height from which
its up-step leaves. In block form, the `c` copies of a class `a ∈ α` of multiplicity `c` are
recorded at the heights `Z(rep a) - c, …, Z(rep a) - 1`, with `Z` the counting function. If the
recorded heights range over `[m, m + w]`, then `w` is the *weight* of the pair and the number
`h_p` of classes recorded at height `m + p` is its `p`-th *Hodge number*; the list
`(h_0, …, h_w)` is the *Hodge vector*. These are the numbers the LMFDB displays as the weight and
the Hodge vector of a hypergeometric family, and by a theorem of Fedorov they are the Hodge numbers
of the variation of Hodge structure attached to the family.

This file defines these invariants and proves their basic properties:

* the recorded heights are the heights from which the walk takes its up-steps, counted with
  multiplicity, so the block form agrees with the walk;
* for positive degree the recorded heights fill `[m, m + w]`, so every Hodge number `h_p` with
  `p ≤ w` is positive, and those with `p > w` vanish;
* for positive degree the walk ranges over `[m, m + w + 1]`, and the weight is
  `max Z - min Z - 1` over `0` and the values `Z(rep x)`, `x ∈ α ∪ β`; this is the form of the
  weight computed by Sage and Magma;
* the Hodge numbers add up to the degree;
* the shift `(α, β) ↦ (μ + α, μ + β)` translates all recorded heights by the same integer, so it
  preserves the weight, the Hodge numbers and the Hodge vector.

For the pair of degree `0` nothing is recorded; then `m = w = 0` and the Hodge vector is `(0)`.

## Main declarations

* `TauCeti.Hypergeometric.Parameters.recordedHeights`: the recorded heights, with
  `mem_recordedHeights`, `card_recordedHeights` and the walk forms
  `recordedHeights_eq_map_height`, `mem_recordedHeights_iff_exists_height` and
  `mem_recordedHeights_iff_exists_height_succ`.
* `TauCeti.Hypergeometric.Parameters.minHeight`, `maxHeight`, with `isLeast_minHeight`,
  `isGreatest_maxHeight` and `toFinset_recordedHeights` (the recorded heights fill the interval).
* `TauCeti.Hypergeometric.Parameters.range_height`: the walk ranges over
  `[minHeight, maxHeight + 1]`.
* `TauCeti.Hypergeometric.Parameters.weight_eq_sSup_sub_sInf`: the sorted-height formula
  `w = max Z - min Z - 1`, from `sSup_countingFunction` and `sInf_countingFunction`.
* `TauCeti.Hypergeometric.Parameters.weight`, `hodgeNumber` and `hodgeVector`, with
  `hodgeNumber_pos_iff`, `sum_range_hodgeNumber` and `sum_hodgeVector`.
* `TauCeti.Hypergeometric.Parameters.recordedHeights_vadd`, `weight_vadd` and
  `hodgeVector_vadd`: invariance under shifts.
* `TauCeti.Hypergeometric.CyclotomicData.weight`, `hodgeVector`: the weight and the Hodge vector
  of a cyclotomic datum, those of its parameter pair.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022) (the zigzag procedure for the Hodge numbers).
* R. Fedorov, *Variations of Hodge structures for hypergeometric differential operators and
  parabolic Higgs bundles*, Int. Math. Res. Not. IMRN (2018), Theorem 1.
* The LMFDB knowl `hgm.zigzagplot`.
-/

public section

namespace TauCeti.Hypergeometric

namespace Parameters

variable (P : Parameters) {a : AddCircle (1 : ℚ)} {h : ℤ} {i p : ℕ}

/-! ### The recorded heights -/

/-- The heights at which the zigzag walk records the classes of `α`, in block form: the `c`
copies of a class `a ∈ α` of multiplicity `c` are recorded at `Z(rep a) - c, …, Z(rep a) - 1`,
with `Z` the counting function. For `α = (1/2, 1/2)`, `β = (1, 1)` this is `{0, 1}`. -/
noncomputable def recordedHeights : Multiset ℤ :=
  ∑ a ∈ P.α.toFinset,
    (Multiset.range (P.α.count a)).map fun j : ℕ ↦ P.countingFunction (rep a) - 1 - j

theorem recordedHeights_def : P.recordedHeights = ∑ a ∈ P.α.toFinset,
    (Multiset.range (P.α.count a)).map fun j : ℕ ↦ P.countingFunction (rep a) - 1 - j := (rfl)

theorem mem_recordedHeights : h ∈ P.recordedHeights ↔
    ∃ a ∈ P.α, ∃ j < P.α.count a, P.countingFunction (rep a) - 1 - j = h := by
  simp [recordedHeights_def, Multiset.mem_sum]

@[simp]
theorem card_recordedHeights : Multiset.card P.recordedHeights = P.degree := by
  simp [recordedHeights_def, Multiset.card_sum, ← card_α]

@[simp]
theorem recordedHeights_eq_zero_iff : P.recordedHeights = 0 ↔ P.degree = 0 := by
  rw [← Multiset.card_eq_zero, card_recordedHeights]

/-- The recorded heights in walk form: they are the heights of the walk at the entries of the
sorted list that come from `α`, the positions of its up-steps. -/
theorem mem_recordedHeights_iff_exists_height : h ∈ P.recordedHeights ↔
    ∃ i, ∃ hi : i < P.sortedReps.length,
      (P.sortedReps[i] : AddCircle (1 : ℚ)) ∈ P.α ∧ P.height i = h := by
  rw [mem_recordedHeights]
  constructor
  · -- The copy recorded at `Z(rep a) - 1 - j` leaves from position `blockStart a + (c - 1 - j)`.
    rintro ⟨a, ha, j, hj, rfl⟩
    have hlen := P.blockStart_add_count_le a
    rw [P.count_add_of_mem_α ha] at hlen
    refine ⟨P.blockStart a + (P.α.count a - 1 - j), by rw [length_sortedReps]; omega, ?_, ?_⟩
    · rw [P.getElem_sortedReps_of_le_of_lt (a := a) (by omega)
        (by rw [P.count_add_of_mem_α ha]; omega), coe_rep]
      exact ha
    · rw [P.height_blockStart_add_of_mem_α ha (by omega)]
      push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ P.α.count a)]
      ring
  · -- Conversely, an `α`-entry at position `i` is a copy in the block of its class.
    rintro ⟨i, hi, hα, rfl⟩
    have h₁ := P.blockStart_le hi
    have h₂ := P.lt_blockStart_add_count hi
    set a : AddCircle (1 : ℚ) := ((P.sortedReps[i] : ℚ) : AddCircle (1 : ℚ))
    rw [P.count_add_of_mem_α hα] at h₂
    refine ⟨a, hα, P.α.count a - 1 - (i - P.blockStart a), by omega, ?_⟩
    have := P.height_blockStart_add_of_mem_α hα (j := i - P.blockStart a) (by omega)
    rw [Nat.add_sub_cancel' h₁] at this
    rw [this]
    push_cast [Nat.sub_sub, Nat.cast_sub h₁, Nat.cast_sub (by omega : 1 + (i - P.blockStart a) ≤
      P.α.count a)]
    ring

/-- The recorded heights in up-step form: they are the heights from which the walk takes an
up-step. -/
theorem mem_recordedHeights_iff_exists_height_succ : h ∈ P.recordedHeights ↔
    ∃ i < 2 * P.degree, P.height i = h ∧ P.height (i + 1) = h + 1 := by
  rw [mem_recordedHeights_iff_exists_height]
  constructor
  · rintro ⟨i, hi, hα, rfl⟩
    refine ⟨i, by simpa using hi, rfl, ?_⟩
    rw [P.height_succ hi, P.step_of_mem hα]
  · rintro ⟨i, hi, rfl, h'⟩
    have hi' : i < P.sortedReps.length := by simpa using hi
    refine ⟨i, hi', by_contra fun hα ↦ ?_, rfl⟩
    have := P.height_succ hi'
    rw [P.step_of_notMem hα] at this
    omega

/-- The up-steps of the walk are the positions in the blocks of the classes of `α`. -/
private theorem filter_range_height_succ_eq_biUnion :
    (Finset.range (2 * P.degree)).filter (fun i ↦ P.height (i + 1) = P.height i + 1) =
      P.α.toFinset.biUnion fun a ↦ Finset.Ico (P.blockStart a) (P.blockStart a + P.α.count a) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Multiset.mem_toFinset,
    Finset.mem_Ico]
  constructor
  · rintro ⟨hi, hup⟩
    have hi' : i < P.sortedReps.length := by simpa using hi
    have hα : (P.sortedReps[i] : AddCircle (1 : ℚ)) ∈ P.α := by
      by_contra hα
      rw [P.height_succ hi', P.step_of_notMem hα] at hup
      omega
    have h₂ := P.lt_blockStart_add_count hi'
    rw [P.count_add_of_mem_α hα] at h₂
    exact ⟨_, hα, P.blockStart_le hi', h₂⟩
  · rintro ⟨a, ha, h₁, h₂⟩
    have hlen := P.blockStart_add_count_le a
    rw [P.count_add_of_mem_α ha] at hlen
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
    refine ⟨by omega, ?_⟩
    rw [add_assoc, P.height_blockStart_add_of_mem_α ha (by omega),
      P.height_blockStart_add_of_mem_α ha (by omega)]
    push_cast
    ring

/-- Distinct classes of `α` have disjoint blocks, since each position of a block holds the
representative of its class. -/
private theorem pairwiseDisjoint_Ico_blockStart :
    (P.α.toFinset : Set (AddCircle (1 : ℚ))).PairwiseDisjoint
      fun a ↦ Finset.Ico (P.blockStart a) (P.blockStart a + P.α.count a) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Multiset.mem_toFinset] at ha hb
  refine Finset.disjoint_left.2 fun i hia hib ↦ hab ?_
  rw [Finset.mem_Ico, ← P.count_add_of_mem_α ha] at hia
  rw [Finset.mem_Ico, ← P.count_add_of_mem_α hb] at hib
  exact rep_injective ((P.getElem_sortedReps_of_le_of_lt hia.1 hia.2).symm.trans
    (P.getElem_sortedReps_of_le_of_lt hib.1 hib.2))

/-- The recorded heights in walk form, with multiplicities: they are the heights from which the
walk takes its up-steps, each counted once per up-step. -/
theorem recordedHeights_eq_map_height : P.recordedHeights =
    ((Multiset.range (2 * P.degree)).filter fun i ↦ P.height (i + 1) = P.height i + 1).map
      P.height := by
  have hmap (s : Finset ℕ) (f : ℕ → ℤ) : s.val.map f = ∑ i ∈ s, {f i} := by
    rw [← Finset.sum_map_val, ← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map,
      Function.comp_def]
  -- Split the up-steps into the blocks of the classes of `α`.
  rw [← Finset.range_val, ← Finset.filter_val, hmap, filter_range_height_succ_eq_biUnion,
    Finset.sum_biUnion P.pairwiseDisjoint_Ico_blockStart, recordedHeights_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Multiset.mem_toFinset] at ha
  -- Inside the block of `a`, the `j`-th up-step leaves from `Z(rep a) - c + j`; reflecting `j`
  -- gives the block form `Z(rep a) - 1 - j`.
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Finset.range_val, hmap,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [P.height_blockStart_add_of_mem_α ha (by omega)]
  congr 1
  push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ P.α.count a)]
  ring

/-! ### The extreme heights -/

/-- The least recorded height `m`; it is `0` when nothing is recorded. -/
noncomputable def minHeight : ℤ := sInf (P.recordedHeights.toFinset : Set ℤ)

/-- The greatest recorded height `m + w`; it is `0` when nothing is recorded. -/
noncomputable def maxHeight : ℤ := sSup (P.recordedHeights.toFinset : Set ℤ)

theorem minHeight_def : P.minHeight = sInf (P.recordedHeights.toFinset : Set ℤ) := (rfl)

theorem maxHeight_def : P.maxHeight = sSup (P.recordedHeights.toFinset : Set ℤ) := (rfl)

theorem minHeight_le (hh : h ∈ P.recordedHeights) : P.minHeight ≤ h :=
  csInf_le (Finset.bddBelow _) (by simpa using hh)

theorem le_maxHeight (hh : h ∈ P.recordedHeights) : h ≤ P.maxHeight :=
  le_csSup (Finset.bddAbove _) (by simpa using hh)

theorem minHeight_mem (hd : 0 < P.degree) : P.minHeight ∈ P.recordedHeights := by
  have hne : P.recordedHeights ≠ 0 := by simpa using hd.ne'
  simpa [minHeight_def] using
    Int.csInf_mem (Finset.coe_nonempty.2 (Multiset.toFinset_nonempty.2 hne)) (Finset.bddBelow _)

theorem maxHeight_mem (hd : 0 < P.degree) : P.maxHeight ∈ P.recordedHeights := by
  have hne : P.recordedHeights ≠ 0 := by simpa using hd.ne'
  simpa [maxHeight_def] using
    Int.csSup_mem (Finset.coe_nonempty.2 (Multiset.toFinset_nonempty.2 hne)) (Finset.bddAbove _)

theorem isLeast_minHeight (hd : 0 < P.degree) :
    IsLeast {h | h ∈ P.recordedHeights} P.minHeight :=
  ⟨P.minHeight_mem hd, fun _ ↦ P.minHeight_le⟩

theorem isGreatest_maxHeight (hd : 0 < P.degree) :
    IsGreatest {h | h ∈ P.recordedHeights} P.maxHeight :=
  ⟨P.maxHeight_mem hd, fun _ ↦ P.le_maxHeight⟩

theorem minHeight_of_degree_eq_zero (hd : P.degree = 0) : P.minHeight = 0 := by
  simp [minHeight_def, (P.recordedHeights_eq_zero_iff).2 hd]

theorem maxHeight_of_degree_eq_zero (hd : P.degree = 0) : P.maxHeight = 0 := by
  simp [maxHeight_def, (P.recordedHeights_eq_zero_iff).2 hd]

theorem minHeight_le_maxHeight : P.minHeight ≤ P.maxHeight := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.minHeight_of_degree_eq_zero hd, P.maxHeight_of_degree_eq_zero hd]
  · exact P.minHeight_le (P.maxHeight_mem hd)

/-- For positive degree the recorded heights fill the interval between their extremes: between
two recorded heights the walk passes every intermediate height on an up-step. -/
theorem toFinset_recordedHeights (hd : 0 < P.degree) :
    P.recordedHeights.toFinset = Finset.Icc P.minHeight P.maxHeight := by
  ext h
  simp only [Multiset.mem_toFinset, Finset.mem_Icc]
  refine ⟨fun hh ↦ ⟨P.minHeight_le hh, P.le_maxHeight hh⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain rfl | h₂ := h₂.eq_or_lt
  · exact P.maxHeight_mem hd
  -- The least recorded height is reached at a position `i`, the greatest at a position `j`.
  obtain ⟨i, hi, -, hmin⟩ := P.mem_recordedHeights_iff_exists_height.1 (P.minHeight_mem hd)
  obtain ⟨j, hj, -, hmax⟩ := P.mem_recordedHeights_iff_exists_height.1 (P.maxHeight_mem hd)
  rw [length_sortedReps] at hi hj
  -- A nonnegative `h` lies between the start `0` and position `j`, a negative one between
  -- position `i` and the end `0` of the walk.
  obtain ⟨k, hk, rfl, hk'⟩ : ∃ k < 2 * P.degree, P.height k = h ∧ P.height (k + 1) = h + 1 := by
    rcases le_or_gt 0 h with h0 | h0
    · obtain ⟨k, -, hk, hk'⟩ := P.exists_height_eq_of_le_of_lt (Nat.zero_le j) hj.le
        (by simpa using h0) (by omega)
      exact ⟨k, by omega, hk'⟩
    · obtain ⟨k, -, hk, hk'⟩ := P.exists_height_eq_of_le_of_lt (h := h) hi.le
        (le_refl (2 * P.degree)) (by omega) (by rwa [height_two_mul_degree])
      exact ⟨k, hk, hk'⟩
  exact P.mem_recordedHeights_iff_exists_height_succ.2 ⟨k, hk, rfl, hk'⟩

/-- For positive degree, a height is recorded exactly when it lies between the extremes. -/
theorem mem_recordedHeights_iff_mem_Icc (hd : 0 < P.degree) :
    h ∈ P.recordedHeights ↔ h ∈ Set.Icc P.minHeight P.maxHeight := by
  rw [← Multiset.mem_toFinset, P.toFinset_recordedHeights hd, Finset.mem_Icc, Set.mem_Icc]

/-! ### The weight and the Hodge numbers -/

/-- The weight `w` of a parameter pair: the spread `maxHeight - minHeight` of its recorded
heights. -/
noncomputable def weight : ℕ := (P.maxHeight - P.minHeight).toNat

theorem weight_def : P.weight = (P.maxHeight - P.minHeight).toNat := (rfl)

theorem natCast_weight : (P.weight : ℤ) = P.maxHeight - P.minHeight :=
  Int.toNat_of_nonneg (sub_nonneg.2 P.minHeight_le_maxHeight)

theorem minHeight_add_weight : P.minHeight + P.weight = P.maxHeight := by
  rw [natCast_weight]
  ring

theorem weight_of_degree_eq_zero (hd : P.degree = 0) : P.weight = 0 := by
  simp [weight_def, P.minHeight_of_degree_eq_zero hd, P.maxHeight_of_degree_eq_zero hd]

/-! ### The extreme heights of the walk -/

/-- The walk never rises above `maxHeight + 1`: its highest point is reached by an up-step. -/
theorem height_le_maxHeight_add_one (i : ℕ) : P.height i ≤ P.maxHeight + 1 := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.height_of_two_mul_degree_le (by omega), P.maxHeight_of_degree_eq_zero hd]
    norm_num
  -- The walk takes its greatest value at a position `k + 1 ≤ 2d`, since it ends where it starts.
  obtain ⟨j, hj, hjmax⟩ := (Finset.range (2 * P.degree + 1)).exists_max_image P.height
    ⟨0, by simp⟩
  have hle (k : ℕ) : P.height k ≤ P.height j := by
    rcases le_or_gt k (2 * P.degree) with hk | hk
    · exact hjmax k (by simp only [Finset.mem_range]; omega)
    · rw [P.height_of_two_mul_degree_le hk.le, ← P.height_zero]
      exact hjmax 0 (by simp)
  obtain ⟨k, hk, hkmax⟩ : ∃ k < 2 * P.degree, ∀ l, P.height l ≤ P.height (k + 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨2 * P.degree - 1, by omega, fun l ↦ ?_⟩
      rw [Nat.sub_add_cancel (by omega), height_two_mul_degree, ← P.height_zero]
      exact hle l
    · refine ⟨j - 1, ?_, fun l ↦ ?_⟩
      · simp only [Finset.mem_range] at hj
        omega
      · rw [Nat.sub_add_cancel hj0]
        exact hle l
  -- That step is an up-step, so it leaves from a recorded height.
  have hup : P.height (k + 1) = P.height k + 1 := by
    have := hkmax k
    rcases P.height_succ_eq_add_one_or_sub_one hk with h | h <;> omega
  have := P.le_maxHeight (P.mem_recordedHeights_iff_exists_height_succ.2 ⟨k, hk, rfl, hup⟩)
  linarith [hkmax i]

/-- The walk never falls below `minHeight`: its lowest point is left by an up-step. -/
theorem minHeight_le_height (i : ℕ) : P.minHeight ≤ P.height i := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [P.height_of_two_mul_degree_le (by omega), P.minHeight_of_degree_eq_zero hd]
  -- The walk takes its least value at a position `k < 2d`, since it ends where it starts.
  obtain ⟨j, hj, hjmin⟩ := (Finset.range (2 * P.degree + 1)).exists_min_image P.height
    ⟨0, by simp⟩
  have hle (k : ℕ) : P.height j ≤ P.height k := by
    rcases le_or_gt k (2 * P.degree) with hk | hk
    · exact hjmin k (by simp only [Finset.mem_range]; omega)
    · rw [P.height_of_two_mul_degree_le hk.le, ← P.height_zero]
      exact hjmin 0 (by simp)
  obtain ⟨k, hk, hkmin⟩ : ∃ k < 2 * P.degree, ∀ l, P.height k ≤ P.height l := by
    simp only [Finset.mem_range] at hj
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
    · exact ⟨j, hj, hle⟩
    · refine ⟨0, by omega, fun l ↦ ?_⟩
      rw [height_zero, ← P.height_two_mul_degree]
      exact hle l
  -- The next step is an up-step, so the least value is a recorded height.
  have hup : P.height (k + 1) = P.height k + 1 := by
    have := hkmin (k + 1)
    rcases P.height_succ_eq_add_one_or_sub_one hk with h | h <;> omega
  have := P.minHeight_le (P.mem_recordedHeights_iff_exists_height_succ.2 ⟨k, hk, rfl, hup⟩)
  linarith [hkmin i]

/-- For positive degree the walk ranges exactly over `[m, m + w + 1]`, with `m = minHeight` and
`m + w = maxHeight`. -/
theorem range_height (hd : 0 < P.degree) :
    Set.range P.height = Set.Icc P.minHeight (P.maxHeight + 1) := by
  ext h
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨P.minHeight_le_height i, P.height_le_maxHeight_add_one i⟩
  rcases h₂.lt_or_eq with h₂ | rfl
  · obtain ⟨i, -, hi, -⟩ := P.mem_recordedHeights_iff_exists_height_succ.1
      ((P.mem_recordedHeights_iff_mem_Icc hd).2 ⟨h₁, by omega⟩)
    exact ⟨i, hi⟩
  · obtain ⟨i, -, -, hi⟩ := P.mem_recordedHeights_iff_exists_height_succ.1 (P.maxHeight_mem hd)
    exact ⟨i + 1, hi⟩

/-! ### The sorted-height formula for the weight -/

/-- The values `0` and `Z(rep x)` for `x ∈ α ∪ β` are all heights of the walk. -/
private theorem exists_height_eq_of_mem_insert_zero {z : ℤ}
    (hz : z ∈ insert 0 ((P.α + P.β).map fun x ↦ P.countingFunction (rep x)).toFinset) :
    ∃ i, P.height i = z := by
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map] at hz
  obtain rfl | ⟨x, -, rfl⟩ := hz
  · exact ⟨0, P.height_zero⟩
  · exact ⟨_, P.height_card_filter_rep_le (rep x)⟩

/-- For positive degree, the largest of `0` and the values `Z(rep x)`, `x ∈ α ∪ β`, is
`maxHeight + 1`: the walk reaches its top at the end of a block of `α`. -/
theorem sSup_countingFunction (hd : 0 < P.degree) :
    sSup (insert 0 ((P.α + P.β).map fun x ↦ P.countingFunction (rep x)).toFinset : Set ℤ) =
      P.maxHeight + 1 := by
  refine IsGreatest.csSup_eq ⟨?_, fun z hz ↦ ?_⟩
  · -- The up-step from the greatest recorded height ends below `Z` at that entry, and `Z` is a
    -- height of the walk.
    obtain ⟨i, hi, hα, hmax⟩ := P.mem_recordedHeights_iff_exists_height.1 (P.maxHeight_mem hd)
    have hup := P.height_succ hi
    rw [P.step_of_mem hα, hmax] at hup
    have h₁ := P.height_succ_le_countingFunction hi hα
    have h₂ := P.height_le_maxHeight_add_one
      ((P.α + P.β).filter fun a ↦ rep a ≤ P.sortedReps[i]).card
    rw [P.height_card_filter_rep_le] at h₂
    have hZ : P.countingFunction P.sortedReps[i] = P.maxHeight + 1 := by omega
    simp only [Set.mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset,
      Multiset.mem_map]
    refine Or.inr ⟨_, Multiset.mem_add.2 (Or.inl hα), ?_⟩
    rw [P.rep_coe_of_mem_sortedReps (List.getElem_mem hi), hZ]
  · obtain ⟨j, rfl⟩ := P.exists_height_eq_of_mem_insert_zero (by simpa using hz)
    exact P.height_le_maxHeight_add_one j

/-- The least of `0` and the values `Z(rep x)`, `x ∈ α ∪ β`, is `minHeight`: the walk reaches its
bottom at the end of a block of `β`, or at its start. -/
theorem sInf_countingFunction :
    sInf (insert 0 ((P.α + P.β).map fun x ↦ P.countingFunction (rep x)).toFinset : Set ℤ) =
      P.minHeight := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · obtain ⟨hα, hβ⟩ := P.degree_eq_zero_iff.1 hd
    simp [hα, hβ, P.minHeight_of_degree_eq_zero hd]
  refine IsLeast.csInf_eq ⟨?_, fun z hz ↦ ?_⟩
  · -- The least recorded height is left by an up-step; unless it is the start of the walk, it is
    -- reached by a down-step, which ends above `Z` at that entry.
    obtain ⟨i, hi, -, hmin⟩ := P.mem_recordedHeights_iff_exists_height.1 (P.minHeight_mem hd)
    simp only [Set.mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset,
      Multiset.mem_map]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact Or.inl (hmin.symm.trans P.height_zero)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k < P.sortedReps.length := by omega
    have hβ : (P.sortedReps[k] : AddCircle (1 : ℚ)) ∈ P.β := by
      obtain ⟨a, ha, hrep⟩ := P.mem_sortedReps.1 (List.getElem_mem hk)
      rw [← hrep, coe_rep]
      refine (Multiset.mem_add.1 ha).resolve_left fun hα ↦ ?_
      have h := P.height_succ hk
      rw [← hrep, P.step_rep_of_mem_α hα] at h
      have := P.minHeight_le_height k
      omega
    have h₁ := P.countingFunction_le_height_succ hk hβ
    have h₂ := P.minHeight_le_height ((P.α + P.β).filter fun a ↦ rep a ≤ P.sortedReps[k]).card
    rw [P.height_card_filter_rep_le] at h₂
    refine Or.inr ⟨_, Multiset.mem_add.2 (Or.inr hβ), ?_⟩
    rw [P.rep_coe_of_mem_sortedReps (List.getElem_mem hk)]
    omega
  · obtain ⟨j, rfl⟩ := P.exists_height_eq_of_mem_insert_zero (by simpa using hz)
    exact P.minHeight_le_height j

/-- **Sage's and Magma's form of the weight.** For positive degree, the weight is
`max Z - min Z - 1`, where `Z` ranges over the values `Z(rep x)` for `x ∈ α ∪ β` together with
`0`. The hypothesis is needed: the pair of degree `0` has weight `0`, while the right side is
`0 - 0 - 1 = -1`. -/
theorem weight_eq_sSup_sub_sInf (hd : 0 < P.degree) :
    (P.weight : ℤ) =
      sSup (insert 0 ((P.α + P.β).map fun x ↦ P.countingFunction (rep x)).toFinset : Set ℤ) -
        sInf (insert 0 ((P.α + P.β).map fun x ↦ P.countingFunction (rep x)).toFinset : Set ℤ) -
          1 := by
  rw [P.sSup_countingFunction hd, P.sInf_countingFunction, natCast_weight]
  ring

/-- The Hodge number `h_p`: the number of classes of `α` recorded at height `minHeight + p`. -/
noncomputable def hodgeNumber (p : ℕ) : ℕ := P.recordedHeights.count (P.minHeight + p)

theorem hodgeNumber_def (p : ℕ) :
    P.hodgeNumber p = P.recordedHeights.count (P.minHeight + p) := (rfl)

/-- For positive degree, the Hodge number `h_p` is positive exactly up to the weight. -/
theorem hodgeNumber_pos_iff (hd : 0 < P.degree) : 0 < P.hodgeNumber p ↔ p ≤ P.weight := by
  rw [hodgeNumber_def, Multiset.count_pos, P.mem_recordedHeights_iff_mem_Icc hd, Set.mem_Icc,
    ← minHeight_add_weight]
  omega

theorem hodgeNumber_eq_zero_of_weight_lt (hp : P.weight < p) : P.hodgeNumber p = 0 := by
  refine Multiset.count_eq_zero.2 fun hh ↦ ?_
  have := P.le_maxHeight hh
  rw [← minHeight_add_weight] at this
  omega

theorem hodgeNumber_of_degree_eq_zero (hd : P.degree = 0) (p : ℕ) : P.hodgeNumber p = 0 := by
  simp [hodgeNumber_def, (P.recordedHeights_eq_zero_iff).2 hd]

/-- The Hodge numbers add up to the degree. -/
theorem sum_range_hodgeNumber :
    ∑ p ∈ Finset.range (P.weight + 1), P.hodgeNumber p = P.degree := by
  -- Reindex by the heights `minHeight + p`, which cover every recorded height.
  have hinj : Set.InjOn (fun p : ℕ ↦ P.minHeight + p) (Finset.range (P.weight + 1)) :=
    fun p _ q _ hpq ↦ by simpa using hpq
  rw [← card_recordedHeights, ← Multiset.sum_count_eq_card (s := (Finset.range
    (P.weight + 1)).image fun p : ℕ ↦ P.minHeight + p), Finset.sum_image hinj]
  · simp only [hodgeNumber_def]
  intro h hh
  have h₁ := P.minHeight_le hh
  have h₂ := P.le_maxHeight hh
  rw [← minHeight_add_weight] at h₂
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨(h - P.minHeight).toNat, by omega, by omega⟩

/-- The Hodge vector `(h_0, …, h_w)`, the Hodge numbers up to the weight. -/
noncomputable def hodgeVector : List ℕ := (List.range (P.weight + 1)).map P.hodgeNumber

theorem hodgeVector_def : P.hodgeVector = (List.range (P.weight + 1)).map P.hodgeNumber := (rfl)

@[simp]
theorem length_hodgeVector : P.hodgeVector.length = P.weight + 1 := by
  simp [hodgeVector_def]

@[simp]
theorem getElem_hodgeVector (hp : p < P.hodgeVector.length) :
    P.hodgeVector[p] = P.hodgeNumber p := by
  simp [hodgeVector_def]

@[simp]
theorem sum_hodgeVector : P.hodgeVector.sum = P.degree := by
  rw [hodgeVector_def, ← P.sum_range_hodgeNumber, Finset.sum_eq_multiset_sum, Finset.range_val,
    ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]

theorem hodgeVector_of_degree_eq_zero (hd : P.degree = 0) : P.hodgeVector = [0] := by
  simp [hodgeVector_def, P.weight_of_degree_eq_zero hd, P.hodgeNumber_of_degree_eq_zero hd]

/-! ### Shifts -/

/-- A shift by `μ` translates the recorded heights by `-Z(1 - rep μ)`. -/
theorem recordedHeights_vadd (μ : AddCircle (1 : ℚ)) :
    (μ +ᵥ P).recordedHeights =
      P.recordedHeights.map (· - P.countingFunction (1 - rep μ)) := by
  have hinj : Function.Injective (μ + ·) := add_right_injective μ
  rw [recordedHeights_def, recordedHeights_def, vadd_α, Multiset.toFinset_map,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h, ← Multiset.mapAddMonoidHom_apply (· - _),
    map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Multiset.count_map_eq_count' _ _ hinj, Multiset.mapAddMonoidHom_apply,
    Multiset.map_map, Function.comp_def, P.countingFunction_vadd_rep_add]
  congr 1
  ext j
  ring

theorem minHeight_vadd (μ : AddCircle (1 : ℚ)) :
    (μ +ᵥ P).minHeight = P.minHeight - P.countingFunction (1 - rep μ) := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [(μ +ᵥ P).minHeight_of_degree_eq_zero (by rwa [degree_vadd]),
      P.minHeight_of_degree_eq_zero hd, P.countingFunction_of_degree_eq_zero hd, sub_zero]
  refine ((μ +ᵥ P).isLeast_minHeight (by rwa [degree_vadd])).unique ⟨?_, ?_⟩
  · exact (P.recordedHeights_vadd μ).symm ▸ Multiset.mem_map.2 ⟨_, P.minHeight_mem hd, rfl⟩
  · intro x hx
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 ((P.recordedHeights_vadd μ) ▸ hx)
    linarith [P.minHeight_le hh]

theorem maxHeight_vadd (μ : AddCircle (1 : ℚ)) :
    (μ +ᵥ P).maxHeight = P.maxHeight - P.countingFunction (1 - rep μ) := by
  rcases Nat.eq_zero_or_pos P.degree with hd | hd
  · rw [(μ +ᵥ P).maxHeight_of_degree_eq_zero (by rwa [degree_vadd]),
      P.maxHeight_of_degree_eq_zero hd, P.countingFunction_of_degree_eq_zero hd, sub_zero]
  refine ((μ +ᵥ P).isGreatest_maxHeight (by rwa [degree_vadd])).unique ⟨?_, ?_⟩
  · exact (P.recordedHeights_vadd μ).symm ▸ Multiset.mem_map.2 ⟨_, P.maxHeight_mem hd, rfl⟩
  · intro x hx
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 ((P.recordedHeights_vadd μ) ▸ hx)
    linarith [P.le_maxHeight hh]

@[simp]
theorem weight_vadd (μ : AddCircle (1 : ℚ)) : (μ +ᵥ P).weight = P.weight := by
  simp [weight_def, minHeight_vadd, maxHeight_vadd]

@[simp]
theorem hodgeNumber_vadd (μ : AddCircle (1 : ℚ)) (p : ℕ) :
    (μ +ᵥ P).hodgeNumber p = P.hodgeNumber p := by
  rw [hodgeNumber_def, recordedHeights_vadd, minHeight_vadd, show
    P.minHeight - P.countingFunction (1 - rep μ) + p =
      P.minHeight + p - P.countingFunction (1 - rep μ) by ring,
    Multiset.count_map_eq_count' _ _ (sub_left_injective), hodgeNumber_def]

@[simp]
theorem hodgeVector_vadd (μ : AddCircle (1 : ℚ)) : (μ +ᵥ P).hodgeVector = P.hodgeVector := by
  simp [hodgeVector_def]

end Parameters

/-! ### Cyclotomic data -/

namespace CyclotomicData

variable (D : CyclotomicData)

/-- The weight of a cyclotomic datum: the weight of its parameter pair. -/
noncomputable def weight : ℕ := D.toParameters.weight

theorem weight_def : D.weight = D.toParameters.weight := (rfl)

/-- The Hodge vector of a cyclotomic datum: the Hodge vector of its parameter pair. -/
noncomputable def hodgeVector : List ℕ := D.toParameters.hodgeVector

theorem hodgeVector_def : D.hodgeVector = D.toParameters.hodgeVector := (rfl)

end CyclotomicData

end TauCeti.Hypergeometric
