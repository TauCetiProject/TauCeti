/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Discrepancy
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Nets
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Algebra.Order.Floor.Digits
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# The star discrepancy of nets

A `(t, m, s)`-net in base `b` has star discrepancy `O((log n)^{s-1} / n)` in its number
`n = b ^ m` of points:

  `D*(P) ≤ (m + 1)^{s-1} b^{t+s-1} / b^m`.

This is the classical reason nets are low-discrepancy point sets, and with the Koksma–Hlawka
inequality it gives the error rate `O((log n)^{s-1} / n)` of quasi-Monte Carlo rules on nets.

The proof splits the anchored box `[0, x]` along the base-`b` digits of its corner `x`. By
`TauCeti.IsNet.mono` the net counts every elementary box of volume at least `b^{t-m}` exactly. In
coordinate `j` a point `y ≤ x` of `[0, 1)^s` agrees with `x` in its first `hⱼ` base-`b` digits and,
unless it agrees in the first `m - t`, has a smaller digit at place `hⱼ + 1`. The points with
`∑ⱼ (hⱼ + 1) ≤ m - t` fill a disjoint union of elementary boxes of volume at least `b^{t-m}`, on
which the count is exact. Every other point agrees with `x` in `eⱼ ≤ hⱼ` digits for some depths
`e` with `∑ⱼ eⱼ = m - t + 1 - s`, so it lies in one of the at most `(m + 1)^{s-1}` elementary boxes
of volume `b^{t+s-1-m}` that contain the corner (the top box in a coordinate with `xⱼ = 1`).
These bound both the count and the volume of the remainder.

## Main results

* `TauCeti.IsNet.starDiscrepancy_le`: `D*(P) ≤ (m + 1)^{s-1} b^{t+s-1} / b^m` for every
  `(t, m, s)`-net `P` in a base `b ≥ 1`.
* `TauCeti.starDiscrepancy_net_le`: for `b ≥ 2` there is `C` with
  `D*(P) ≤ C (log n)^{s-1} / n`, `n = b ^ m`, for every `(t, m, s)`-net in base `b` with `m ≥ 1`.

## References

* J. Dick, F. Y. Kuo, I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Definition 2.11 and §2.3.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional
  Conference Series in Applied Mathematics 63, SIAM, 1992, §4.1.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

open NumericalAnalysis

variable {b t m s : ℕ}

/-! ### Elementary boxes and the points they contain -/

/-- The elementary box `∏ⱼ [aⱼ b^{-dⱼ}, (aⱼ + 1) b^{-dⱼ})` with depths `d` and indices `a`. -/
private def box (b : ℕ) (d a : Fin s → ℕ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun j ↦ Ico ((a j : ℝ) / (b : ℝ) ^ d j) (((a j : ℝ) + 1) / (b : ℝ) ^ d j)

private theorem mem_box_iff (hb : 0 < b) {d a : Fin s → ℕ} {y : Fin s → ℝ} :
    y ∈ box b d a ↔ ∀ j, 0 ≤ y j ∧ ⌊(b : ℝ) ^ d j * y j⌋₊ = a j := by
  refine Set.mem_univ_pi.trans (forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · have hy : 0 ≤ y j := le_trans (by positivity) h.1
    exact ⟨hy, (floor_pow_mul_eq_iff_mem_Ico hy hb.ne' _ _).2 h⟩
  · exact (floor_pow_mul_eq_iff_mem_Ico h.1 hb.ne' _ _).1 h.2

private theorem measurableSet_box (b : ℕ) (d a : Fin s → ℕ) : MeasurableSet (box b d a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private theorem volume_box_ne_top (b : ℕ) (d a : Fin s → ℕ) : volume (box b d a) ≠ ∞ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- An elementary box with depths `d` has volume `b^{-∑ⱼ dⱼ}`. -/
private theorem volume_real_box (hb : 0 < b) (d a : Fin s → ℕ) :
    volume.real (box b d a) = ((b : ℝ) ^ ∑ j, d j)⁻¹ := by
  have hB (j : Fin s) : (0 : ℝ) < (b : ℝ) ^ d j := by positivity
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal fun j ↦
    div_le_div_of_nonneg_right (by linarith) (hB j).le, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← sub_div, add_sub_cancel_left, one_div]

open Classical in
/-- The number of indices `i` with `P i ∈ S`. -/
private def count {n : ℕ} (P : Fin n → Fin s → ℝ) (S : Set (Fin s → ℝ)) : ℕ :=
  (Finset.univ.filter fun i ↦ P i ∈ S).card

private theorem count_biUnion {n : ℕ} (P : Fin n → Fin s → ℝ) {ι : Type*} {I : Finset ι}
    {S : ι → Set (Fin s → ℝ)} (hS : (I : Set ι).PairwiseDisjoint S) :
    count P (⋃ p ∈ I, S p) = ∑ p ∈ I, count P (S p) := by
  classical
  simp only [count, mem_iUnion, exists_prop]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp
  · intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    exact fun i _ hip hiq ↦ Set.disjoint_left.1 (hS hp hq hpq) hip hiq

private theorem count_le_sum {n : ℕ} (P : Fin n → Fin s → ℝ) {ι : Type*} (I : Finset ι)
    (S : ι → Set (Fin s → ℝ)) {R : Set (Fin s → ℝ)} (hR : R ⊆ ⋃ p ∈ I, S p) :
    count P R ≤ ∑ p ∈ I, count P (S p) := by
  classical
  refine le_trans ?_ (Finset.card_biUnion_le (s := I)
    (t := fun p ↦ Finset.univ.filter fun i ↦ P i ∈ S p))
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨p, hp, hip⟩ := mem_iUnion₂.1 (hR (Finset.mem_filter.1 hi).2)
  exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨Finset.mem_univ _, hip⟩⟩

private theorem count_inter_add_sdiff {n : ℕ} (P : Fin n → Fin s → ℝ) (U A : Set (Fin s → ℝ)) :
    count P (U ∩ A) + count P (U \ A) = count P U := by
  classical
  simp only [count]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i ↦ P i ∈ U)
    (fun i ↦ P i ∈ A), Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext i <;> simp

/-- A `(t, m, s)`-net counts every elementary box of volume at least `b^{t-m}` exactly:
the box holds `b ^ m` times its volume of the points. -/
private theorem count_box {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b) (hP : IsNet b t m s P)
    {d a : Fin s → ℕ} (hd : ∑ j, d j ≤ m - t) (ha : ∀ j, a j < b ^ d j) :
    (count P (box b d a) : ℝ) = (b : ℝ) ^ m * volume.real (box b d a) := by
  have htm := (isNet_iff.1 hP).1
  have hnet := (isNet_iff.1 (hP.mono hb (u := m - ∑ j, d j) (by omega) (Nat.sub_le _ _))).2.2 d
    (by omega) a ha
  rw [volume_real_box hb, ← pow_sub₀ _ (by positivity) (by omega)]
  simp only [count, box, Set.mem_univ_pi]
  convert congrArg (fun k : ℕ ↦ (k : ℝ)) hnet using 2
  exact (Nat.cast_pow _ _).symm

private theorem card_filter_mem_eq_count {n : ℕ} (P : Fin n → Fin s → ℝ) (S : Set (Fin s → ℝ))
    [DecidablePred fun i ↦ P i ∈ S] : (Finset.univ.filter fun i ↦ P i ∈ S).card = count P S := by
  simp only [count]
  congr 1
  ext i
  simp

private theorem count_congr {n : ℕ} (P : Fin n → Fin s → ℝ) {S T : Set (Fin s → ℝ)}
    (h : ∀ i, P i ∈ S ↔ P i ∈ T) : count P S = count P T := by
  simp only [count]
  congr 1
  ext i
  simp [h]

/-! ### Comparing the digits of a point with those of a corner

For a corner coordinate `z ∈ [0, 1]`, `TauCeti.unitInterval.cellIdx (b ^ l) z` is the index of
the base-`b` interval of length `b^{-l}` containing `z`, the top one when `z = 1`. A point
`0 ≤ y ≤ z` with `y < 1` has `⌊b^l y⌋₊ ≤ cellIdx (b ^ l) z` at every level `l`. -/

section Digits


private theorem floor_pow_mul_le_cellIdx {y : ℝ} {z : _root_.unitInterval} (hb : 0 < b)
    (hy : 0 ≤ y) (hyz : y ≤ z) (hy1 : y < 1) (l : ℕ) :
    ⌊(b : ℝ) ^ l * y⌋₊ ≤ unitInterval.cellIdx (b ^ l) z := by
  have hB : (0 : ℝ) < (b : ℝ) ^ l := by positivity
  have hf : ⌊(b : ℝ) ^ l * y⌋₊ < b ^ l := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_of_lt_one_right hB hy1
  by_contra! hlt
  -- Below the top cell, `z` lies strictly left of the cell boundary that `y` has passed.
  have hz := ((unitInterval.cellIdx_eq_iff_of_succ_lt
    (i := unitInterval.cellIdx (b ^ l) z) (by omega) z).1 rfl).2
  push_cast at hz
  rw [lt_div_iff₀ hB] at hz
  have hc : (unitInterval.cellIdx (b ^ l) z : ℝ) + 1 ≤ (b : ℝ) ^ l * y :=
    le_trans (by exact_mod_cast hlt) (Nat.floor_le (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hyz hB.le]

/-- Agreement with the digits of the corner at level `l + d` gives agreement at level `l`. -/
private theorem floor_pow_mul_eq_cellIdx_of_add {y : ℝ} {z : _root_.unitInterval} (hb : 0 < b)
    {l d : ℕ}
    (h : ⌊(b : ℝ) ^ (l + d) * y⌋₊ = unitInterval.cellIdx (b ^ (l + d)) z) :
    ⌊(b : ℝ) ^ l * y⌋₊ = unitInterval.cellIdx (b ^ l) z := by
  rw [floor_pow_mul_eq_div y hb.ne' l d, h, pow_add, unitInterval.cellIdx_mul_div (pow_pos hb d)]

/-- Once a digit of `y` falls below that of the corner, it stays below at every finer level. -/
private theorem floor_pow_mul_lt_cellIdx_add {y : ℝ} {z : _root_.unitInterval} (hb : 0 < b) {l : ℕ}
    (h : ⌊(b : ℝ) ^ l * y⌋₊ < unitInterval.cellIdx (b ^ l) z) (d : ℕ) :
    ⌊(b : ℝ) ^ (l + d) * y⌋₊ < unitInterval.cellIdx (b ^ (l + d)) z := by
  by_contra! h'
  have := Nat.div_le_div_right (c := b ^ d) h'
  rw [← floor_pow_mul_eq_div y hb.ne', pow_add, unitInterval.cellIdx_mul_div (pow_pos hb d)] at this
  omega

/-- A level where `y` agrees with the corner lies strictly below a level where it falls below. -/
private theorem lt_of_floor_pow_mul_lt_of_eq {y : ℝ} {z : _root_.unitInterval} (hb : 0 < b)
    {L L' : ℕ}
    (hlt : ⌊(b : ℝ) ^ L * y⌋₊ < unitInterval.cellIdx (b ^ L) z)
    (heq : ⌊(b : ℝ) ^ L' * y⌋₊ = unitInterval.cellIdx (b ^ L') z) : L' < L := by
  by_contra! hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact hlt.ne (floor_pow_mul_eq_cellIdx_of_add hb heq)

/-- A point whose digit falls below that of the corner lies strictly below the corner. -/
private theorem lt_of_floor_pow_mul_lt_cellIdx {y : ℝ} {z : _root_.unitInterval} (hb : 0 < b)
    {l : ℕ}
    (h : ⌊(b : ℝ) ^ l * y⌋₊ < unitInterval.cellIdx (b ^ l) z) : y < z := by
  have hB : (0 : ℝ) < (b : ℝ) ^ l := by positivity
  have hz := unitInterval.cellIdx_div_le (b ^ l) z
  push_cast at hz
  rw [div_le_iff₀ hB] at hz
  have hc : (⌊(b : ℝ) ^ l * y⌋₊ : ℝ) + 1 ≤ unitInterval.cellIdx (b ^ l) z := by exact_mod_cast h
  refine lt_of_mul_lt_mul_left ?_ hB.le
  linarith [Nat.lt_floor_add_one ((b : ℝ) ^ l * y)]

/-- Every point of `[0, 1)` agrees with the corner at level `0`. -/
private theorem floor_pow_zero_mul_eq_cellIdx {y : ℝ} {z : _root_.unitInterval} (hy1 : y < 1) :
    ⌊(b : ℝ) ^ 0 * y⌋₊ = unitInterval.cellIdx (b ^ 0) z := by
  have := unitInterval.cellIdx_lt (m := b ^ 0) (by simp) z
  rw [pow_zero, one_mul, Nat.floor_eq_zero.2 hy1]
  simp only [pow_zero] at this ⊢
  omega

end Digits

/-! ### The decomposition of an anchored box -/

/-- Depth vectors `e` with `∑ⱼ eⱼ ≥ K` dominate one with `∑ⱼ eⱼ = K`. -/
private theorem exists_mem_antidiagonalTuple_le :
    ∀ {s : ℕ} (h : Fin s → ℕ) {K : ℕ}, K ≤ ∑ j, h j →
      ∃ e ∈ Finset.Nat.antidiagonalTuple s K, e ≤ h
  | 0, h, K, hK =>
    ⟨0, by simp [Finset.Nat.mem_antidiagonalTuple] at hK ⊢; omega, fun _ ↦ Nat.zero_le _⟩
  | s + 1, h, K, hK => by
    rw [Fin.sum_univ_succ] at hK
    by_cases hk : K ≤ ∑ j : Fin s, h j.succ
    · obtain ⟨e, he, hle⟩ := exists_mem_antidiagonalTuple_le (fun j ↦ h j.succ) hk
      refine ⟨Fin.cons 0 e, ?_, fun j ↦ Fin.cases (by simp) (fun j ↦ by simpa using hle j) j⟩
      simpa [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] using he
    · refine ⟨Fin.cons (K - ∑ j : Fin s, h j.succ) (fun j ↦ h j.succ), ?_,
        fun j ↦ Fin.cases (by simp; omega) (fun j ↦ by simp) j⟩
      simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      omega

/-- There are at most `(K + 1) ^ (s - 1)` depth vectors `e : Fin s → ℕ` with `∑ⱼ eⱼ = K`: all but
the first entry range over `0, …, K`, and they determine the first. -/
private theorem card_antidiagonalTuple_le (s K : ℕ) :
    (Finset.Nat.antidiagonalTuple s K).card ≤ (K + 1) ^ (s - 1) := by
  cases s with
  | zero => simpa using Finset.card_le_one_of_subsingleton _
  | succ s =>
    rw [Nat.add_sub_cancel, ← Finset.card_range (K + 1), ← Fintype.card_piFinset_const]
    refine Finset.card_le_card_of_injOn Fin.tail (fun e he ↦ ?_) fun e he e' he' hee' ↦ ?_
    · rw [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at he
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
      intro j
      rw [← he]
      exact Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j.succ)
    · rw [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at he he'
      have htail : ∑ j : Fin s, e j.succ = ∑ j : Fin s, e' j.succ :=
        congrArg (fun f : Fin s → ℕ ↦ ∑ j, f j) hee'
      rw [← Fin.cons_self_tail e, ← Fin.cons_self_tail e', hee']
      congr 1
      omega

/-- The indices `(h, c)` of the inner boxes of the decomposition of `[0, x]` at precision `k`:
coordinate `j` agrees with the corner in its first `hⱼ` base-`b` digits and has digit string `cⱼ`
of length `hⱼ + 1`, whose last digit is smaller than that of the corner. -/
private def innerIdx (b k : ℕ) (x : Fin s → _root_.unitInterval) :
    Finset ((Fin s → ℕ) × (Fin s → ℕ)) :=
  ((Fintype.piFinset fun _ ↦ Finset.range k) ×ˢ
    (Fintype.piFinset fun _ ↦ Finset.range (b ^ k))).filter fun p ↦
      ∑ j, (p.1 j + 1) ≤ k ∧ ∀ j, p.2 j / b = unitInterval.cellIdx (b ^ p.1 j) (x j) ∧
        p.2 j < unitInterval.cellIdx (b ^ (p.1 j + 1)) (x j)

/-- The inner box with index `p = (h, c)`: depths `hⱼ + 1` and indices `cⱼ`. -/
private def innerBox (b : ℕ) (p : (Fin s → ℕ) × (Fin s → ℕ)) : Set (Fin s → ℝ) :=
  box b (fun j ↦ p.1 j + 1) p.2

private theorem mem_innerIdx {k : ℕ} {x : Fin s → _root_.unitInterval}
    {p : (Fin s → ℕ) × (Fin s → ℕ)} :
    p ∈ innerIdx b k x ↔ ((∀ j, p.1 j < k) ∧ ∀ j, p.2 j < b ^ k) ∧
      ∑ j, (p.1 j + 1) ≤ k ∧ ∀ j, p.2 j / b = unitInterval.cellIdx (b ^ p.1 j) (x j) ∧
        p.2 j < unitInterval.cellIdx (b ^ (p.1 j + 1)) (x j) := by
  simp [innerIdx, Fintype.mem_piFinset]

/-- A point of an inner box agrees with the corner in the first `hⱼ` digits of each coordinate
and falls below it at digit `hⱼ + 1`. -/
private theorem digits_of_mem_innerBox (hb : 0 < b) {k : ℕ} {x : Fin s → _root_.unitInterval}
    {p : (Fin s → ℕ) × (Fin s → ℕ)} (hp : p ∈ innerIdx b k x) {y : Fin s → ℝ}
    (hy : y ∈ innerBox b p) (j : Fin s) :
    0 ≤ y j ∧ ⌊(b : ℝ) ^ p.1 j * y j⌋₊ = unitInterval.cellIdx (b ^ p.1 j) (x j) ∧
      ⌊(b : ℝ) ^ (p.1 j + 1) * y j⌋₊ < unitInterval.cellIdx (b ^ (p.1 j + 1)) (x j) := by
  obtain ⟨hy0, hyc⟩ := (mem_box_iff hb).1 hy j
  have hpj := ((mem_innerIdx.1 hp).2.2 j)
  refine ⟨hy0, ?_, hyc ▸ hpj.2⟩
  rw [floor_pow_mul_eq_div (y j) hb.ne' (p.1 j) 1, pow_one, hyc, hpj.1]

private theorem pairwiseDisjoint_innerBox (hb : 0 < b) (k : ℕ) (x : Fin s → _root_.unitInterval) :
    (innerIdx b k x : Set ((Fin s → ℕ) × (Fin s → ℕ))).PairwiseDisjoint (innerBox b) := by
  intro p hp q hq hpq
  refine Set.disjoint_left.2 fun y hyp hyq ↦ hpq ?_
  have hdp := digits_of_mem_innerBox hb hp hyp
  have hdq := digits_of_mem_innerBox hb hq hyq
  -- The depths are determined by `y`: the first level where `y` falls below the corner.
  have h1 : p.1 = q.1 := funext fun j ↦ by
    have := lt_of_floor_pow_mul_lt_of_eq hb (hdp j).2.2 (hdq j).2.1
    have := lt_of_floor_pow_mul_lt_of_eq hb (hdq j).2.2 (hdp j).2.1
    omega
  refine Prod.ext h1 (funext fun j ↦ ?_)
  rw [← ((mem_box_iff hb).1 hyp j).2, ← ((mem_box_iff hb).1 hyq j).2]
  simp only [h1]

/-- The part `[0, x] ∩ [0, 1)^s` of the anchored box that can contain points of `[0, 1)^s`. -/
private def lowerBox (x : Fin s → _root_.unitInterval) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun j ↦ Icc 0 (x j : ℝ) ∩ Iio 1

private theorem innerBox_subset_lowerBox (hb : 0 < b) {k : ℕ} {x : Fin s → _root_.unitInterval}
    {p : (Fin s → ℕ) × (Fin s → ℕ)} (hp : p ∈ innerIdx b k x) :
    innerBox b p ⊆ lowerBox x := by
  intro y hy
  refine Set.mem_univ_pi.2 fun j ↦ ?_
  have hd := digits_of_mem_innerBox hb hp hy j
  have hyx := lt_of_floor_pow_mul_lt_cellIdx hb hd.2.2
  exact ⟨⟨hd.1, hyx.le⟩, hyx.trans_le (x j).property.2⟩

/-- The corner box with depths `e`: the elementary box of volume `b^{-∑ⱼ eⱼ}` containing the
corner, or the top one in coordinates `j` with `xⱼ = 1`. -/
private def cornerBox (b : ℕ) (x : Fin s → _root_.unitInterval) (e : Fin s → ℕ) : Set (Fin s → ℝ) :=
  box b e fun j ↦ unitInterval.cellIdx (b ^ e j) (x j)

/-- Every point of `[0, x] ∩ [0, 1)^s` lies in an inner box at precision `k` or in a corner box
whose depths sum to `k + 1 - s`. -/
private theorem mem_inner_or_mem_cornerBox (hb : 0 < b) (k : ℕ) (x : Fin s → _root_.unitInterval)
    {y : Fin s → ℝ} (hy : y ∈ lowerBox x) :
    y ∈ ⋃ p ∈ innerIdx b k x, innerBox b p ∨
      ∃ e ∈ Finset.Nat.antidiagonalTuple s (k + 1 - s), y ∈ cornerBox b x e := by
  classical
  have hy' (j : Fin s) := Set.mem_univ_pi.1 hy j
  -- `h j` is the number of leading digits, up to `k`, in which `y j` agrees with the corner.
  set h : Fin s → ℕ := fun j ↦ Nat.findGreatest
    (fun l ↦ ⌊(b : ℝ) ^ l * y j⌋₊ = unitInterval.cellIdx (b ^ l) (x j)) k
  have hagree (j : Fin s) :
      ⌊(b : ℝ) ^ h j * y j⌋₊ = unitInterval.cellIdx (b ^ h j) (x j) :=
    Nat.findGreatest_spec (P := fun l ↦ ⌊(b : ℝ) ^ l * y j⌋₊ =
      unitInterval.cellIdx (b ^ l) (x j)) (Nat.zero_le k)
      (floor_pow_zero_mul_eq_cellIdx (hy' j).2)
  have hsum : ∑ j, (h j + 1) = ∑ j, h j + s := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  by_cases hs : ∑ j, (h j + 1) ≤ k
  · -- Each coordinate falls below the corner at digit `h j + 1 ≤ k`.
    left
    have hhk (j : Fin s) : h j + 1 ≤ k :=
      le_trans (Finset.single_le_sum (f := fun j ↦ h j + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)) hs
    have hlt (j : Fin s) :
        ⌊(b : ℝ) ^ (h j + 1) * y j⌋₊ < unitInterval.cellIdx (b ^ (h j + 1)) (x j) :=
      lt_of_le_of_ne (floor_pow_mul_le_cellIdx hb (hy' j).1.1 (hy' j).1.2 (hy' j).2 _)
        (Nat.findGreatest_is_greatest (P := fun l ↦ ⌊(b : ℝ) ^ l * y j⌋₊ =
          unitInterval.cellIdx (b ^ l) (x j)) (Nat.lt_succ_self _) (hhk j))
    refine mem_iUnion₂.2 ⟨(h, fun j ↦ ⌊(b : ℝ) ^ (h j + 1) * y j⌋₊), mem_innerIdx.2
      ⟨⟨fun j ↦ hhk j, fun j ↦ ?_⟩, hs, fun j ↦ ⟨?_, hlt j⟩⟩,
      (mem_box_iff hb).2 fun j ↦ ⟨(hy' j).1.1, rfl⟩⟩
    · exact (hlt j).trans_le ((unitInterval.cellIdx_lt (pow_pos hb _) _).le.trans
        (Nat.pow_le_pow_right hb (hhk j)))
    · have hdiv : ⌊(b : ℝ) ^ h j * y j⌋₊ = ⌊(b : ℝ) ^ (h j + 1) * y j⌋₊ / b := by
        simpa using floor_pow_mul_eq_div (y j) hb.ne' (h j) 1
      dsimp only
      rw [← hdiv, hagree j]
  · -- The coordinates agree with the corner in at least `k + 1 - s` digits in total.
    right
    obtain ⟨e, he, hle⟩ := exists_mem_antidiagonalTuple_le h (K := k + 1 - s) (by omega)
    refine ⟨e, he, (mem_box_iff hb).2 fun j ↦ ⟨(hy' j).1.1, ?_⟩⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle j)
    exact floor_pow_mul_eq_cellIdx_of_add hb (d := d) (hd ▸ hagree j)

private theorem volume_lowerBox (x : Fin s → _root_.unitInterval) :
    volume (lowerBox x) = ∏ j, ENNReal.ofReal (x j) := by
  rw [lowerBox, volume_pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ le_antisymm ?_ ?_
  · simpa [Real.volume_Icc] using
      measure_mono (μ := volume) (inter_subset_left (s := Icc 0 (x j : ℝ)) (t := Iio 1))
  · simpa [Real.volume_Ico] using measure_mono (μ := volume) (s := Ico 0 (x j : ℝ))
      (t := Icc 0 (x j : ℝ) ∩ Iio 1)
      fun y hy ↦ ⟨Ico_subset_Icc_self hy, hy.2.trans_le (x j).property.2⟩

private theorem volume_lowerBox_ne_top (x : Fin s → _root_.unitInterval) :
    volume (lowerBox x) ≠ ∞ := by
  rw [volume_lowerBox]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

private theorem volume_real_lowerBox (x : Fin s → _root_.unitInterval) :
    volume.real (lowerBox x) = ∏ j, (x j : ℝ) := by
  rw [measureReal_def, volume_lowerBox, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (x j).property.1

/-- The union of the inner boxes at precision `k`. -/
private def innerSet (b k : ℕ) (x : Fin s → _root_.unitInterval) : Set (Fin s → ℝ) :=
  ⋃ p ∈ innerIdx b k x, innerBox b p

private theorem measurableSet_innerSet (b k : ℕ) (x : Fin s → _root_.unitInterval) :
    MeasurableSet (innerSet b k x) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_box _ _ _

private theorem innerSet_subset_lowerBox (hb : 0 < b) (k : ℕ) (x : Fin s → _root_.unitInterval) :
    innerSet b k x ⊆ lowerBox x :=
  iUnion₂_subset fun _ hp ↦ innerBox_subset_lowerBox hb hp

/-- A `(t, m, s)`-net counts the inner boxes at precision `m - t` exactly. -/
private theorem count_innerSet {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b) (hP : IsNet b t m s P)
    (x : Fin s → _root_.unitInterval) :
    (count P (innerSet b (m - t) x) : ℝ) = (b : ℝ) ^ m * volume.real (innerSet b (m - t) x) := by
  rw [innerSet, count_biUnion P (pairwiseDisjoint_innerBox hb _ x), measureReal_biUnion_finset
    (pairwiseDisjoint_innerBox hb _ x) (fun _ _ ↦ measurableSet_box _ _ _)
    (fun _ _ ↦ volume_box_ne_top _ _ _), Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦
    count_box hb hP (by have := (mem_innerIdx.1 hp).2.1; omega) fun j ↦ ?_
  exact ((mem_innerIdx.1 hp).2.2 j).2.trans (unitInterval.cellIdx_lt (pow_pos hb _) _)

/-- Outside the inner boxes, `[0, x] ∩ [0, 1)^s` is covered by the corner boxes. -/
private theorem lowerBox_sdiff_innerSet_subset (hb : 0 < b) (k : ℕ)
    (x : Fin s → _root_.unitInterval) :
    lowerBox x \ innerSet b k x ⊆
      ⋃ e ∈ Finset.Nat.antidiagonalTuple s (k + 1 - s), cornerBox b x e := by
  intro y hy
  obtain ⟨e, he, hye⟩ := (mem_inner_or_mem_cornerBox hb k x hy.1).resolve_left hy.2
  exact mem_iUnion₂.2 ⟨e, he, hye⟩

private theorem volume_real_cornerBox (hb : 0 < b) (x : Fin s → _root_.unitInterval) {K : ℕ}
    {e : Fin s → ℕ} (he : e ∈ Finset.Nat.antidiagonalTuple s K) :
    volume.real (cornerBox b x e) = ((b : ℝ) ^ K)⁻¹ := by
  rw [cornerBox, volume_real_box hb, Finset.Nat.mem_antidiagonalTuple.1 he]

/-- A `(t, m, s)`-net counts each corner box at precision `m - t` exactly. -/
private theorem count_cornerBox {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b) (hP : IsNet b t m s P)
    (x : Fin s → _root_.unitInterval) {e : Fin s → ℕ}
    (he : e ∈ Finset.Nat.antidiagonalTuple s (m - t + 1 - s)) :
    (count P (cornerBox b x e) : ℝ) = (b : ℝ) ^ m * ((b : ℝ) ^ (m - t + 1 - s))⁻¹ := by
  -- The depths sum to `m - t + 1 - s ≤ m - t`; with `s = 0` there are no depth vectors at all.
  have hK : ∑ j, e j ≤ m - t := by
    rw [Finset.Nat.mem_antidiagonalTuple.1 he]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [Nat.sub_zero, Finset.Nat.antidiagonalTuple_zero_succ] at he
      simp at he
    · omega
  rw [← volume_real_cornerBox hb x he, cornerBox,
    count_box hb hP hK fun j ↦ unitInterval.cellIdx_lt (pow_pos hb _) _]

/-- The points of a `(t, m, s)`-net in `[0, x]` outside the inner boxes number at most
`N b^{m-K}`, where `N` is the number of corner boxes and `K = m - t + 1 - s`. -/
private theorem count_lowerBox_sdiff_le {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b)
    (hP : IsNet b t m s P) (x : Fin s → _root_.unitInterval) :
    (count P (lowerBox x \ innerSet b (m - t) x) : ℝ) ≤
      (Finset.Nat.antidiagonalTuple s (m - t + 1 - s)).card *
        ((b : ℝ) ^ m * ((b : ℝ) ^ (m - t + 1 - s))⁻¹) := by
  calc (count P (lowerBox x \ innerSet b (m - t) x) : ℝ) ≤
        ∑ e ∈ Finset.Nat.antidiagonalTuple s (m - t + 1 - s), (count P (cornerBox b x e) : ℝ) := by
        exact_mod_cast count_le_sum P _ _ (lowerBox_sdiff_innerSet_subset hb _ x)
    _ = _ := by
        rw [Finset.sum_congr rfl fun e he ↦ count_cornerBox hb hP x he, Finset.sum_const,
          nsmul_eq_mul]

/-- The part of `[0, x] ∩ [0, 1)^s` outside the inner boxes at precision `k` has volume at most
`N b^{-K}`, where `N` is the number of corner boxes and `K = k + 1 - s`. -/
private theorem volume_real_lowerBox_sdiff_le (hb : 0 < b) (k : ℕ)
    (x : Fin s → _root_.unitInterval) :
    volume.real (lowerBox x \ innerSet b k x) ≤
      (Finset.Nat.antidiagonalTuple s (k + 1 - s)).card * ((b : ℝ) ^ (k + 1 - s))⁻¹ := by
  have hfin : volume (⋃ e ∈ Finset.Nat.antidiagonalTuple s (k + 1 - s), cornerBox b x e) ≠ ∞ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun _ _ ↦ (volume_box_ne_top _ _ _).lt_top)).ne
  calc volume.real (lowerBox x \ innerSet b k x) ≤
        volume.real (⋃ e ∈ Finset.Nat.antidiagonalTuple s (k + 1 - s), cornerBox b x e) :=
        measureReal_mono (lowerBox_sdiff_innerSet_subset hb k x) hfin
    _ ≤ ∑ e ∈ Finset.Nat.antidiagonalTuple s (k + 1 - s), volume.real (cornerBox b x e) :=
        measureReal_biUnion_finset_le _ _
    _ = _ := by
        rw [Finset.sum_congr rfl fun e he ↦ volume_real_cornerBox hb x he, Finset.sum_const,
          nsmul_eq_mul]

/-- The local discrepancy of a `(t, m, s)`-net is at most the number `N` of corner boxes times
their volume `b^{-K}`, `K = m - t + 1 - s`. -/
private theorem abs_localDiscrepancy_le_of_isNet {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b)
    (hP : IsNet b t m s P) {x : Fin s → ℝ} (hx : x ∈ Icc 0 1) :
    |localDiscrepancy P x| ≤ (Finset.Nat.antidiagonalTuple s (m - t + 1 - s)).card *
      ((b : ℝ) ^ (m - t + 1 - s))⁻¹ := by
  obtain ⟨-, hP01, -⟩ := isNet_iff.1 hP
  set xI : Fin s → _root_.unitInterval := fun j ↦ ⟨x j, hx.1 j, hx.2 j⟩
  set A := innerSet b (m - t) xI
  have hB : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  -- The points of `[0, x]` are those of `[0, x] ∩ [0, 1)^s`, which has volume `∏ⱼ xⱼ`.
  have hcount : count P (Icc 0 x) = count P (lowerBox xI) := count_congr P fun i ↦ by
    simp only [lowerBox, Set.mem_univ_pi, mem_Icc, Pi.le_def, mem_inter_iff, mem_Iio, xI,
      Pi.zero_apply]
    exact ⟨fun h j ↦ ⟨⟨h.1 j, h.2 j⟩, (hP01 i j).2⟩, fun h ↦ ⟨fun j ↦ (h j).1.1, fun j ↦ (h j).1.2⟩⟩
  have hvol : volume.real (lowerBox xI) = ∏ j, x j := volume_real_lowerBox xI
  -- The exactly counted inner part `A` cancels, leaving the count and volume of the rest.
  have hsplitC := count_inter_add_sdiff P (lowerBox xI) A
  have hsplitV := measureReal_inter_add_sdiff (μ := volume) (measurableSet_innerSet b (m - t) xI)
    (volume_lowerBox_ne_top xI)
  rw [inter_eq_right.2 (innerSet_subset_lowerBox hb _ xI)] at hsplitC hsplitV
  rw [localDiscrepancy_eq_card_div_sub_prod, card_filter_mem_eq_count, hcount, ← hvol, ← hsplitC,
    ← hsplitV, Nat.cast_add, count_innerSet hb hP xI, Nat.cast_pow]
  have hΔ : ((b : ℝ) ^ m * volume.real A + count P (lowerBox xI \ A)) / (b : ℝ) ^ m -
      (volume.real A + volume.real (lowerBox xI \ A)) =
        (count P (lowerBox xI \ A) : ℝ) / (b : ℝ) ^ m - volume.real (lowerBox xI \ A) := by
    field_simp
    ring
  rw [hΔ]
  refine abs_sub_le_of_nonneg_of_le (by positivity) ?_ measureReal_nonneg
    (volume_real_lowerBox_sdiff_le hb _ xI)
  rw [div_le_iff₀ hB]
  linarith [count_lowerBox_sdiff_le hb hP xI]

/-- **Discrepancy of nets.** A `(t, m, s)`-net in a base `b ≥ 1` has star discrepancy at most
`(m + 1)^{s-1} b^{t+s-1} / b^m`. -/
theorem IsNet.starDiscrepancy_le {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b)
    (hP : IsNet b t m s P) :
    starDiscrepancy P ≤
      ENNReal.ofReal (((m : ℝ) + 1) ^ (s - 1) * (b : ℝ) ^ (t + s - 1) / (b : ℝ) ^ m) := by
  obtain ⟨htm, -, -⟩ := isNet_iff.1 hP
  refine NumericalAnalysis.starDiscrepancy_le P fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  refine (abs_localDiscrepancy_le_of_isNet hb hP hx).trans ?_
  set K := m - t + 1 - s with hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : ((Finset.Nat.antidiagonalTuple s K).card : ℝ) ≤ ((m : ℝ) + 1) ^ (s - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using (show ((Finset.Nat.antidiagonalTuple 0 K).card : ℝ) ≤ 1 by
        exact_mod_cast Finset.card_le_one_of_subsingleton _)
    · calc ((Finset.Nat.antidiagonalTuple s K).card : ℝ) ≤ (((K + 1) ^ (s - 1) : ℕ) : ℝ) := by
            exact_mod_cast card_antidiagonalTuple_le s K
        _ ≤ ((m : ℝ) + 1) ^ (s - 1) := by
            push_cast
            gcongr
            exact_mod_cast (by omega : K ≤ m)
  have hpow : ((b : ℝ) ^ K)⁻¹ ≤ (b : ℝ) ^ (t + s - 1) / (b : ℝ) ^ m := by
    have : ((b : ℝ) ^ K)⁻¹ = (b : ℝ) ^ (t + s - 1) / (b : ℝ) ^ (t + s - 1 + K) := by
      rw [pow_add]
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hb1 (by omega))
  rw [mul_div_assoc]
  exact mul_le_mul hN hpow (by positivity) (by positivity)

/-- **Discrepancy of nets**, in terms of the number `n = b ^ m` of points: for a base `b ≥ 2` and
`t, s` there is `C` such that every `(t, m, s)`-net in base `b` with `m ≥ 1` has
`D*(P) ≤ C (log n)^{s-1} / n`. -/
theorem starDiscrepancy_net_le {b : ℕ} (hb : 2 ≤ b) (t s : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ P : Fin (b ^ m) → Fin s → ℝ, IsNet b t m s P →
      starDiscrepancy P ≤ ENNReal.ofReal (C * Real.log ((b : ℝ) ^ m) ^ (s - 1) / (b : ℝ) ^ m) := by
  have hlog : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  refine ⟨(b : ℝ) ^ (t + s - 1) * (2 / Real.log b) ^ (s - 1), fun m hm P hP ↦
    (hP.starDiscrepancy_le (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hkey : (b : ℝ) ^ (t + s - 1) * (2 / Real.log b) ^ (s - 1) *
      Real.log ((b : ℝ) ^ m) ^ (s - 1) = (b : ℝ) ^ (t + s - 1) * (2 * m) ^ (s - 1) := by
    rw [Real.log_pow, mul_assoc, ← mul_pow]
    congr 2
    field_simp
  rw [hkey, mul_comm (((m : ℝ) + 1) ^ (s - 1))]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  gcongr
  linarith

end TauCeti

