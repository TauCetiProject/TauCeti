/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Module

/-!
# Haar approximation on shifted dyadic grids of the line

A grid of the line is given by offsets `b : ℤ → ℝ`: the interval `j` of generation `k` is
`[b k + j 2⁻ᵏ, b k + (j + 1) 2⁻ᵏ)`. The grids are nested (`IsDyadicOffset b`) when every point
`b k + j 2⁻ᵏ` of generation `k` is a point of generation `k + 1`; then each interval of
generation `k` is the union of two intervals of generation `k + 1`, its halves. The cancellative
Haar projection `gridPiece b (k, j) f` of a Banach-valued `f` is `v` on the left half and `-v` on
the right half of the interval, `v` being the difference of the integrals of `f` over the halves
divided by the length.

This file proves that for `1 < p` finitely many of these projections approximate every `f` in
`Lᵖ(ℝ; E)`. On its interval the projection is the difference `A_{k+1} f - A_k f` of the averages
`A_k f` of `f` over the intervals of successive generations (`levelAvg`), so the projections on
the intervals of generations `K, …, N - 1` inside a union `U` of intervals of generation `K` sum
to `1_U (A_N f - A_K f)`. The averages are contractions of `Lᵖ` (Jensen's inequality on each
interval), `A_N g → g` for continuous `g` with compact support, and the root average `A_K g` has
`Lᵖ` norm at most `2ᴷ ‖g‖₁ |U|^(1/p)`, which tends to `0` as the intervals of generation `K` grow,
because `p > 1`.

## Main definitions

* `TauCeti.haarPiece a l f`: the cancellative Haar projection of `f` on `[a, a + l)`.
* `TauCeti.gridPiece b (k, j) f`: the cancellative Haar projection on the interval `j` of
  generation `k` of the grid with offsets `b`.
* `TauCeti.IsDyadicOffset b`: the grids with offsets `b` are nested.
* `TauCeti.gridCell b k j`, `TauCeti.gridIndex b k x`: the interval `j` of generation `k`, and the
  index of the interval of generation `k` containing `x`.
* `TauCeti.levelAvg b k f`: the average of `f` over the intervals of generation `k`.

## Main results

* `TauCeti.IsDyadicOffset.gridPiece_eq`: the cancellative projection is the difference of the
  averages over two successive generations on its interval.
* `TauCeti.IsDyadicOffset.sum_gridPiece_eq`: telescoping from a root generation to a fine one.
* `TauCeti.eLpNorm_indicator_levelAvg_le`: the averages do not increase `Lᵖ` norms.
* `TauCeti.eLpNorm_indicator_levelAvg_le_integral_norm`: the bound on the root average.
* `TauCeti.haar_approximation`: for `1 < p`, finitely many cancellative projections approximate
  every `f` in `Lᵖ(ℝ; E)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete 63,
  Springer, 2016, 4.2.11–4.2.12, pp. 287–289.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cancellative Haar projection of `f` on the interval `[a, a + l)`: the vector
`v = l⁻¹ (∫_{[a, a + l/2)} f - ∫_{[a + l/2, a + l)} f)` on the left half, `-v` on the right half,
and `0` elsewhere. -/
def haarPiece (a l : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  let mid := a + l / 2
  let v := l⁻¹ • ((∫ t in Ico a mid, f t) - ∫ t in Ico mid (a + l), f t)
  if x ∈ Ico a mid then v else if x ∈ Ico mid (a + l) then -v else 0

/-- The cancellative Haar projection on `[a, a + l)` unfolded. -/
theorem haarPiece_def (a l : ℝ) (f : ℝ → E) (x : ℝ) :
    haarPiece a l f x =
      if x ∈ Ico a (a + l / 2) then
        l⁻¹ • ((∫ t in Ico a (a + l / 2), f t) - ∫ t in Ico (a + l / 2) (a + l), f t)
      else if x ∈ Ico (a + l / 2) (a + l) then
        -(l⁻¹ • ((∫ t in Ico a (a + l / 2), f t) - ∫ t in Ico (a + l / 2) (a + l), f t))
      else 0 :=
  (rfl)

/-- The cancellative Haar projection on the interval `j` of generation `k` of the grid with
offsets `b`: the interval `[b k + j 2⁻ᵏ, b k + (j + 1) 2⁻ᵏ)`. -/
def gridPiece (b : ℤ → ℝ) (i : ℤ × ℤ) (f : ℝ → E) : ℝ → E :=
  let l := (2 : ℝ) ^ (-i.1)
  haarPiece (b i.1 + (i.2 : ℝ) * l) l f

/-- The cancellative projection on the interval `j` of generation `k` is the Haar projection on
`[b k + j 2⁻ᵏ, b k + (j + 1) 2⁻ᵏ)`. -/
theorem gridPiece_def (b : ℤ → ℝ) (i : ℤ × ℤ) (f : ℝ → E) :
    gridPiece b i f = haarPiece (b i.1 + (i.2 : ℝ) * (2 : ℝ) ^ (-i.1)) ((2 : ℝ) ^ (-i.1)) f :=
  (rfl)

/-- The offsets `b` define nested grids: each point `b k + j 2⁻ᵏ` of generation `k` is a point of
generation `k + 1`. -/
def IsDyadicOffset (b : ℤ → ℝ) : Prop :=
  ∀ k, ∃ z : ℤ, b k = b (k + 1) + (z : ℝ) * (2 : ℝ) ^ (-(k + 1))

/-- The grids with offsets `b` are nested exactly when each offset `b k` is a point of generation
`k + 1`. -/
theorem isDyadicOffset_iff (b : ℤ → ℝ) :
    IsDyadicOffset b ↔ ∀ k, ∃ z : ℤ, b k = b (k + 1) + (z : ℝ) * (2 : ℝ) ^ (-(k + 1)) :=
  Iff.rfl

/-- The interval `j` of generation `k` of the grid with offsets `b`. -/
def gridCell (b : ℤ → ℝ) (k j : ℤ) : Set ℝ :=
  Ico (b k + j * (2 : ℝ) ^ (-k)) (b k + (j + 1) * (2 : ℝ) ^ (-k))

/-- The interval `j` of generation `k` is `[b k + j 2⁻ᵏ, b k + (j + 1) 2⁻ᵏ)`. -/
theorem gridCell_def (b : ℤ → ℝ) (k j : ℤ) :
    gridCell b k j = Ico (b k + j * (2 : ℝ) ^ (-k)) (b k + (j + 1) * (2 : ℝ) ^ (-k)) :=
  (rfl)

/-- The index of the interval of generation `k` containing `x`. -/
def gridIndex (b : ℤ → ℝ) (k : ℤ) (x : ℝ) : ℤ :=
  ⌊(x - b k) * (2 : ℝ) ^ k⌋

/-- The index of the interval of generation `k` containing `x` is `⌊(x - b k) 2ᵏ⌋`. -/
theorem gridIndex_def (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    gridIndex b k x = ⌊(x - b k) * (2 : ℝ) ^ k⌋ :=
  (rfl)
/-- `x` lies in the interval `j` of generation `k` exactly when `j` is its index. -/
theorem gridIndex_eq_iff {b : ℤ → ℝ} {k j : ℤ} {x : ℝ} :
    gridIndex b k x = j ↔ x ∈ gridCell b k j := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [gridIndex_def, Int.floor_eq_iff, gridCell_def, mem_Ico, zpow_neg, ← div_eq_mul_inv,
    ← div_eq_mul_inv]
  refine and_congr ?_ ?_
  · rw [← le_sub_iff_add_le', div_le_iff₀ h2]
  · rw [← lt_div_iff₀ h2]
    constructor <;> intro h <;> linarith

/-- `x` lies in the interval of generation `k` of its index. -/
theorem mem_gridCell_gridIndex (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    x ∈ gridCell b k (gridIndex b k x) :=
  gridIndex_eq_iff.mp rfl

/-- The average of `f` over the interval of generation `k` containing `x`. -/
def levelAvg (b : ℤ → ℝ) (k : ℤ) (f : ℝ → E) (x : ℝ) : E :=
  (2 : ℝ) ^ k • ∫ t in gridCell b k (gridIndex b k x), f t

/-- The average over generation `k` at `x` is `2ᵏ` times the integral over the interval of `x`. -/
theorem levelAvg_def (b : ℤ → ℝ) (k : ℤ) (f : ℝ → E) (x : ℝ) :
    levelAvg b k f x = (2 : ℝ) ^ k • ∫ t in gridCell b k (gridIndex b k x), f t :=
  (rfl)

/-- On the interval `j` of generation `k`, the average over generation `k` is the average over that
interval. -/
theorem levelAvg_of_mem {b : ℤ → ℝ} {k j : ℤ} {f : ℝ → E} {x : ℝ} (hx : x ∈ gridCell b k j) :
    levelAvg b k f x = (2 : ℝ) ^ k • ∫ t in gridCell b k j, f t := by
  rw [levelAvg_def, gridIndex_eq_iff.mpr hx]

/-- The intervals of the grid are measurable. -/
theorem measurableSet_gridCell (b : ℤ → ℝ) (k j : ℤ) : MeasurableSet (gridCell b k j) :=
  measurableSet_Ico

/-- An interval of generation `k` has length `2⁻ᵏ`. -/
theorem volume_gridCell (b : ℤ → ℝ) (k j : ℤ) :
    volume (gridCell b k j) = ENNReal.ofReal ((2 : ℝ) ^ (-k)) := by
  rw [gridCell_def, Real.volume_Ico]
  congr 1
  ring

/-- A point of generation `k` of a nested grid is a point of every later generation. -/
theorem IsDyadicOffset.exists_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) {k k' : ℤ} (hk : k ≤ k')
    (i : ℤ) : ∃ i' : ℤ, b k + i * (2 : ℝ) ^ (-k) = b k' + i' * (2 : ℝ) ^ (-k') := by
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  induction n with
  | zero => exact ⟨i, by simp⟩
  | succ n ih =>
    obtain ⟨i', hi'⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := hb (k + n)
    refine ⟨z + 2 * i', ?_⟩
    rw [hi', hz, show (2 : ℝ) ^ (-(k + n : ℤ)) = 2 * (2 : ℝ) ^ (-(k + n + 1 : ℤ)) by
      rw [show -(k + n + 1 : ℤ) = -(k + n) + -1 by ring, zpow_add₀ two_ne_zero, zpow_neg_one]
      ring]
    push_cast
    ring_nf

/-- The two halves of the interval `j` of generation `k` are intervals of generation `k + 1`. -/
theorem IsDyadicOffset.gridCell_halves {b : ℤ → ℝ} (hb : IsDyadicOffset b) (k j : ℤ) :
    ∃ c : ℤ, gridCell b (k + 1) c =
        Ico (b k + j * (2 : ℝ) ^ (-k)) (b k + j * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) / 2) ∧
      gridCell b (k + 1) (c + 1) =
        Ico (b k + j * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) / 2)
          (b k + j * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k)) := by
  obtain ⟨z, hz⟩ := hb k
  refine ⟨z + 2 * j, ?_, ?_⟩ <;>
  · rw [gridCell_def, hz, show (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) by
      rw [show -(k + 1) = -k + -1 by ring, zpow_add₀ two_ne_zero, zpow_neg_one]; ring]
    push_cast
    congr 1 <;> ring

/-- The interval `j` of generation `k` as an interval. -/
theorem gridCell_eq_Ico (b : ℤ → ℝ) (k j : ℤ) :
    gridCell b k j =
      Ico (b k + j * (2 : ℝ) ^ (-k)) (b k + j * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k)) := by
  rw [gridCell_def]
  congr 1
  ring

/-- **The cancellative projection is a difference of successive averages** on its interval. -/
theorem IsDyadicOffset.gridPiece_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) (k j : ℤ) {f : ℝ → E}
    (hf : IntegrableOn f (gridCell b k j)) :
    gridPiece b (k, j) f =
      (gridCell b k j).indicator fun x ↦ levelAvg b (k + 1) f x - levelAvg b k f x := by
  obtain ⟨c, hL, hR⟩ := hb.gridCell_halves k j
  ext x
  simp only [gridPiece_def, haarPiece_def]
  set a := b k + j * (2 : ℝ) ^ (-k)
  set l := (2 : ℝ) ^ (-k)
  have hl : 0 < l := zpow_pos two_pos _
  have hC : gridCell b k j = Ico a (a + l / 2) ∪ Ico (a + l / 2) (a + l) := by
    rw [gridCell_eq_Ico, Ico_union_Ico_eq_Ico] <;> linarith
  have hsplit : ∫ t in gridCell b k j, f t =
      (∫ t in Ico a (a + l / 2), f t) + ∫ t in Ico (a + l / 2) (a + l), f t := by
    rw [hC] at hf ⊢
    exact setIntegral_union (Ico_disjoint_Ico_same) measurableSet_Ico
      (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)
  have hk : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ two_ne_zero]
    ring
  have hlinv : l⁻¹ = (2 : ℝ) ^ k := by simp only [l, zpow_neg, inv_inv]
  rw [hlinv]
  by_cases hxL : x ∈ Ico a (a + l / 2)
  · have hx : x ∈ gridCell b k j := by rw [hC]; exact Or.inl hxL
    simp only [hxL, ↓reduceIte]
    rw [indicator_of_mem hx, levelAvg_of_mem hx, levelAvg_of_mem (hL ▸ hxL), hL,
      hsplit, hk]
    module
  by_cases hxR : x ∈ Ico (a + l / 2) (a + l)
  · have hx : x ∈ gridCell b k j := by rw [hC]; exact Or.inr hxR
    simp only [hxL, hxR, ↓reduceIte]
    rw [indicator_of_mem hx, levelAvg_of_mem hx,
      levelAvg_of_mem (hR ▸ hxR), hR, hsplit, hk]
    module
  · have hx : x ∉ gridCell b k j := by rw [hC]; exact fun h ↦ h.elim hxL hxR
    simp only [hxL, hxR, ↓reduceIte]
    rw [indicator_of_notMem hx]

/-- The index of `x` is at least `i` exactly when `x` lies right of the grid point
`b k + i 2⁻ᵏ`. -/
theorem le_gridIndex_iff {b : ℤ → ℝ} {k i : ℤ} {x : ℝ} :
    i ≤ gridIndex b k x ↔ b k + i * (2 : ℝ) ^ (-k) ≤ x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [gridIndex_def, Int.le_floor, zpow_neg, ← div_eq_mul_inv, ← le_sub_iff_add_le',
    div_le_iff₀ h2]

/-- The index of `x` is less than `i` exactly when `x` lies left of the grid point
`b k + i 2⁻ᵏ`. -/
theorem gridIndex_lt_iff {b : ℤ → ℝ} {k i : ℤ} {x : ℝ} :
    gridIndex b k x < i ↔ x < b k + i * (2 : ℝ) ^ (-k) := by
  rw [← not_le, le_gridIndex_iff, not_le]

/-- The index of the grid point `b k + i 2⁻ᵏ` is `i`. -/
theorem gridIndex_gridPoint (b : ℤ → ℝ) (k i : ℤ) :
    gridIndex b k (b k + i * (2 : ℝ) ^ (-k)) = i :=
  le_antisymm (Int.lt_add_one_iff.mp (gridIndex_lt_iff.mpr (by
    have : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos _
    push_cast
    linarith))) (le_gridIndex_iff.mpr le_rfl)

/-- A grid point of generation `K` of a nested grid is the grid point of its own index in every
later generation. -/
theorem IsDyadicOffset.gridPoint_gridIndex {b : ℤ → ℝ} (hb : IsDyadicOffset b) {K k : ℤ}
    (hk : K ≤ k) (i : ℤ) :
    b k + (gridIndex b k (b K + i * (2 : ℝ) ^ (-K)) : ℝ) * (2 : ℝ) ^ (-k) =
      b K + i * (2 : ℝ) ^ (-K) := by
  obtain ⟨i', hi'⟩ := hb.exists_eq hk i
  rw [hi', gridIndex_gridPoint]

/-- Summing a function over the indicators of the intervals `lo ≤ j < hi` of generation `k`
gives its indicator on their union `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)`. -/
theorem sum_indicator_gridCell {M : Type*} [AddCommMonoid M] (b : ℤ → ℝ) (k lo hi : ℤ)
    (F : ℝ → M) (x : ℝ) :
    ∑ j ∈ Finset.Ico lo hi, (gridCell b k j).indicator F x =
      (Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))).indicator F x := by
  have hj (j : ℤ) (hj : j ≠ gridIndex b k x) : (gridCell b k j).indicator F x = 0 :=
    indicator_of_notMem (fun hx ↦ hj (gridIndex_eq_iff.mpr hx).symm) _
  have hU : x ∈ Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k)) ↔
      gridIndex b k x ∈ Finset.Ico lo hi := by
    rw [Finset.mem_Ico, mem_Ico, le_gridIndex_iff, gridIndex_lt_iff]
  by_cases h : gridIndex b k x ∈ Finset.Ico lo hi
  · rw [Finset.sum_eq_single_of_mem _ h fun j _ ↦ hj j,
      indicator_of_mem (mem_gridCell_gridIndex b k x), indicator_of_mem (hU.mpr h)]
  · rw [Finset.sum_eq_zero fun j hj' ↦ hj j fun e ↦ h (e ▸ hj'), indicator_of_notMem (mt hU.mp h)]

omit [NormedSpace ℝ E] in
/-- A locally integrable function is integrable on every interval of every generation. -/
theorem integrableOn_gridCell {f : ℝ → E} (hf : LocallyIntegrable f volume) (b : ℤ → ℝ)
    (k j : ℤ) : IntegrableOn f (gridCell b k j) :=
  (hf.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self

/-- **Telescoping**: the cancellative projections on the intervals of generations
`K, …, K + M - 1` inside `U = [b K + lo 2⁻ᴷ, b K + hi 2⁻ᴷ)` sum to `1_U (A_{K+M} f - A_K f)`, the
difference of the averages over generations `K + M` and `K`. -/
theorem IsDyadicOffset.sum_gridPiece_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) (K : ℤ) (M : ℕ)
    (lo hi : ℤ) {f : ℝ → E} (hf : LocallyIntegrable f volume) (x : ℝ) :
    ∑ i ∈ (Finset.range M).biUnion (fun m : ℕ ↦
        (Finset.Ico (gridIndex b (K + m) (b K + lo * (2 : ℝ) ^ (-K)))
          (gridIndex b (K + m) (b K + hi * (2 : ℝ) ^ (-K)))).image (Prod.mk (K + m))),
      gridPiece b i f x =
    (Ico (b K + lo * (2 : ℝ) ^ (-K)) (b K + hi * (2 : ℝ) ^ (-K))).indicator
      (fun y ↦ levelAvg b (K + M) f y - levelAvg b K f y) x := by
  set U := Ico (b K + lo * (2 : ℝ) ^ (-K)) (b K + hi * (2 : ℝ) ^ (-K))
  rw [Finset.sum_biUnion]
  · have hm (m : ℕ) : ∑ i ∈ (Finset.Ico (gridIndex b (K + m) (b K + lo * (2 : ℝ) ^ (-K)))
          (gridIndex b (K + m) (b K + hi * (2 : ℝ) ^ (-K)))).image (Prod.mk (K + m)),
          gridPiece b i f x =
        U.indicator (levelAvg b (K + (m + 1 : ℕ)) f) x - U.indicator (levelAvg b (K + m) f) x := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
      simp_rw [hb.gridPiece_eq _ _ (integrableOn_gridCell hf b _ _)]
      rw [sum_indicator_gridCell, hb.gridPoint_gridIndex (by omega),
        hb.gridPoint_gridIndex (by omega),
        show K + ((m + 1 : ℕ) : ℤ) = K + m + 1 by push_cast; ring]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, sub_zero]
    rw [Finset.sum_congr rfl fun m _ ↦ hm m,
      Finset.sum_range_sub (fun m : ℕ ↦ U.indicator (levelAvg b (K + m) f) x)]
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx, Nat.cast_zero, add_zero]
    · simp only [indicator_of_notMem hx, sub_zero]
  · intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_image] at hi hi'
    obtain ⟨_, _, rfl⟩ := hi
    obtain ⟨_, _, h⟩ := hi'
    exact hmm' (by have := (Prod.mk.inj h).1; omega)

/-- On a union of intervals of generation `k`, the average over generation `k` is a finite sum of
constants on the intervals. -/
theorem indicator_levelAvg_eq_sum (b : ℤ → ℝ) (k lo hi : ℤ) (h : ℝ → E) :
    (Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))).indicator (levelAvg b k h) =
      fun x ↦ ∑ j ∈ Finset.Ico lo hi,
        (gridCell b k j).indicator (fun _ ↦ (2 : ℝ) ^ k • ∫ t in gridCell b k j, h t) x := by
  funext x
  rw [← sum_indicator_gridCell]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrFun (indicator_congr fun y hy ↦ levelAvg_of_mem hy) x

/-- **Jensen's inequality on an interval**: the average `c` of `h` over an interval `C` of
generation `k` satisfies `‖c‖ᵠ |C| ≤ ∫_C ‖h‖ᵠ` for `q ≥ 1`. -/
theorem enorm_smul_integral_rpow_mul_volume_le (b : ℤ → ℝ) (k j : ℤ) (h : ℝ → E) {q : ℝ}
    (hq : 1 ≤ q) :
    ‖(2 : ℝ) ^ k • ∫ t in gridCell b k j, h t‖ₑ ^ q * volume (gridCell b k j) ≤
      ∫⁻ t in gridCell b k j, ‖h t‖ₑ ^ q := by
  set C := gridCell b k j
  set L := volume C with hLdef
  have hl : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos _
  have hL0 : L ≠ 0 := by rw [hLdef, volume_gridCell]; exact ENNReal.ofReal_pos.mpr hl |>.ne'
  have hLt : L ≠ ⊤ := by rw [hLdef, volume_gridCell]; exact ENNReal.ofReal_ne_top
  have h2 : ‖(2 : ℝ) ^ k‖ₑ = L⁻¹ := by
    rw [hLdef, volume_gridCell, Real.eNorm_eq_ofReal (zpow_pos two_pos k).le,
      ← ENNReal.ofReal_inv_of_pos hl, zpow_neg, inv_inv]
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  by_cases hI : Integrable h (volume.restrict C)
  · have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal q)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq) hI.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
        hI.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
      Measure.restrict_apply_univ, ENNReal.toReal_one] at hH
    set J := ∫⁻ t in C, ‖h t‖ₑ ^ q
    calc ‖(2 : ℝ) ^ k • ∫ t in C, h t‖ₑ ^ q * L = (L⁻¹ * ‖∫ t in C, h t‖ₑ) ^ q * L := by
          rw [eNorm_smul, h2]
      _ ≤ (L⁻¹ * (J ^ (1 / q) * L ^ (1 / 1 - 1 / q))) ^ q * L := by
          gcongr
          exact (eNorm_integral_le_lintegral_eNorm _).trans hH
      _ = J := by
          rw [← ENNReal.rpow_neg_one, ← mul_assoc, mul_comm _ (J ^ (1 / q)), mul_assoc,
            ← ENNReal.rpow_add _ _ hL0 hLt, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc]
          have e1 : 1 / q * q = 1 := by field_simp
          have e2 : (-1 + (1 / 1 - 1 / q)) * q = -1 := by field_simp; ring
          rw [e1, e2, ENNReal.rpow_one, ENNReal.rpow_neg_one, ENNReal.inv_mul_cancel hL0 hLt,
            mul_one]
  · rw [integral_undef hI, smul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hq0, zero_mul]
    exact zero_le

/-- The average over the intervals of generation `k` inside `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)` is
strongly measurable. -/
theorem stronglyMeasurable_indicator_levelAvg (b : ℤ → ℝ) (k lo hi : ℤ) (h : ℝ → E) :
    StronglyMeasurable
      ((Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))).indicator
        (levelAvg b k h)) := by
  rw [indicator_levelAvg_eq_sum]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    stronglyMeasurable_const.indicator (measurableSet_gridCell b k j)

/-- **Contractivity of the averages**: on a union of intervals of generation `k`, the average over
generation `k` does not increase the `Lᵖ` norm, `1 ≤ p < ∞`. -/
theorem eLpNorm_indicator_levelAvg_le (b : ℤ → ℝ) (k lo hi : ℤ) {h : ℝ → E}
    (hh : AEStronglyMeasurable h volume) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm ((Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))).indicator
      (levelAvg b k h)) (ENNReal.ofReal p) volume ≤ eLpNorm h (ENNReal.ofReal p) volume := by
  set U := Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hP : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP ENNReal.ofReal_ne_top
      (stronglyMeasurable_indicator_levelAvg b k lo hi h).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hP ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hp0.le]
  gcongr ?_ ^ _
  have hpt (x : ℝ) : ‖U.indicator (levelAvg b k h) x‖ₑ ^ p = ∑ j ∈ Finset.Ico lo hi,
      (gridCell b k j).indicator
        (fun _ ↦ ‖(2 : ℝ) ^ k • ∫ t in gridCell b k j, h t‖ₑ ^ p) x := by
    have e : ‖U.indicator (levelAvg b k h) x‖ₑ ^ p =
        U.indicator (fun y ↦ ‖levelAvg b k h y‖ₑ ^ p) x := by
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, eNorm_zero,
          ENNReal.zero_rpow_of_pos hp0]
    rw [e, ← sum_indicator_gridCell]
    exact Finset.sum_congr rfl fun j _ ↦
      congrFun (indicator_congr fun y hy ↦ by rw [levelAvg_of_mem hy]) x
  calc ∫⁻ x, ‖U.indicator (levelAvg b k h) x‖ₑ ^ p
      = ∑ j ∈ Finset.Ico lo hi, ‖(2 : ℝ) ^ k • ∫ t in gridCell b k j, h t‖ₑ ^ p *
          volume (gridCell b k j) := by
        simp_rw [hpt]
        rw [lintegral_finsetSum _ fun j _ ↦
          measurable_const.indicator (measurableSet_gridCell b k j)]
        simp_rw [lintegral_indicator_const (measurableSet_gridCell b k _)]
    _ ≤ ∑ j ∈ Finset.Ico lo hi, ∫⁻ t in gridCell b k j, ‖h t‖ₑ ^ p :=
        Finset.sum_le_sum fun j _ ↦ enorm_smul_integral_rpow_mul_volume_le b k j h hp
    _ = ∫⁻ x, U.indicator (fun y ↦ ‖h y‖ₑ ^ p) x := by
        simp_rw [U, ← sum_indicator_gridCell]
        rw [lintegral_finsetSum' _ fun j _ ↦
          (hh.eNorm.pow_const p).indicator (measurableSet_gridCell b k j)]
        simp_rw [lintegral_indicator (measurableSet_gridCell b k _)]
    _ ≤ ∫⁻ x, ‖h x‖ₑ ^ p := lintegral_mono fun x ↦ indicator_le_self _ _ x

/-- The real measure of an interval of generation `k` is `2⁻ᵏ`. -/
theorem measureReal_gridCell (b : ℤ → ℝ) (k j : ℤ) :
    volume.real (gridCell b k j) = (2 : ℝ) ^ (-k) := by
  rw [measureReal_def, volume_gridCell, ENNReal.toReal_ofReal (zpow_pos two_pos _).le]

/-- If `g` varies by at most `η` on the interval of generation `k` containing `x`, then `g x` is
within `η` of its average there. -/
theorem norm_sub_levelAvg_le [CompleteSpace E] {b : ℤ → ℝ} {k : ℤ} {g : ℝ → E} {x η : ℝ}
    (hg : IntegrableOn g (gridCell b k (gridIndex b k x)))
    (hη : ∀ t ∈ gridCell b k (gridIndex b k x), ‖g x - g t‖ ≤ η) :
    ‖g x - levelAvg b k g x‖ ≤ η := by
  set C := gridCell b k (gridIndex b k x)
  have hC : volume C < ⊤ := by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top
  have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  have hx : g x = (2 : ℝ) ^ k • ∫ _ in C, g x := by
    rw [setIntegral_const, measureReal_gridCell, smul_smul, h2, one_smul]
  rw [levelAvg_def, hx, ← smul_sub, ← integral_sub (integrableOn_const hC.ne) hg, norm_smul,
    Real.norm_of_nonneg (zpow_pos two_pos k).le]
  calc (2 : ℝ) ^ k * ‖∫ t in C, (g x - g t)‖ ≤ (2 : ℝ) ^ k * (η * volume.real C) := by
        gcongr
        exact norm_setIntegral_le_of_norm_le_const hC hη
    _ = η := by rw [measureReal_gridCell, mul_left_comm, h2, mul_one]

/-- **The root average bound**: on the union `U` of intervals of generation `k` inside
`[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)`, the average of an integrable `g` over generation `k` has `Lᵖ`
norm at most `2ᵏ ‖g‖₁ |U|^(1/p)`. -/
theorem eLpNorm_indicator_levelAvg_le_integral_norm (b : ℤ → ℝ) (k lo hi : ℤ) {g : ℝ → E}
    (hg : Integrable g volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm ((Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))).indicator
      (levelAvg b k g)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ k * ∫ t, ‖g t‖) *
        volume (Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))) ^ (1 / p) := by
  set U := Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))
  have hc : 0 ≤ (2 : ℝ) ^ k * ∫ t, ‖g t‖ :=
    mul_nonneg (zpow_pos two_pos k).le (integral_nonneg fun _ ↦ norm_nonneg _)
  refine (eLpNorm_mono_real (g := U.indicator fun _ ↦ (2 : ℝ) ^ k * ∫ t, ‖g t‖)
    (stronglyMeasurable_indicator_levelAvg b k lo hi g).aestronglyMeasurable fun x ↦ ?_).trans ?_
  · by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, levelAvg_def, norm_smul,
        Real.norm_of_nonneg (zpow_pos two_pos k).le]
      gcongr
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hg.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
  · rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet (by simpa using hp)
      ENNReal.ofReal_ne_top, Real.eNorm_eq_ofReal hc, ENNReal.toReal_ofReal hp.le]

/-- The average over generation `k` is additive in the function, for locally integrable functions.
-/
theorem levelAvg_sub {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    levelAvg b k (f - g) x = levelAvg b k f x - levelAvg b k g x := by
  simp only [levelAvg_def, Pi.sub_apply]
  rw [integral_sub (integrableOn_gridCell hf b _ _) (integrableOn_gridCell hg b _ _), smul_sub]

/-- **Approximation at a fine generation**: if `g` vanishes outside the union `U` of intervals of
generation `k` inside `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)` and varies by at most `η` on each interval of
generation `k`, then `g` is within `η |U|^(1/p)` of its average over generation `k` in `Lᵖ`. -/
theorem eLpNorm_sub_indicator_levelAvg_le [CompleteSpace E] (b : ℤ → ℝ) (k lo hi : ℤ) {p : ℝ}
    (hp : 1 ≤ p) {g : ℝ → E} (hg : Integrable g volume)
    (hgU : ∀ x ∉ Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k)), g x = 0)
    {η : ℝ} (hη : ∀ x, ∀ t ∈ gridCell b k (gridIndex b k x), ‖g x - g t‖ ≤ η) :
    eLpNorm (g - (Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))).indicator
      (levelAvg b k g)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal η * volume (Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))) ^
        (1 / p) := by
  set U := Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))
  have hη0 : 0 ≤ η := by simpa using hη 0 0 (mem_gridCell_gridIndex b k 0)
  refine (eLpNorm_mono_real (g := U.indicator fun _ ↦ η) (hg.aestronglyMeasurable.sub
    (stronglyMeasurable_indicator_levelAvg b k _ _ g).aestronglyMeasurable) fun x ↦ ?_).trans ?_
  · by_cases hx : x ∈ U
    · rw [Pi.sub_apply, indicator_of_mem hx, indicator_of_mem hx]
      exact norm_sub_levelAvg_le (integrableOn_gridCell hg.locallyIntegrable b _ _) (hη x)
    · rw [Pi.sub_apply, indicator_of_notMem hx, indicator_of_notMem hx, hgU x hx, sub_zero,
        norm_zero]
  · rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet
      (by simpa using zero_lt_one.trans_le hp) ENNReal.ofReal_ne_top, Real.eNorm_eq_ofReal hη0,
      ENNReal.toReal_ofReal (zero_le_one.trans hp)]

/-- **The approximation estimate**: for `g` vanishing outside `U = [b K + lo 2⁻ᴷ, b K + hi 2⁻ᴷ)`
and varying by at most `η` on each interval of generation `N ≥ K`, the cancellative projections of
`f` on the intervals of generations `K, …, N - 1` inside `U` approximate `f` within
`3 ‖f - g‖ₚ + η |U|^(1/p) + 2ᴷ ‖g‖₁ |U|^(1/p)`. -/
theorem IsDyadicOffset.eLpNorm_sub_sum_gridPiece_le [CompleteSpace E] {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) {K N : ℤ} (hKN : K ≤ N) (lo hi : ℤ) {p : ℝ} (hp : 1 ≤ p) {f g : ℝ → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : Integrable g volume)
    (hgU : ∀ x ∉ Ico (b K + lo * (2 : ℝ) ^ (-K)) (b K + hi * (2 : ℝ) ^ (-K)), g x = 0)
    {η : ℝ} (hη : ∀ x, ∀ t ∈ gridCell b N (gridIndex b N x), ‖g x - g t‖ ≤ η) :
    eLpNorm (fun x ↦ f x - ∑ i ∈ (Finset.range (N - K).toNat).biUnion (fun m : ℕ ↦
        (Finset.Ico (gridIndex b (K + m) (b K + lo * (2 : ℝ) ^ (-K)))
          (gridIndex b (K + m) (b K + hi * (2 : ℝ) ^ (-K)))).image (Prod.mk (K + m))),
        gridPiece b i f x) (ENNReal.ofReal p) volume ≤
      3 * eLpNorm (f - g) (ENNReal.ofReal p) volume +
        ENNReal.ofReal η *
          volume (Ico (b K + lo * (2 : ℝ) ^ (-K)) (b K + hi * (2 : ℝ) ^ (-K))) ^ (1 / p) +
        ENNReal.ofReal ((2 : ℝ) ^ K * ∫ t, ‖g t‖) *
          volume (Ico (b K + lo * (2 : ℝ) ^ (-K)) (b K + hi * (2 : ℝ) ^ (-K))) ^ (1 / p) := by
  set U := Ico (b K + lo * (2 : ℝ) ^ (-K)) (b K + hi * (2 : ℝ) ^ (-K))
  set P := ENNReal.ofReal p
  have hP : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hfl := hf.locallyIntegrable hP
  have hgl := hg.locallyIntegrable
  have hN : K + ((N - K).toNat : ℤ) = N := by omega
  -- `U` as a union of intervals of generation `N`
  have hUN : U = Ico (b N + (gridIndex b N (b K + lo * (2 : ℝ) ^ (-K)) : ℝ) * (2 : ℝ) ^ (-N))
      (b N + (gridIndex b N (b K + hi * (2 : ℝ) ^ (-K)) : ℝ) * (2 : ℝ) ^ (-N)) := by
    rw [hb.gridPoint_gridIndex hKN, hb.gridPoint_gridIndex hKN]
  have hsplit : (fun x ↦ f x - ∑ i ∈ (Finset.range (N - K).toNat).biUnion (fun m : ℕ ↦
        (Finset.Ico (gridIndex b (K + m) (b K + lo * (2 : ℝ) ^ (-K)))
          (gridIndex b (K + m) (b K + hi * (2 : ℝ) ^ (-K)))).image (Prod.mk (K + m))),
        gridPiece b i f x) =
      (f - g) + (g - U.indicator (levelAvg b N g)) + (-U.indicator (levelAvg b N (f - g))) +
        U.indicator (levelAvg b K (f - g)) + U.indicator (levelAvg b K g) := by
    funext x
    rw [hb.sum_gridPiece_eq K _ lo hi hfl x, hN]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx,
        indicator_of_mem hx, levelAvg_sub hfl hgl, levelAvg_sub hfl hgl]
      abel
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx,
        indicator_of_notMem hx, indicator_of_notMem hx, hgU x hx]
      abel
  have hfg : AEStronglyMeasurable (f - g) volume :=
    hf.aestronglyMeasurable.sub hg.aestronglyMeasurable
  have e3 : eLpNorm (U.indicator (levelAvg b N (f - g))) P volume ≤ eLpNorm (f - g) P volume := by
    rw [hUN]; exact eLpNorm_indicator_levelAvg_le b N _ _ hfg hp
  have e4 : eLpNorm (U.indicator (levelAvg b K (f - g))) P volume ≤ eLpNorm (f - g) P volume :=
    eLpNorm_indicator_levelAvg_le b K _ _ hfg hp
  have e5 := eLpNorm_indicator_levelAvg_le_integral_norm b K lo hi hg
    (zero_lt_one.trans_le hp)
  have e2 : eLpNorm (g - U.indicator (levelAvg b N g)) P volume ≤
      ENNReal.ofReal η * volume U ^ (1 / p) := by
    rw [hUN] at hgU ⊢
    exact eLpNorm_sub_indicator_levelAvg_le b N _ _ hp hg hgU hη
  rw [hsplit]
  set E := eLpNorm (f - g) P volume
  calc _ ≤ eLpNorm ((f - g) + (g - U.indicator (levelAvg b N g)) +
          (-U.indicator (levelAvg b N (f - g))) + U.indicator (levelAvg b K (f - g))) P volume +
        eLpNorm (U.indicator (levelAvg b K g)) P volume := eLpNorm_add_le hP
    _ ≤ E + ENNReal.ofReal η * volume U ^ (1 / p) + E + E +
        ENNReal.ofReal ((2 : ℝ) ^ K * ∫ t, ‖g t‖) * volume U ^ (1 / p) := by
      gcongr
      refine (eLpNorm_add_le hP).trans (add_le_add ?_ e4)
      refine (eLpNorm_add_le hP).trans (add_le_add ?_ ((eLpNorm_neg _ _ _).trans_le e3))
      exact (eLpNorm_add_le hP).trans (add_le_add le_rfl e2)
    _ = _ := by ring

/-- Two points of the same interval of generation `k` are at distance less than `2⁻ᵏ`. -/
theorem dist_lt_of_mem_gridCell {b : ℤ → ℝ} {k j : ℤ} {x t : ℝ} (hx : x ∈ gridCell b k j)
    (ht : t ∈ gridCell b k j) : dist x t < (2 : ℝ) ^ (-k) := by
  rw [gridCell_eq_Ico] at hx ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]

/-- If `2R ≤ 2⁻ᴷ`, the two intervals of generation `K` starting with the one containing `-R` cover
`[-R, R]`. -/
theorem mem_Ico_gridIndex_neg {b : ℤ → ℝ} {K : ℤ} {R x : ℝ} (hR : 2 * R ≤ (2 : ℝ) ^ (-K))
    (hx : |x| ≤ R) :
    x ∈ Ico (b K + (gridIndex b K (-R) : ℝ) * (2 : ℝ) ^ (-K))
      (b K + ((gridIndex b K (-R) + 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-K)) := by
  have h := mem_gridCell_gridIndex b K (-R)
  rw [gridCell_eq_Ico] at h
  rw [abs_le] at hx
  push_cast
  constructor <;> nlinarith [h.1, h.2]

/-- The union of the intervals `lo ≤ j < hi` of generation `k` has length `(hi - lo) 2⁻ᵏ`. -/
theorem volume_Ico_gridPoint (b : ℤ → ℝ) (k lo hi : ℤ) :
    volume (Ico (b k + lo * (2 : ℝ) ^ (-k)) (b k + hi * (2 : ℝ) ^ (-k))) =
      ENNReal.ofReal ((hi - lo) * (2 : ℝ) ^ (-k)) := by
  rw [Real.volume_Ico]
  congr 1
  ring

omit [NormedSpace ℝ E] in
/-- If `g` changes by less than `η` between points at distance less than `ρ` and `2⁻ᵏ ≤ ρ`, then
`g` varies by at most `η` on each interval of generation `k`. -/
theorem norm_sub_le_of_mem_gridCell {g : ℝ → E} {ρ η : ℝ}
    (hg : ∀ ⦃x t : ℝ⦄, dist x t < ρ → dist (g x) (g t) < η) (b : ℤ → ℝ) {k : ℤ}
    (hk : (2 : ℝ) ^ (-k) ≤ ρ) (x : ℝ) : ∀ t ∈ gridCell b k (gridIndex b k x), ‖g x - g t‖ ≤ η :=
  fun t ht ↦ (dist_eq_norm (g x) (g t) ▸ hg ((dist_lt_of_mem_gridCell
    (mem_gridCell_gridIndex b k x) ht).trans_le hk)).le

/-- **Haar approximation on a dyadic grid of the line**: for `1 < p` and `f` in `Lᵖ(ℝ; E)`,
finitely many cancellative Haar projections of `f` on the nested grid with offsets `b`
approximate `f` in `Lᵖ` within any `ε > 0`. -/
theorem haar_approximation [CompleteSpace E] (b : ℤ → ℝ) (hb : IsDyadicOffset b) {p : ℝ}
    (hp : 1 < p) (f : ℝ → E) (hf : MemLp f (ENNReal.ofReal p) volume) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ s : Finset (ℤ × ℤ),
      eLpNorm (fun x => f x - ∑ i ∈ s, gridPiece b i f x) (ENNReal.ofReal p) volume < ε := by
  set δ : ℝ := (ε : ℝ) / 6 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hgc, hfg, hgcont, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hδ).ne'
  have hgi : Integrable g volume := hgcont.integrable_of_hasCompactSupport hgc
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  set G := ∫ t, ‖g t‖
  set c : ℝ := (2 : ℝ) ^ (1 / p - 1)
  have hc0 : 0 ≤ c := (Real.rpow_pos_of_pos two_pos _).le
  have hc1 : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (by rw [sub_neg, div_lt_one (zero_lt_one.trans hp)]; exact hp)
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
    (2 * |R|) |>.and ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul
      (G * (2 : ℝ) ^ (1 / p)) |>.eventually (gt_mem_nhds (by rw [mul_zero]; exact hδ)))).exists
  have hK : (2 : ℝ) ^ (-(-(n : ℤ))) = 2 ^ n := by rw [neg_neg, zpow_natCast]
  set lo := gridIndex b (-(n : ℤ)) (-|R|)
  have hgU : ∀ x ∉ Ico (b (-(n : ℤ)) + lo * (2 : ℝ) ^ (-(-(n : ℤ))))
      (b (-(n : ℤ)) + ((lo + 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(-(n : ℤ)))), g x = 0 := fun x hx ↦ by
    by_contra h0
    have := hR (subset_tsupport g h0)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact hx (mem_Ico_gridIndex_neg (by rw [hK]; exact hn1) (this.trans (le_abs_self R)))
  have hP : 0 < (2 * (2 : ℝ) ^ n) ^ (1 / p) := by positivity
  obtain ⟨ρ, hρ, hρg⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hgcont) _ (div_pos hδ hP)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 2 : ℝ) < 1)
  have hη := norm_sub_le_of_mem_gridCell hρg b (k := m)
    (by rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]; exact hm.le)
  refine ⟨_, (hb.eLpNorm_sub_sum_gridPiece_le (by omega) lo (lo + 2) hp.le hf hgi hgU
    hη).trans_lt ?_⟩
  have hroot : (2 : ℝ) ^ (-(n : ℤ)) * G * (2 * 2 ^ n) ^ (1 / p) < δ := by
    refine lt_of_eq_of_lt ?_ hn2
    rw [Real.mul_rpow (by norm_num) (by positivity), zpow_neg, zpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num), mul_comm G, mul_assoc, mul_left_comm,
      ← mul_assoc, ← Real.rpow_add two_pos]
    ring_nf
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
    ring
  rw [volume_Ico_gridPoint, hK, show ((lo + 2 : ℤ) - lo : ℝ) = 2 by push_cast; ring,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul
    (by positivity), div_mul_cancel₀ _ hP.ne', ← ENNReal.ofReal_mul (by positivity)]
  calc 3 * eLpNorm (f - g) (ENNReal.ofReal p) volume + ENNReal.ofReal δ +
        ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)) * G * (2 * 2 ^ n) ^ (1 / p))
      ≤ 3 * ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (5 * δ) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; ring
    _ < ε := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        linarith [NNReal.coe_pos.mpr hε, hδdef]

end TauCeti
