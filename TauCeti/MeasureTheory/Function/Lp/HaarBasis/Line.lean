/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Module
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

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
`A_k f` of `f` over the intervals of successive generations (`dyadicGridAvg`), so the projections on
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
* `TauCeti.dyadicGridPoint b k i`, `TauCeti.dyadicGridCell b k j`, `TauCeti.dyadicGridIndex b k x`:
  the point `i` and the interval `j` of generation `k`, and the index of the interval of
  generation `k` containing `x`.
* `TauCeti.dyadicGridAvg b k f`: the average of `f` over the intervals of generation `k`.

## Main results

* `TauCeti.IsDyadicOffset.gridPiece_eq`: the cancellative projection is the difference of the
  averages over two successive generations on its interval.
* `TauCeti.IsDyadicOffset.sum_gridPiece_eq`: telescoping from a root generation to a fine one.
* `TauCeti.eLpNorm_indicator_dyadicGridAvg_le`: the averages do not increase `Lᵖ` norms.
* `TauCeti.eLpNorm_indicator_dyadicGridAvg_le_integral_norm`: the bound on the root average.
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

/-- Passing to the next generation halves the length: `2⁻ᵏ = 2 · 2⁻⁽ᵏ⁺¹⁾`. -/
private theorem two_zpow_neg_eq_two_mul (k : ℤ) :
    (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [← zpow_one_add₀ two_ne_zero]
  congr 1
  ring

/-- The point `i` of generation `k` of the grid with offsets `b`: `b k + i 2⁻ᵏ`. -/
def dyadicGridPoint (b : ℤ → ℝ) (k i : ℤ) : ℝ :=
  b k + i * (2 : ℝ) ^ (-k)

/-- The point `i` of generation `k` is `b k + i 2⁻ᵏ`. -/
theorem dyadicGridPoint_def (b : ℤ → ℝ) (k i : ℤ) :
    dyadicGridPoint b k i = b k + i * (2 : ℝ) ^ (-k) :=
  (rfl)

/-- Successive points of generation `k` are at distance `2⁻ᵏ`. -/
theorem dyadicGridPoint_add_one (b : ℤ → ℝ) (k i : ℤ) :
    dyadicGridPoint b k (i + 1) = dyadicGridPoint b k i + (2 : ℝ) ^ (-k) := by
  simp only [dyadicGridPoint_def, Int.cast_add, Int.cast_one]
  ring

/-- The interval `j` of generation `k` of the grid with offsets `b`. -/
def dyadicGridCell (b : ℤ → ℝ) (k j : ℤ) : Set ℝ :=
  Ico (dyadicGridPoint b k j) (dyadicGridPoint b k (j + 1))

/-- The interval `j` of generation `k` lies between the points `j` and `j + 1`. -/
theorem dyadicGridCell_def (b : ℤ → ℝ) (k j : ℤ) :
    dyadicGridCell b k j = Ico (dyadicGridPoint b k j) (dyadicGridPoint b k (j + 1)) :=
  (rfl)

/-- The interval `j` of generation `k` starts at the point `j` and has length `2⁻ᵏ`. -/
theorem dyadicGridCell_eq_Ico (b : ℤ → ℝ) (k j : ℤ) :
    dyadicGridCell b k j =
      Ico (dyadicGridPoint b k j) (dyadicGridPoint b k j + (2 : ℝ) ^ (-k)) := by
  rw [dyadicGridCell_def, dyadicGridPoint_add_one]

/-- The index of the interval of generation `k` containing `x`. -/
def dyadicGridIndex (b : ℤ → ℝ) (k : ℤ) (x : ℝ) : ℤ :=
  ⌊(x - b k) * (2 : ℝ) ^ k⌋

/-- The index of the interval of generation `k` containing `x` is `⌊(x - b k) 2ᵏ⌋`. -/
theorem dyadicGridIndex_def (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    dyadicGridIndex b k x = ⌊(x - b k) * (2 : ℝ) ^ k⌋ :=
  (rfl)

/-- The index of `x` is at least `i` exactly when `x` is not left of the point `i`. -/
theorem le_dyadicGridIndex_iff {b : ℤ → ℝ} {k i : ℤ} {x : ℝ} :
    i ≤ dyadicGridIndex b k x ↔ dyadicGridPoint b k i ≤ x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [dyadicGridIndex_def, dyadicGridPoint_def, Int.le_floor, zpow_neg, ← div_eq_mul_inv,
    ← le_sub_iff_add_le', div_le_iff₀ h2]

/-- The index of `x` is less than `i` exactly when `x` lies left of the point `i`. -/
theorem dyadicGridIndex_lt_iff {b : ℤ → ℝ} {k i : ℤ} {x : ℝ} :
    dyadicGridIndex b k x < i ↔ x < dyadicGridPoint b k i := by
  rw [← not_le, le_dyadicGridIndex_iff, not_le]

/-- `x` lies in the interval `j` of generation `k` exactly when `j` is its index. -/
@[simp]
theorem dyadicGridIndex_eq_iff {b : ℤ → ℝ} {k j : ℤ} {x : ℝ} :
    dyadicGridIndex b k x = j ↔ x ∈ dyadicGridCell b k j := by
  rw [dyadicGridCell_def, mem_Ico, ← le_dyadicGridIndex_iff, ← dyadicGridIndex_lt_iff]
  omega

/-- `x` lies in the interval of generation `k` of its index. -/
@[simp]
theorem mem_dyadicGridCell_dyadicGridIndex (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    x ∈ dyadicGridCell b k (dyadicGridIndex b k x) :=
  dyadicGridIndex_eq_iff.mp rfl

/-- The index of the point `i` of generation `k` is `i`. -/
@[simp]
theorem dyadicGridIndex_dyadicGridPoint (b : ℤ → ℝ) (k i : ℤ) :
    dyadicGridIndex b k (dyadicGridPoint b k i) = i := by
  rw [dyadicGridIndex_eq_iff, dyadicGridCell_eq_Ico]
  exact left_mem_Ico.mpr (lt_add_of_pos_right _ (zpow_pos two_pos _))

/-- The intervals of the grid are measurable. -/
@[simp, measurability]
theorem measurableSet_dyadicGridCell (b : ℤ → ℝ) (k j : ℤ) :
    MeasurableSet (dyadicGridCell b k j) :=
  measurableSet_Ico

/-- The union of the intervals `lo ≤ j < hi` of generation `k` has length `(hi - lo) 2⁻ᵏ`. -/
theorem volume_Ico_dyadicGridPoint (b : ℤ → ℝ) (k lo hi : ℤ) :
    volume (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)) =
      ENNReal.ofReal ((hi - lo) * (2 : ℝ) ^ (-k)) := by
  rw [Real.volume_Ico, dyadicGridPoint_def, dyadicGridPoint_def]
  congr 1
  ring

/-- An interval of generation `k` has length `2⁻ᵏ`. -/
@[simp]
theorem volume_dyadicGridCell (b : ℤ → ℝ) (k j : ℤ) :
    volume (dyadicGridCell b k j) = ENNReal.ofReal ((2 : ℝ) ^ (-k)) := by
  rw [dyadicGridCell_eq_Ico, Real.volume_Ico, add_sub_cancel_left]

/-- The real measure of an interval of generation `k` is `2⁻ᵏ`. -/
@[simp]
theorem measureReal_dyadicGridCell (b : ℤ → ℝ) (k j : ℤ) :
    volume.real (dyadicGridCell b k j) = (2 : ℝ) ^ (-k) := by
  rw [measureReal_def, volume_dyadicGridCell, ENNReal.toReal_ofReal (zpow_pos two_pos _).le]

/-- The average of `f` over the interval `j` of generation `k` is `2ᵏ` times its integral. -/
theorem setAverage_dyadicGridCell (b : ℤ → ℝ) (k j : ℤ) (f : ℝ → E) :
    ⨍ t in dyadicGridCell b k j, f t = (2 : ℝ) ^ k • ∫ t in dyadicGridCell b k j, f t := by
  rw [setAverage_eq, measureReal_dyadicGridCell, zpow_neg, inv_inv]

/-- The average of `f` over the interval of generation `k` containing `x`. -/
def dyadicGridAvg (b : ℤ → ℝ) (k : ℤ) (f : ℝ → E) (x : ℝ) : E :=
  ⨍ t in dyadicGridCell b k (dyadicGridIndex b k x), f t

/-- The average over generation `k` at `x` is the average over the interval of `x`. -/
theorem dyadicGridAvg_def (b : ℤ → ℝ) (k : ℤ) (f : ℝ → E) (x : ℝ) :
    dyadicGridAvg b k f x = ⨍ t in dyadicGridCell b k (dyadicGridIndex b k x), f t :=
  (rfl)

/-- On the interval `j` of generation `k`, the average over generation `k` is the average over that
interval. -/
theorem dyadicGridAvg_of_mem {b : ℤ → ℝ} {k j : ℤ} {f : ℝ → E} {x : ℝ}
    (hx : x ∈ dyadicGridCell b k j) :
    dyadicGridAvg b k f x = ⨍ t in dyadicGridCell b k j, f t := by
  rw [dyadicGridAvg_def, dyadicGridIndex_eq_iff.mpr hx]

/-- A point of generation `k` of a nested grid is a point of every later generation. -/
theorem IsDyadicOffset.exists_dyadicGridPoint_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) {k k' : ℤ}
    (hk : k ≤ k') (i : ℤ) : ∃ i' : ℤ, dyadicGridPoint b k i = dyadicGridPoint b k' i' := by
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  induction n with
  | zero => exact ⟨i, by simp⟩
  | succ n ih =>
    obtain ⟨i', hi'⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := hb (k + n)
    refine ⟨z + 2 * i', ?_⟩
    rw [hi', dyadicGridPoint_def, dyadicGridPoint_def, hz, two_zpow_neg_eq_two_mul (k + n)]
    push_cast
    ring_nf

/-- The two halves of the interval `j` of generation `k` are intervals of generation `k + 1`. -/
theorem IsDyadicOffset.dyadicGridCell_halves {b : ℤ → ℝ} (hb : IsDyadicOffset b) (k j : ℤ) :
    ∃ c : ℤ, dyadicGridCell b (k + 1) c =
        Ico (dyadicGridPoint b k j) (dyadicGridPoint b k j + (2 : ℝ) ^ (-k) / 2) ∧
      dyadicGridCell b (k + 1) (c + 1) =
        Ico (dyadicGridPoint b k j + (2 : ℝ) ^ (-k) / 2)
          (dyadicGridPoint b k j + (2 : ℝ) ^ (-k)) := by
  obtain ⟨z, hz⟩ := hb k
  refine ⟨z + 2 * j, ?_, ?_⟩ <;>
  · rw [dyadicGridCell_eq_Ico, dyadicGridPoint_def, dyadicGridPoint_def, hz,
      two_zpow_neg_eq_two_mul k]
    push_cast
    congr 1 <;> ring

/-- **The cancellative projection is a difference of successive averages** on its interval. -/
theorem IsDyadicOffset.gridPiece_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) (k j : ℤ) {f : ℝ → E}
    (hf : IntegrableOn f (dyadicGridCell b k j)) :
    gridPiece b (k, j) f =
      (dyadicGridCell b k j).indicator (dyadicGridAvg b (k + 1) f - dyadicGridAvg b k f) := by
  obtain ⟨c, hL, hR⟩ := hb.dyadicGridCell_halves k j
  ext x
  simp only [gridPiece_def, ← dyadicGridPoint_def, haarPiece_def]
  set a := dyadicGridPoint b k j
  set l := (2 : ℝ) ^ (-k)
  have hl : 0 < l := zpow_pos two_pos _
  have hC : dyadicGridCell b k j = Ico a (a + l / 2) ∪ Ico (a + l / 2) (a + l) := by
    rw [dyadicGridCell_eq_Ico, Ico_union_Ico_eq_Ico] <;> linarith
  have hsplit : ∫ t in dyadicGridCell b k j, f t =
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
  · have hx : x ∈ dyadicGridCell b k j := by rw [hC]; exact Or.inl hxL
    simp only [hxL, ↓reduceIte]
    rw [indicator_of_mem hx, Pi.sub_apply, dyadicGridAvg_of_mem hx,
      dyadicGridAvg_of_mem (hL ▸ hxL), setAverage_dyadicGridCell, setAverage_dyadicGridCell, hL,
      hsplit, hk]
    module
  by_cases hxR : x ∈ Ico (a + l / 2) (a + l)
  · have hx : x ∈ dyadicGridCell b k j := by rw [hC]; exact Or.inr hxR
    simp only [hxL, hxR, ↓reduceIte]
    rw [indicator_of_mem hx, Pi.sub_apply, dyadicGridAvg_of_mem hx,
      dyadicGridAvg_of_mem (hR ▸ hxR), setAverage_dyadicGridCell, setAverage_dyadicGridCell, hR,
      hsplit, hk]
    module
  · have hx : x ∉ dyadicGridCell b k j := by rw [hC]; exact fun h ↦ h.elim hxL hxR
    simp only [hxL, hxR, ↓reduceIte]
    rw [indicator_of_notMem hx]

/-- A point of generation `K` of a nested grid is the point of its own index in every later
generation. -/
theorem IsDyadicOffset.dyadicGridPoint_dyadicGridIndex {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    {K k : ℤ} (hk : K ≤ k) (i : ℤ) :
    dyadicGridPoint b k (dyadicGridIndex b k (dyadicGridPoint b K i)) = dyadicGridPoint b K i := by
  obtain ⟨i', hi'⟩ := hb.exists_dyadicGridPoint_eq hk i
  rw [hi', dyadicGridIndex_dyadicGridPoint]

/-- Summing a function over the indicators of the intervals `lo ≤ j < hi` of generation `k`
gives its indicator on their union `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)`. -/
theorem sum_indicator_dyadicGridCell {M : Type*} [AddCommMonoid M] (b : ℤ → ℝ) (k lo hi : ℤ)
    (F : ℝ → M) (x : ℝ) :
    ∑ j ∈ Finset.Ico lo hi, (dyadicGridCell b k j).indicator F x =
      (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator F x := by
  have hj (j : ℤ) (hj : j ≠ dyadicGridIndex b k x) : (dyadicGridCell b k j).indicator F x = 0 :=
    indicator_of_notMem (fun hx ↦ hj (dyadicGridIndex_eq_iff.mpr hx).symm) _
  have hU : x ∈ Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi) ↔
      dyadicGridIndex b k x ∈ Finset.Ico lo hi := by
    rw [Finset.mem_Ico, mem_Ico, le_dyadicGridIndex_iff, dyadicGridIndex_lt_iff]
  by_cases h : dyadicGridIndex b k x ∈ Finset.Ico lo hi
  · rw [Finset.sum_eq_single_of_mem _ h fun j _ ↦ hj j,
      indicator_of_mem (mem_dyadicGridCell_dyadicGridIndex b k x), indicator_of_mem (hU.mpr h)]
  · rw [Finset.sum_eq_zero fun j hj' ↦ hj j fun e ↦ h (e ▸ hj'), indicator_of_notMem (mt hU.mp h)]

omit [NormedSpace ℝ E] in
/-- A locally integrable function is integrable on every interval of every generation. -/
theorem integrableOn_dyadicGridCell {f : ℝ → E} (hf : LocallyIntegrable f volume) (b : ℤ → ℝ)
    (k j : ℤ) : IntegrableOn f (dyadicGridCell b k j) :=
  (hf.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self

/-- **Telescoping**: the cancellative projections on the intervals of generations
`K, …, K + M - 1` inside `U = [b K + lo 2⁻ᴷ, b K + hi 2⁻ᴷ)` sum to `1_U (A_{K+M} f - A_K f)`, the
difference of the averages over generations `K + M` and `K`. -/
theorem IsDyadicOffset.sum_gridPiece_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) (K : ℤ) (M : ℕ)
    (lo hi : ℤ) {f : ℝ → E} (hf : LocallyIntegrable f volume) (x : ℝ) :
    ∑ i ∈ (Finset.range M).biUnion (fun m : ℕ ↦
        (Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
          (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi))).image (Prod.mk (K + m))),
      gridPiece b i f x =
    (Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)).indicator
      (dyadicGridAvg b (K + M) f - dyadicGridAvg b K f) x := by
  set U := Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)
  rw [Finset.sum_biUnion]
  · have hm (m : ℕ) : ∑ i ∈ (Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
          (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi))).image (Prod.mk (K + m)),
          gridPiece b i f x =
        U.indicator (dyadicGridAvg b (K + (m + 1 : ℕ)) f) x -
          U.indicator (dyadicGridAvg b (K + m) f) x := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
      simp_rw [hb.gridPiece_eq _ _ (integrableOn_dyadicGridCell hf b _ _)]
      rw [sum_indicator_dyadicGridCell, hb.dyadicGridPoint_dyadicGridIndex (by omega),
        hb.dyadicGridPoint_dyadicGridIndex (by omega), indicator_sub', Pi.sub_apply,
        show K + ((m + 1 : ℕ) : ℤ) = K + m + 1 by push_cast; ring]
    rw [Finset.sum_congr rfl fun m _ ↦ hm m,
      Finset.sum_range_sub (fun m : ℕ ↦ U.indicator (dyadicGridAvg b (K + m) f) x),
      indicator_sub', Pi.sub_apply, Nat.cast_zero, add_zero]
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
theorem indicator_dyadicGridAvg_eq_sum (b : ℤ → ℝ) (k lo hi : ℤ) (h : ℝ → E) :
    (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator (dyadicGridAvg b k h) =
      fun x ↦ ∑ j ∈ Finset.Ico lo hi,
        (dyadicGridCell b k j).indicator (fun _ ↦ ⨍ t in dyadicGridCell b k j, h t) x := by
  funext x
  rw [← sum_indicator_dyadicGridCell]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrFun (indicator_congr fun y hy ↦ dyadicGridAvg_of_mem hy) x

/-- The average over the intervals of generation `k` inside `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)` is
strongly measurable. -/
theorem stronglyMeasurable_indicator_dyadicGridAvg (b : ℤ → ℝ) (k lo hi : ℤ) (h : ℝ → E) :
    StronglyMeasurable
      ((Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
        (dyadicGridAvg b k h)) := by
  rw [indicator_dyadicGridAvg_eq_sum]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    stronglyMeasurable_const.indicator (measurableSet_dyadicGridCell b k j)

/-- **Contractivity of the averages**: on a union of intervals of generation `k`, the average over
generation `k` does not increase the `Lᵖ` norm, `1 ≤ p < ∞`. -/
theorem eLpNorm_indicator_dyadicGridAvg_le (b : ℤ → ℝ) (k lo hi : ℤ) {h : ℝ → E}
    (hh : AEStronglyMeasurable h volume) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm ((Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
      (dyadicGridAvg b k h)) (ENNReal.ofReal p) volume ≤ eLpNorm h (ENNReal.ofReal p) volume := by
  set U := Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hP : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP ENNReal.ofReal_ne_top
      (stronglyMeasurable_indicator_dyadicGridAvg b k lo hi h).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hP ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hp0.le]
  gcongr ?_ ^ _
  have hpt (x : ℝ) : ‖U.indicator (dyadicGridAvg b k h) x‖ₑ ^ p = ∑ j ∈ Finset.Ico lo hi,
      (dyadicGridCell b k j).indicator
        (fun _ ↦ ‖⨍ t in dyadicGridCell b k j, h t‖ₑ ^ p) x := by
    rw [eNorm_indicator_rpow _ _ hp0, ← sum_indicator_dyadicGridCell]
    exact Finset.sum_congr rfl fun j _ ↦
      congrFun (indicator_congr fun y hy ↦ by rw [dyadicGridAvg_of_mem hy]) x
  calc ∫⁻ x, ‖U.indicator (dyadicGridAvg b k h) x‖ₑ ^ p
      = ∑ j ∈ Finset.Ico lo hi, volume (dyadicGridCell b k j) *
          ‖⨍ t in dyadicGridCell b k j, h t‖ₑ ^ p := by
        simp_rw [hpt]
        rw [lintegral_finsetSum _ fun j _ ↦
          measurable_const.indicator (measurableSet_dyadicGridCell b k j)]
        simp_rw [lintegral_indicator_const (measurableSet_dyadicGridCell b k _), mul_comm]
    _ ≤ ∑ j ∈ Finset.Ico lo hi, ∫⁻ t in dyadicGridCell b k j, ‖h t‖ₑ ^ p :=
        Finset.sum_le_sum fun j _ ↦ measure_mul_enorm_setAverage_rpow_le hp
    _ = ∫⁻ x, U.indicator (fun y ↦ ‖h y‖ₑ ^ p) x := by
        simp_rw [U, ← sum_indicator_dyadicGridCell]
        rw [lintegral_finsetSum' _ fun j _ ↦
          (hh.eNorm.pow_const p).indicator (measurableSet_dyadicGridCell b k j)]
        simp_rw [lintegral_indicator (measurableSet_dyadicGridCell b k _)]
    _ ≤ ∫⁻ x, ‖h x‖ₑ ^ p := lintegral_mono fun x ↦ indicator_le_self _ _ x

/-- If `g` varies by at most `η` on the interval of generation `k` containing `x`, then `g x` is
within `η` of its average there. -/
theorem norm_sub_dyadicGridAvg_le [CompleteSpace E] {b : ℤ → ℝ} {k : ℤ} {g : ℝ → E} {x η : ℝ}
    (hg : IntegrableOn g (dyadicGridCell b k (dyadicGridIndex b k x)))
    (hη : ∀ t ∈ dyadicGridCell b k (dyadicGridIndex b k x), ‖g x - g t‖ ≤ η) :
    ‖g x - dyadicGridAvg b k g x‖ ≤ η := by
  have hC0 : volume (dyadicGridCell b k (dyadicGridIndex b k x)) ≠ 0 := by
    rw [volume_dyadicGridCell]
    exact (ENNReal.ofReal_pos.mpr (zpow_pos two_pos _)).ne'
  have hC : volume (dyadicGridCell b k (dyadicGridIndex b k x)) ≠ ∞ := by
    rw [volume_dyadicGridCell]
    exact ENNReal.ofReal_ne_top
  -- The closed ball of radius `η` around `g x` is convex, so it contains the average of `g`.
  have hmem := (convex_closedBall (g x) η).set_average_mem Metric.isClosed_closedBall hC0 hC
    (ae_restrict_of_forall_mem (measurableSet_dyadicGridCell b k _) fun t ht ↦ by
      rw [Metric.mem_closedBall', dist_eq_norm]
      exact hη t ht) hg
  rwa [Metric.mem_closedBall', dist_eq_norm, ← dyadicGridAvg_def] at hmem

/-- **The root average bound**: on the union `U` of intervals of generation `k` inside
`[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)`, the average of an integrable `g` over generation `k` has `Lᵖ`
norm at most `2ᵏ ‖g‖₁ |U|^(1/p)`. -/
theorem eLpNorm_indicator_dyadicGridAvg_le_integral_norm (b : ℤ → ℝ) (k lo hi : ℤ) {g : ℝ → E}
    (hg : Integrable g volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm ((Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
      (dyadicGridAvg b k g)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ k * ∫ t, ‖g t‖) *
        volume (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)) ^ (1 / p) := by
  set U := Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)
  have hc : 0 ≤ (2 : ℝ) ^ k * ∫ t, ‖g t‖ :=
    mul_nonneg (zpow_pos two_pos k).le (integral_nonneg fun _ ↦ norm_nonneg _)
  refine (eLpNorm_mono_real (g := U.indicator fun _ ↦ (2 : ℝ) ^ k * ∫ t, ‖g t‖)
    (stronglyMeasurable_indicator_dyadicGridAvg b k lo hi g).aestronglyMeasurable
      fun x ↦ ?_).trans ?_
  · rw [norm_indicator_eq_indicator_norm]
    refine indicator_le_indicator ?_
    rw [dyadicGridAvg_def, setAverage_dyadicGridCell, norm_smul,
      Real.norm_of_nonneg (zpow_pos two_pos k).le]
    gcongr
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hg.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  · rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet (by simpa using hp)
      ENNReal.ofReal_ne_top, Real.eNorm_eq_ofReal hc, ENNReal.toReal_ofReal hp.le]

/-- The average over generation `k` of a difference of locally integrable functions is the
difference of the averages. -/
theorem dyadicGridAvg_sub {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (b : ℤ → ℝ) (k : ℤ) :
    dyadicGridAvg b k (f - g) = dyadicGridAvg b k f - dyadicGridAvg b k g := by
  funext x
  simp only [dyadicGridAvg_def, setAverage_dyadicGridCell, Pi.sub_apply]
  rw [integral_sub (integrableOn_dyadicGridCell hf b _ _) (integrableOn_dyadicGridCell hg b _ _),
    smul_sub]

/-- **Approximation at a fine generation**: if `g` vanishes outside the union `U` of intervals of
generation `k` inside `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)` and varies by at most `η` on each interval of
generation `k`, then `g` is within `η |U|^(1/p)` of its average over generation `k` in `Lᵖ`. -/
theorem eLpNorm_sub_indicator_dyadicGridAvg_le [CompleteSpace E] (b : ℤ → ℝ) (k lo hi : ℤ) {p : ℝ}
    (hp : 1 ≤ p) {g : ℝ → E} (hg : Integrable g volume)
    (hgU : ∀ x ∉ Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi), g x = 0)
    {η : ℝ} (hη : ∀ x, ∀ t ∈ dyadicGridCell b k (dyadicGridIndex b k x), ‖g x - g t‖ ≤ η) :
    eLpNorm (g - (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
      (dyadicGridAvg b k g)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal η * volume (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)) ^
        (1 / p) := by
  set U := Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)
  have hη0 : 0 ≤ η := by simpa using hη 0 0 (mem_dyadicGridCell_dyadicGridIndex b k 0)
  have hgi : U.indicator g = g := indicator_eq_self.2 fun x hx ↦ by_contra fun h ↦ hx (hgU x h)
  have hsub : g - U.indicator (dyadicGridAvg b k g) = U.indicator (g - dyadicGridAvg b k g) := by
    rw [indicator_sub', hgi]
  rw [hsub]
  refine (eLpNorm_mono_real (g := U.indicator fun _ ↦ η) (hsub ▸ hg.aestronglyMeasurable.sub
    (stronglyMeasurable_indicator_dyadicGridAvg b k _ _ g).aestronglyMeasurable)
      fun x ↦ ?_).trans ?_
  · rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator
      (norm_sub_dyadicGridAvg_le (integrableOn_dyadicGridCell hg.locallyIntegrable b _ _) (hη x))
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
    (hgU : ∀ x ∉ Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi), g x = 0)
    {η : ℝ} (hη : ∀ x, ∀ t ∈ dyadicGridCell b N (dyadicGridIndex b N x), ‖g x - g t‖ ≤ η) :
    eLpNorm (fun x ↦ f x - ∑ i ∈ (Finset.range (N - K).toNat).biUnion (fun m : ℕ ↦
        (Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
          (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi))).image (Prod.mk (K + m))),
        gridPiece b i f x) (ENNReal.ofReal p) volume ≤
      3 * eLpNorm (f - g) (ENNReal.ofReal p) volume +
        ENNReal.ofReal η *
          volume (Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)) ^ (1 / p) +
        ENNReal.ofReal ((2 : ℝ) ^ K * ∫ t, ‖g t‖) *
          volume (Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)) ^ (1 / p) := by
  set U := Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)
  set P := ENNReal.ofReal p
  have hP : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hfl := hf.locallyIntegrable hP
  have hgl := hg.locallyIntegrable
  have hN : K + ((N - K).toNat : ℤ) = N := by omega
  -- `U` as a union of intervals of generation `N`
  have hUN : U = Ico (dyadicGridPoint b N (dyadicGridIndex b N (dyadicGridPoint b K lo)))
      (dyadicGridPoint b N (dyadicGridIndex b N (dyadicGridPoint b K hi))) := by
    rw [hb.dyadicGridPoint_dyadicGridIndex hKN, hb.dyadicGridPoint_dyadicGridIndex hKN]
  have hsplit : (fun x ↦ f x - ∑ i ∈ (Finset.range (N - K).toNat).biUnion (fun m : ℕ ↦
        (Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
          (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi))).image (Prod.mk (K + m))),
        gridPiece b i f x) =
      (f - g) + (g - U.indicator (dyadicGridAvg b N g)) +
        (-U.indicator (dyadicGridAvg b N (f - g))) +
        U.indicator (dyadicGridAvg b K (f - g)) + U.indicator (dyadicGridAvg b K g) := by
    simp_rw [hb.sum_gridPiece_eq K _ lo hi hfl, hN]
    rw [dyadicGridAvg_sub hfl hgl, dyadicGridAvg_sub hfl hgl, indicator_sub', indicator_sub',
      indicator_sub']
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    abel
  have hfg : AEStronglyMeasurable (f - g) volume :=
    hf.aestronglyMeasurable.sub hg.aestronglyMeasurable
  have e3 : eLpNorm (U.indicator (dyadicGridAvg b N (f - g))) P volume ≤
      eLpNorm (f - g) P volume := by
    rw [hUN]; exact eLpNorm_indicator_dyadicGridAvg_le b N _ _ hfg hp
  have e4 : eLpNorm (U.indicator (dyadicGridAvg b K (f - g))) P volume ≤
      eLpNorm (f - g) P volume :=
    eLpNorm_indicator_dyadicGridAvg_le b K _ _ hfg hp
  have e5 := eLpNorm_indicator_dyadicGridAvg_le_integral_norm b K lo hi hg
    (zero_lt_one.trans_le hp)
  have e2 : eLpNorm (g - U.indicator (dyadicGridAvg b N g)) P volume ≤
      ENNReal.ofReal η * volume U ^ (1 / p) := by
    rw [hUN] at hgU ⊢
    exact eLpNorm_sub_indicator_dyadicGridAvg_le b N _ _ hp hg hgU hη
  rw [hsplit]
  set E := eLpNorm (f - g) P volume
  calc _ ≤ eLpNorm ((f - g) + (g - U.indicator (dyadicGridAvg b N g)) +
          (-U.indicator (dyadicGridAvg b N (f - g))) +
            U.indicator (dyadicGridAvg b K (f - g))) P volume +
        eLpNorm (U.indicator (dyadicGridAvg b K g)) P volume := eLpNorm_add_le hP
    _ ≤ E + ENNReal.ofReal η * volume U ^ (1 / p) + E + E +
        ENNReal.ofReal ((2 : ℝ) ^ K * ∫ t, ‖g t‖) * volume U ^ (1 / p) := by
      gcongr
      refine (eLpNorm_add_le hP).trans (add_le_add ?_ e4)
      refine (eLpNorm_add_le hP).trans (add_le_add ?_ ((eLpNorm_neg _ _ _).trans_le e3))
      exact (eLpNorm_add_le hP).trans (add_le_add le_rfl e2)
    _ = _ := by ring

/-- Two points of the same interval of generation `k` are at distance less than `2⁻ᵏ`. -/
theorem dist_lt_of_mem_dyadicGridCell {b : ℤ → ℝ} {k j : ℤ} {x t : ℝ}
    (hx : x ∈ dyadicGridCell b k j) (ht : t ∈ dyadicGridCell b k j) :
    dist x t < (2 : ℝ) ^ (-k) := by
  rw [dyadicGridCell_eq_Ico] at hx ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]

/-- If `2R ≤ 2⁻ᴷ`, the two intervals of generation `K` starting with the one containing `-R` cover
`[-R, R]`. -/
theorem mem_Ico_dyadicGridPoint_of_abs_le {b : ℤ → ℝ} {K : ℤ} {R x : ℝ}
    (hR : 2 * R ≤ (2 : ℝ) ^ (-K)) (hx : |x| ≤ R) :
    x ∈ Ico (dyadicGridPoint b K (dyadicGridIndex b K (-R)))
      (dyadicGridPoint b K (dyadicGridIndex b K (-R) + 2)) := by
  have h := mem_dyadicGridCell_dyadicGridIndex b K (-R)
  rw [dyadicGridCell_eq_Ico] at h
  rw [abs_le] at hx
  rw [← one_add_one_eq_two, ← add_assoc, dyadicGridPoint_add_one, dyadicGridPoint_add_one]
  constructor <;> linarith [h.1, h.2]

/-- The size of the root average in the approximation theorem:
`2⁻ⁿ (2 · 2ⁿ)ʳ = 2ʳ (2^(r - 1))ⁿ`, which tends to `0` as `n → ∞` when `r < 1`. -/
private theorem two_zpow_neg_mul_two_mul_rpow (n : ℕ) (r : ℝ) :
    (2 : ℝ) ^ (-(n : ℤ)) * (2 * 2 ^ n) ^ r = (2 : ℝ) ^ r * ((2 : ℝ) ^ (r - 1)) ^ n := by
  rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_pow_comm zero_le_two,
    Real.rpow_sub_one two_ne_zero, div_pow, zpow_neg, zpow_natCast]
  ring

omit [NormedSpace ℝ E] in
/-- If `g` changes by less than `η` between points at distance less than `ρ` and `2⁻ᵏ ≤ ρ`, then
`g` varies by at most `η` on each interval of generation `k`. -/
theorem norm_sub_le_of_mem_dyadicGridCell {g : ℝ → E} {ρ η : ℝ}
    (hg : ∀ ⦃x t : ℝ⦄, dist x t < ρ → dist (g x) (g t) < η) (b : ℤ → ℝ) {k : ℤ}
    (hk : (2 : ℝ) ^ (-k) ≤ ρ) (x : ℝ) :
    ∀ t ∈ dyadicGridCell b k (dyadicGridIndex b k x), ‖g x - g t‖ ≤ η :=
  fun t ht ↦ (dist_eq_norm (g x) (g t) ▸ hg ((dist_lt_of_mem_dyadicGridCell
    (mem_dyadicGridCell_dyadicGridIndex b k x) ht).trans_le hk)).le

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
  set lo := dyadicGridIndex b (-(n : ℤ)) (-|R|)
  have hgU : ∀ x ∉ Ico (dyadicGridPoint b (-(n : ℤ)) lo)
      (dyadicGridPoint b (-(n : ℤ)) (lo + 2)), g x = 0 := fun x hx ↦ by
    by_contra h0
    have := hR (subset_tsupport g h0)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact hx (mem_Ico_dyadicGridPoint_of_abs_le (by rw [hK]; exact hn1)
      (this.trans (le_abs_self R)))
  have hP : 0 < (2 * (2 : ℝ) ^ n) ^ (1 / p) := by positivity
  obtain ⟨ρ, hρ, hρg⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hgcont) _ (div_pos hδ hP)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 2 : ℝ) < 1)
  have hη := norm_sub_le_of_mem_dyadicGridCell hρg b (k := m)
    (by rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]; exact hm.le)
  refine ⟨_, (hb.eLpNorm_sub_sum_gridPiece_le (by omega) lo (lo + 2) hp.le hf hgi hgU
    hη).trans_lt ?_⟩
  have hroot : (2 : ℝ) ^ (-(n : ℤ)) * G * (2 * 2 ^ n) ^ (1 / p) < δ := by
    rw [mul_right_comm, two_zpow_neg_mul_two_mul_rpow, mul_comm _ G, ← mul_assoc]
    exact hn2
  rw [volume_Ico_dyadicGridPoint, hK, show ((lo + 2 : ℤ) - lo : ℝ) = 2 by push_cast; ring,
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
