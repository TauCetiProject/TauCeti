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
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Module
import TauCeti.MeasureTheory.Function.Lp.CellAverage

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
to `1_U (A_N f - A_K f)`. The averages are contractions of `Lᵖ`, being the cell averaging
operator over the disjoint intervals (`TauCeti.eNorm_cellAverageLp_le`); `A_N g → g` for
continuous `g` with compact support, and the root average `A_K g` has `Lᵖ` norm at most
`2ᴷ ‖g‖₁ |U|^(1/p)`, which tends to `0` as the intervals of generation `K` grow, because `p > 1`.

## Main definitions

* `TauCeti.haarPiece a l f`: the cancellative Haar projection of `f` on `[a, a + l)`.
* `TauCeti.gridPiece b (k, j) f`: the cancellative Haar projection on the interval `j` of
  generation `k` of the grid with offsets `b`.
* `TauCeti.IsDyadicOffset b`: the grids with offsets `b` are nested.
* `TauCeti.dyadicGridPoint b k i`, `TauCeti.dyadicGridCell b k j`, `TauCeti.dyadicGridIndex b k x`:
  the point `i` and the interval `j` of generation `k`, and the index of the interval of
  generation `k` containing `x`.
* `TauCeti.dyadicGridAvg b k f`: the average of `f` over the intervals of generation `k`.
* `TauCeti.dyadicGridPieces b K M lo hi`: the indices of the intervals of the generations
  `K, …, K + M - 1` between the points `lo` and `hi` of generation `K`.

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

/-- The cancellative Haar projection on `[a, a + l)` vanishes outside `[a, a + l)`. -/
theorem haarPiece_of_notMem {a l x : ℝ} (hx : x ∉ Ico a (a + l)) (f : ℝ → E) :
    haarPiece a l f x = 0 := by
  rw [mem_Ico, not_and_or, not_le, not_lt] at hx
  rw [haarPiece_def, ite_eq_right, ite_eq_right] <;>
  · rw [mem_Ico]
    rintro ⟨h1, h2⟩
    rcases hx with hx | hx <;> linarith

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

/-- The cancellative Haar projection on the interval `j` of generation `k` of the grid with
offsets `b`: the interval `[b k + j 2⁻ᵏ, b k + (j + 1) 2⁻ᵏ)`. -/
def gridPiece (b : ℤ → ℝ) (i : ℤ × ℤ) (f : ℝ → E) : ℝ → E :=
  let l := (2 : ℝ) ^ (-i.1)
  haarPiece (b i.1 + (i.2 : ℝ) * l) l f

/-- The cancellative projection on the interval `j` of generation `k` is the Haar projection on
the interval of length `2⁻ᵏ` starting at the point `j` of generation `k`. -/
theorem gridPiece_def (b : ℤ → ℝ) (i : ℤ × ℤ) (f : ℝ → E) :
    gridPiece b i f = haarPiece (dyadicGridPoint b i.1 i.2) ((2 : ℝ) ^ (-i.1)) f :=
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

/-- Constant offsets define nested grids; `c = 0` gives the standard dyadic grid. -/
theorem isDyadicOffset_const (c : ℝ) : IsDyadicOffset fun _ ↦ c :=
  fun _ ↦ ⟨0, by simp⟩

/-- Passing to the next generation halves the length: `2⁻ᵏ = 2 · 2⁻⁽ᵏ⁺¹⁾`. -/
private theorem two_zpow_neg_eq_two_mul (k : ℤ) :
    (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [← zpow_one_add₀ two_ne_zero]
  congr 1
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

/-- `x` lies in the interval `j` of generation `k` exactly when it lies between the points `j` and
`j + 1`. -/
@[simp]
theorem mem_dyadicGridCell {b : ℤ → ℝ} {k j : ℤ} {x : ℝ} :
    x ∈ dyadicGridCell b k j ↔ dyadicGridPoint b k j ≤ x ∧ x < dyadicGridPoint b k (j + 1) := by
  rw [dyadicGridCell_def, mem_Ico]

/-- The cancellative projection on the interval `j` of generation `k` vanishes outside that
interval. -/
theorem gridPiece_of_notMem {b : ℤ → ℝ} {k j : ℤ} {x : ℝ} (hx : x ∉ dyadicGridCell b k j)
    (f : ℝ → E) : gridPiece b (k, j) f x = 0 := by
  rw [dyadicGridCell_eq_Ico] at hx
  rw [gridPiece_def, haarPiece_of_notMem hx]

/-- The index of the interval of generation `k` containing `x`. -/
def dyadicGridIndex (b : ℤ → ℝ) (k : ℤ) (x : ℝ) : ℤ :=
  ⌊(x - b k) * (2 : ℝ) ^ k⌋

/-- The index of the interval of generation `k` containing `x` is `⌊(x - b k) 2ᵏ⌋`. -/
theorem dyadicGridIndex_def (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    dyadicGridIndex b k x = ⌊(x - b k) * (2 : ℝ) ^ k⌋ :=
  (rfl)

/-- The cell-index map of any shifted dyadic grid is measurable. -/
@[fun_prop]
theorem measurable_dyadicGridIndex (b : ℤ → ℝ) (k : ℤ) :
    Measurable (dyadicGridIndex b k) := by
  have heq : dyadicGridIndex b k = fun x ↦ ⌊(x - b k) * (2 : ℝ) ^ k⌋ :=
    funext fun x ↦ dyadicGridIndex_def b k x
  rw [heq]
  fun_prop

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
  rw [mem_dyadicGridCell, ← le_dyadicGridIndex_iff, ← dyadicGridIndex_lt_iff]
  omega

/-- The fibre of the cell-index map is exactly the corresponding grid cell. -/
@[simp]
theorem preimage_dyadicGridIndex_singleton (b : ℤ → ℝ) (k j : ℤ) :
    dyadicGridIndex b k ⁻¹' {j} = dyadicGridCell b k j := by
  ext x
  exact dyadicGridIndex_eq_iff

/-- The intervals of one generation are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicGridCell (b : ℤ → ℝ) (k : ℤ) :
    Pairwise (Function.onFun Disjoint (dyadicGridCell b k)) :=
  fun _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦
    hij ((dyadicGridIndex_eq_iff.mpr hi).symm.trans (dyadicGridIndex_eq_iff.mpr hj))

/-- The point of generation `k` at the index of `x` is not right of `x`. -/
@[simp]
theorem dyadicGridPoint_dyadicGridIndex_le (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    dyadicGridPoint b k (dyadicGridIndex b k x) ≤ x :=
  le_dyadicGridIndex_iff.mp le_rfl

/-- The point of generation `k` after the index of `x` is right of `x`. -/
@[simp]
theorem lt_dyadicGridPoint_dyadicGridIndex_add_one (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    x < dyadicGridPoint b k (dyadicGridIndex b k x + 1) :=
  dyadicGridIndex_lt_iff.mp (Int.lt_succ _)

/-- `x` lies in the interval of generation `k` of its index. This is not a `simp` lemma: `simp`
proves it from `mem_dyadicGridCell` and the two bounds above. -/
theorem mem_dyadicGridCell_dyadicGridIndex (b : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    x ∈ dyadicGridCell b k (dyadicGridIndex b k x) :=
  dyadicGridIndex_eq_iff.mp rfl

/-- The index of the point `i` of generation `k` is `i`. -/
@[simp]
theorem dyadicGridIndex_dyadicGridPoint (b : ℤ → ℝ) (k i : ℤ) :
    dyadicGridIndex b k (dyadicGridPoint b k i) = i := by
  rw [dyadicGridIndex_eq_iff, mem_dyadicGridCell, dyadicGridPoint_add_one]
  exact ⟨le_rfl, lt_add_of_pos_right _ (zpow_pos two_pos _)⟩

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
    rw [hi', dyadicGridPoint_def, dyadicGridPoint_def, hz, two_zpow_neg_eq_two_mul (k + n),
      Nat.cast_succ, ← add_assoc]
    push_cast
    ring

/-- The grids with offsets `b` are nested exactly when every point of each generation is a point of
the next one. -/
theorem isDyadicOffset_iff_exists_dyadicGridPoint_eq {b : ℤ → ℝ} :
    IsDyadicOffset b ↔
      ∀ k i, ∃ i' : ℤ, dyadicGridPoint b k i = dyadicGridPoint b (k + 1) i' :=
  ⟨fun hb k i ↦ hb.exists_dyadicGridPoint_eq (by omega) i, fun h k ↦ by
    simpa [dyadicGridPoint_def] using h k 0⟩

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
  by_cases hx : x ∈ dyadicGridCell b k j
  swap
  · rw [gridPiece_of_notMem hx, indicator_of_notMem hx]
  rw [indicator_of_mem hx, Pi.sub_apply, gridPiece_def, haarPiece_def]
  set a := dyadicGridPoint b k j
  set l := (2 : ℝ) ^ (-k) with hl
  have hl0 : 0 < l := zpow_pos two_pos _
  have hC : dyadicGridCell b k j = Ico a (a + l / 2) ∪ Ico (a + l / 2) (a + l) := by
    rw [dyadicGridCell_eq_Ico, Ico_union_Ico_eq_Ico] <;> linarith
  set IL := ∫ t in Ico a (a + l / 2), f t
  set IR := ∫ t in Ico (a + l / 2) (a + l), f t
  have hlinv : l⁻¹ = (2 : ℝ) ^ k := by rw [hl, zpow_neg, inv_inv]
  -- The average over generation `k`, in terms of the integrals over the two halves.
  have hk : dyadicGridAvg b k f x = (2 : ℝ) ^ k • (IL + IR) := by
    rw [dyadicGridAvg_of_mem hx, setAverage_dyadicGridCell]
    rw [hC] at hf ⊢
    rw [setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)]
  -- The average over generation `k + 1` on an interval of that generation.
  have hk1 {i : ℤ} (hi : x ∈ dyadicGridCell b (k + 1) i) : dyadicGridAvg b (k + 1) f x =
      (2 * (2 : ℝ) ^ k) • ∫ t in dyadicGridCell b (k + 1) i, f t := by
    rw [dyadicGridAvg_of_mem hi, setAverage_dyadicGridCell, zpow_add_one₀ two_ne_zero, mul_comm]
  rw [hk, hlinv]
  by_cases hxL : x ∈ Ico a (a + l / 2)
  · rw [ite_eq_left hxL, hk1 (hL ▸ hxL), hL]
    module
  · have hxR : x ∈ Ico (a + l / 2) (a + l) := (hC ▸ hx).resolve_left hxL
    rw [ite_eq_right hxL, ite_eq_left hxR, hk1 (hR ▸ hxR), hR]
    module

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
    indicator_of_notMem (disjoint_left.mp (pairwise_disjoint_dyadicGridCell b k hj.symm)
      (mem_dyadicGridCell_dyadicGridIndex b k x)) _
  have hU : x ∈ Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi) ↔
      dyadicGridIndex b k x ∈ Finset.Ico lo hi := by
    rw [Finset.mem_Ico, mem_Ico, le_dyadicGridIndex_iff, dyadicGridIndex_lt_iff]
  by_cases h : dyadicGridIndex b k x ∈ Finset.Ico lo hi
  · rw [Finset.sum_eq_single_of_mem _ h fun j _ ↦ hj j,
      indicator_of_mem (mem_dyadicGridCell_dyadicGridIndex b k x), indicator_of_mem (hU.mpr h)]
  · rw [Finset.sum_eq_zero fun j hj' ↦ hj j fun e ↦ h (e ▸ hj'), indicator_of_notMem (mt hU.mp h)]

omit [NormedSpace ℝ E] in
/-- A locally integrable function is integrable on every interval of every generation. -/
theorem _root_.MeasureTheory.LocallyIntegrable.integrableOn_dyadicGridCell {f : ℝ → E}
    (hf : LocallyIntegrable f volume) (b : ℤ → ℝ) (k j : ℤ) :
    IntegrableOn f (dyadicGridCell b k j) :=
  (hf.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self

/-- The indices `(k, j)` of the intervals of the generations `K ≤ k < K + M` inside
`[b K + lo 2⁻ᴷ, b K + hi 2⁻ᴷ)`, for a nested grid. -/
def dyadicGridPieces (b : ℤ → ℝ) (K : ℤ) (M : ℕ) (lo hi : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range M).biUnion fun m : ℕ ↦
    (Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
      (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi))).image (Prod.mk (K + m))

/-- The pair `(k, j)` belongs to `dyadicGridPieces b K M lo hi` exactly when `K ≤ k < K + M` and
`j` lies between the indices in generation `k` of the points `lo` and `hi` of generation `K`. -/
@[simp]
theorem mem_dyadicGridPieces {b : ℤ → ℝ} {K : ℤ} {M : ℕ} {lo hi : ℤ} {i : ℤ × ℤ} :
    i ∈ dyadicGridPieces b K M lo hi ↔ (K ≤ i.1 ∧ i.1 < K + M) ∧
      dyadicGridIndex b i.1 (dyadicGridPoint b K lo) ≤ i.2 ∧
        i.2 < dyadicGridIndex b i.1 (dyadicGridPoint b K hi) := by
  obtain ⟨k, j⟩ := i
  simp only [dyadicGridPieces, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨m, hm, _, hj, rfl, rfl⟩
    exact ⟨by omega, hj⟩
  · rintro ⟨hk, hj⟩
    obtain ⟨m, rfl⟩ := Int.le.dest hk.1
    exact ⟨m, by omega, j, hj, rfl, rfl⟩

/-- A sum over `dyadicGridPieces b K M lo hi` is an iterated sum over the generations and over the
intervals of each generation. -/
theorem sum_dyadicGridPieces {A : Type*} [AddCommMonoid A] (b : ℤ → ℝ) (K : ℤ) (M : ℕ)
    (lo hi : ℤ) (F : ℤ × ℤ → A) :
    ∑ i ∈ dyadicGridPieces b K M lo hi, F i =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
        (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi)), F (K + m, j) := by
  rw [dyadicGridPieces, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  · intro m _ m' _ hmm'
    refine Finset.disjoint_left.mpr fun i hi hi' ↦ hmm' ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hi'
    have := (Prod.mk.inj h).1
    omega

/-- **Telescoping**: the cancellative projections on the intervals of generations
`K, …, K + M - 1` inside `U = [b K + lo 2⁻ᴷ, b K + hi 2⁻ᴷ)` sum to `1_U (A_{K+M} f - A_K f)`, the
difference of the averages over generations `K + M` and `K`. -/
theorem IsDyadicOffset.sum_gridPiece_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b) (K : ℤ) (M : ℕ)
    (lo hi : ℤ) {f : ℝ → E} (hf : LocallyIntegrable f volume) (x : ℝ) :
    ∑ i ∈ dyadicGridPieces b K M lo hi, gridPiece b i f x =
    (Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)).indicator
      (dyadicGridAvg b (K + M) f - dyadicGridAvg b K f) x := by
  set U := Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)
  have hm (m : ℕ) : ∑ j ∈ Finset.Ico (dyadicGridIndex b (K + m) (dyadicGridPoint b K lo))
        (dyadicGridIndex b (K + m) (dyadicGridPoint b K hi)), gridPiece b (K + m, j) f x =
      U.indicator (dyadicGridAvg b (K + (m + 1 : ℕ)) f) x -
        U.indicator (dyadicGridAvg b (K + m) f) x := by
    simp_rw [hb.gridPiece_eq _ _ (hf.integrableOn_dyadicGridCell b _ _)]
    rw [sum_indicator_dyadicGridCell, hb.dyadicGridPoint_dyadicGridIndex (by omega),
      hb.dyadicGridPoint_dyadicGridIndex (by omega), indicator_sub', Pi.sub_apply,
      Nat.cast_add_one, add_assoc]
  rw [sum_dyadicGridPieces, Finset.sum_congr rfl fun m _ ↦ hm m,
    Finset.sum_range_sub (fun m : ℕ ↦ U.indicator (dyadicGridAvg b (K + m) f) x),
    indicator_sub', Pi.sub_apply, Nat.cast_zero, add_zero]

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
generation `k` does not increase the `Lᵖ` norm, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_indicator_dyadicGridAvg_le (b : ℤ → ℝ) (k lo hi : ℤ) (h : ℝ → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm ((Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
      (dyadicGridAvg b k h)) p volume ≤ eLpNorm h p volume := by
  -- In an incomplete space all Bochner integrals, hence all averages, are `0`.
  by_cases hE : CompleteSpace E
  swap
  · have h0 : dyadicGridAvg b k h = 0 := funext fun x ↦ by
      simp [dyadicGridAvg_def, setAverage_eq, integral_of_not_completeSpace hE]
    simp [h0]
  rcases eq_top_or_lt_top (eLpNorm h p volume) with htop | hlt
  · exact le_top.trans_eq htop.symm
  have hh' : MemLp h p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr hlt
  -- On the cells of the generation, the average is the cell averaging operator.
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hs (j : Finset.Ico lo hi) : MeasurableSet (dyadicGridCell b k j) :=
    measurableSet_dyadicGridCell b k j
  have hμs (j : Finset.Ico lo hi) : volume (dyadicGridCell b k j) ≠ ∞ := by
    simp only [volume_dyadicGridCell, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]
  have hd : Pairwise (Function.onFun Disjoint fun j : Finset.Ico lo hi ↦ dyadicGridCell b k j) :=
    fun i j hij ↦ pairwise_disjoint_dyadicGridCell b k (Subtype.val_injective.ne hij)
  have key := eNorm_cellAverageLp_le (𝕜 := ℝ) (hs := hs) (hμs := hμs) hd (hh'.toLp h)
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_cellAverageLp hs hμs _), Lp.eNorm_toLp hh'] at key
  refine Eq.trans_le ?_ key
  rw [indicator_dyadicGridAvg_eq_sum]
  congr 1 with x
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [average_congr (ae_restrict_of_ae hh'.coeFn_toLp)]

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
norm at most `2ᵏ ‖g‖₁ |U|^(1/p)`. For `p ≤ 0` the exponent `ENNReal.ofReal p` is `0` and the norm
vanishes. -/
theorem eLpNorm_indicator_dyadicGridAvg_le_integral_norm (b : ℤ → ℝ) (k lo hi : ℤ) {g : ℝ → E}
    (hg : Integrable g volume) (p : ℝ) :
    eLpNorm ((Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
      (dyadicGridAvg b k g)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ k * ∫ t, ‖g t‖) *
        volume (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)) ^ (1 / p) := by
  have hm := (stronglyMeasurable_indicator_dyadicGridAvg b k lo hi g).aestronglyMeasurable
    (μ := volume)
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero hm]
    exact zero_le
  have hc : 0 ≤ (2 : ℝ) ^ k * ∫ t, ‖g t‖ :=
    mul_nonneg (zpow_pos two_pos k).le (integral_nonneg fun _ ↦ norm_nonneg _)
  -- The average is bounded by `2ᵏ ‖g‖₁`; read the indicator as that of the difference with `0`.
  have h := eLpNorm_indicator_sub_le_of_dist_bdd (p := ENNReal.ofReal p) volume
    ENNReal.ofReal_ne_top measurableSet_Ico.nullMeasurableSet hc (f := dyadicGridAvg b k g)
    (g := 0) (by simpa only [sub_zero] using hm) fun x _ ↦ by
      rw [Pi.zero_apply, dist_zero_right, dyadicGridAvg_def, setAverage_dyadicGridCell, norm_smul,
        Real.norm_of_nonneg (zpow_pos two_pos k).le]
      gcongr
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hg.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  simpa only [sub_zero, ENNReal.toReal_ofReal hp.le] using h

/-- The average over generation `k` of a difference of locally integrable functions is the
difference of the averages. -/
theorem dyadicGridAvg_sub {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (b : ℤ → ℝ) (k : ℤ) :
    dyadicGridAvg b k (f - g) = dyadicGridAvg b k f - dyadicGridAvg b k g := by
  funext x
  simp only [dyadicGridAvg_def, setAverage_dyadicGridCell, Pi.sub_apply]
  rw [integral_sub (hf.integrableOn_dyadicGridCell b _ _) (hg.integrableOn_dyadicGridCell b _ _),
    smul_sub]

/-- **Approximation at a fine generation**: if `g` vanishes outside the union `U` of intervals of
generation `k` inside `[b k + lo 2⁻ᵏ, b k + hi 2⁻ᵏ)` and varies by at most `η` on each interval of
generation `k`, then `g` is within `η |U|^(1/p)` of its average over generation `k` in `Lᵖ`. For
`p ≤ 0` the exponent `ENNReal.ofReal p` is `0` and the norm vanishes. -/
theorem eLpNorm_sub_indicator_dyadicGridAvg_le [CompleteSpace E] (b : ℤ → ℝ) (k lo hi : ℤ) (p : ℝ)
    {g : ℝ → E} (hg : Integrable g volume)
    (hgU : ∀ x ∉ Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi), g x = 0)
    {η : ℝ} (hη : ∀ x, ∀ t ∈ dyadicGridCell b k (dyadicGridIndex b k x), ‖g x - g t‖ ≤ η) :
    eLpNorm (g - (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)).indicator
      (dyadicGridAvg b k g)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal η * volume (Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)) ^
        (1 / p) := by
  have hm := hg.aestronglyMeasurable.sub
    (stronglyMeasurable_indicator_dyadicGridAvg b k lo hi g).aestronglyMeasurable
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero hm]
    exact zero_le
  set U := Ico (dyadicGridPoint b k lo) (dyadicGridPoint b k hi)
  have hη0 : 0 ≤ η := by simpa using hη 0 0 (mem_dyadicGridCell_dyadicGridIndex b k 0)
  have hgi : U.indicator g = g := indicator_eq_self.2 fun x hx ↦ by_contra fun h ↦ hx (hgU x h)
  have hsub : g - U.indicator (dyadicGridAvg b k g) = U.indicator (g - dyadicGridAvg b k g) := by
    rw [indicator_sub', hgi]
  rw [hsub] at hm ⊢
  have h := eLpNorm_indicator_sub_le_of_dist_bdd (p := ENNReal.ofReal p) volume
    ENNReal.ofReal_ne_top measurableSet_Ico.nullMeasurableSet hη0 hm fun x _ ↦ by
      rw [dist_eq_norm]
      exact norm_sub_dyadicGridAvg_le (hg.locallyIntegrable.integrableOn_dyadicGridCell b _ _)
        (hη x)
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-- **The approximation estimate**: for `g` vanishing outside `U = [b K + lo 2⁻ᴷ, b K + hi 2⁻ᴷ)`
and varying by at most `η` on each interval of generation `K + M`, the cancellative projections of
`f` on the intervals of generations `K, …, K + M - 1` inside `U` approximate `f` within
`3 ‖f - g‖ₚ + η |U|^(1/p) + 2ᴷ ‖g‖₁ |U|^(1/p)`. -/
theorem IsDyadicOffset.eLpNorm_sub_sum_gridPiece_le [CompleteSpace E] {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) (K : ℤ) (M : ℕ) (lo hi : ℤ) {p : ℝ} (hp : 1 ≤ p) (f : ℝ → E)
    {g : ℝ → E} (hg : Integrable g volume)
    (hgU : ∀ x ∉ Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi), g x = 0)
    {η : ℝ}
    (hη : ∀ x, ∀ t ∈ dyadicGridCell b (K + M) (dyadicGridIndex b (K + M) x), ‖g x - g t‖ ≤ η) :
    eLpNorm (fun x ↦ f x - ∑ i ∈ dyadicGridPieces b K M lo hi, gridPiece b i f x)
        (ENNReal.ofReal p) volume ≤
      3 * eLpNorm (f - g) (ENNReal.ofReal p) volume +
        ENNReal.ofReal η *
          volume (Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)) ^ (1 / p) +
        ENNReal.ofReal ((2 : ℝ) ^ K * ∫ t, ‖g t‖) *
          volume (Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)) ^ (1 / p) := by
  set U := Ico (dyadicGridPoint b K lo) (dyadicGridPoint b K hi)
  set P := ENNReal.ofReal p
  have hP : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  -- If `f - g` is not in `Lᵖ`, the right-hand side is `∞`.
  by_cases hfg : eLpNorm (f - g) P volume = ∞
  · simp [hfg]
  have hgl := hg.locallyIntegrable
  have hfl : LocallyIntegrable f volume := by
    have h : MemLp (f - g) P volume :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP).ne').2 (lt_top_iff_ne_top.2 hfg)
    simpa using (h.locallyIntegrable hP).add hgl
  -- `U` as a union of intervals of generation `K + M`
  have hKM : K ≤ K + M := by omega
  have hUN : U = Ico
      (dyadicGridPoint b (K + M) (dyadicGridIndex b (K + M) (dyadicGridPoint b K lo)))
      (dyadicGridPoint b (K + M) (dyadicGridIndex b (K + M) (dyadicGridPoint b K hi))) := by
    rw [hb.dyadicGridPoint_dyadicGridIndex hKM, hb.dyadicGridPoint_dyadicGridIndex hKM]
  have hsplit : (fun x ↦ f x - ∑ i ∈ dyadicGridPieces b K M lo hi, gridPiece b i f x) =
      (f - g) + (g - U.indicator (dyadicGridAvg b (K + M) g)) +
        (-U.indicator (dyadicGridAvg b (K + M) (f - g))) +
        U.indicator (dyadicGridAvg b K (f - g)) + U.indicator (dyadicGridAvg b K g) := by
    simp_rw [hb.sum_gridPiece_eq K _ lo hi hfl]
    rw [dyadicGridAvg_sub hfl hgl, dyadicGridAvg_sub hfl hgl, indicator_sub', indicator_sub',
      indicator_sub']
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    abel
  have e2 : eLpNorm (g - U.indicator (dyadicGridAvg b (K + M) g)) P volume ≤
      ENNReal.ofReal η * volume U ^ (1 / p) := by
    rw [hUN] at hgU ⊢
    exact eLpNorm_sub_indicator_dyadicGridAvg_le b (K + M) _ _ p hg hgU hη
  have e3 : eLpNorm (U.indicator (dyadicGridAvg b (K + M) (f - g))) P volume ≤
      eLpNorm (f - g) P volume := by
    rw [hUN]; exact eLpNorm_indicator_dyadicGridAvg_le b (K + M) _ _ _ hP
  have e4 := eLpNorm_indicator_dyadicGridAvg_le b K lo hi (f - g) hP
  have e5 := eLpNorm_indicator_dyadicGridAvg_le_integral_norm b K lo hi hg p
  rw [hsplit]
  set E := eLpNorm (f - g) P volume
  calc _ ≤ eLpNorm ((f - g) + (g - U.indicator (dyadicGridAvg b (K + M) g)) +
          (-U.indicator (dyadicGridAvg b (K + M) (f - g))) +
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
  rw [mem_dyadicGridCell, dyadicGridPoint_add_one] at hx ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]

/-- If `2R ≤ 2⁻ᴷ`, the two intervals of generation `K` starting with the one containing `-R` cover
`[-R, R]`. -/
theorem mem_Ico_dyadicGridPoint_of_abs_le {b : ℤ → ℝ} {K : ℤ} {R x : ℝ}
    (hR : 2 * R ≤ (2 : ℝ) ^ (-K)) (hx : |x| ≤ R) :
    x ∈ Ico (dyadicGridPoint b K (dyadicGridIndex b K (-R)))
      (dyadicGridPoint b K (dyadicGridIndex b K (-R) + 2)) := by
  have h := mem_dyadicGridCell_dyadicGridIndex b K (-R)
  rw [mem_dyadicGridCell, dyadicGridPoint_add_one] at h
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

/-- The choice of the root generation `-n` in the approximation theorem: for `1 < p` some
intervals of length `2ⁿ ≥ 2R` make the root average term `2⁻ⁿ G (2 · 2ⁿ)^(1/p)` smaller than `δ`. -/
private theorem exists_two_mul_le_pow_and_root_lt {p : ℝ} (hp : 1 < p) (R G : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ n : ℕ, 2 * R ≤ 2 ^ n ∧ (2 : ℝ) ^ (-(n : ℤ)) * G * (2 * 2 ^ n) ^ (1 / p) < δ := by
  have hc0 : 0 ≤ (2 : ℝ) ^ (1 / p - 1) := (Real.rpow_pos_of_pos two_pos _).le
  have hc1 : (2 : ℝ) ^ (1 / p - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (by rw [sub_neg, div_lt_one (zero_lt_one.trans hp)]; exact hp)
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
    (2 * R) |>.and ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul
      (G * (2 : ℝ) ^ (1 / p)) |>.eventually (gt_mem_nhds (by rw [mul_zero]; exact hδ)))).exists
  refine ⟨n, hn1, ?_⟩
  rw [mul_right_comm, two_zpow_neg_mul_two_mul_rpow, mul_comm _ G, ← mul_assoc]
  exact hn2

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
  obtain ⟨n, hn1, hn2⟩ := exists_two_mul_le_pow_and_root_lt hp |R| G hδ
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
  -- The fine generation is `m = -n + (n + m)`.
  have hη := norm_sub_le_of_mem_dyadicGridCell hρg b (k := -(n : ℤ) + (n + m : ℕ)) (by
    have hk : -(-(n : ℤ) + ((n + m : ℕ) : ℤ)) = -(m : ℤ) := by omega
    simpa [hk, zpow_neg] using hm.le)
  refine ⟨_, (hb.eLpNorm_sub_sum_gridPiece_le _ _ lo (lo + 2) hp.le f hgi hgU hη).trans_lt ?_⟩
  have hU : volume (Ico (dyadicGridPoint b (-(n : ℤ)) lo)
      (dyadicGridPoint b (-(n : ℤ)) (lo + 2))) ^ (1 / p) =
        ENNReal.ofReal ((2 * 2 ^ n) ^ (1 / p)) := by
    have h2 : ((lo + 2 : ℤ) : ℝ) - lo = 2 := by push_cast; ring
    rw [volume_Ico_dyadicGridPoint, hK, h2,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hosc : ENNReal.ofReal (δ / (2 * 2 ^ n) ^ (1 / p)) *
      ENNReal.ofReal ((2 * 2 ^ n) ^ (1 / p)) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hP.ne']
  have hroot : ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)) * G) *
      ENNReal.ofReal ((2 * 2 ^ n) ^ (1 / p)) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hn2.le
  rw [hU, hosc]
  calc _ ≤ 3 * ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (5 * δ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    _ < ε := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        linarith [NNReal.coe_pos.mpr hε, hδdef]

end TauCeti
