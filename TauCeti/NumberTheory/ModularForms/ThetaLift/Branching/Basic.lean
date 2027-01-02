/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfColCounts
public import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Columns
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic

/-!
# The branching exponent of a definite theta-lift chain

The weight at the top of the definite chain has columns of height one and at the
successive starting ranks of the lifts. To branch to the corank-one space, keep the
same number of columns at each starting rank and shorten all the other columns by one.
For a chain of `m + 1` lifts, the resulting interlacing pair has branching exponent
`a - (m + 1) * g`, where `a` counts the extra height-one columns and `g` is the half-gap
between lift weights. This exponent determines the power of the level generator in the
restriction map.

The definite weights are the Young diagrams of their column counts twisted by the determinant
shift of the last lift.

## Main definitions

* `TauCeti.ThetaLift.definiteTopWeight`, `TauCeti.ThetaLift.definiteBottomWeight`: the weights
  at the top of the chain and after branching.
* `TauCeti.ThetaLift.definiteBranchExponent`: the branching exponent.
* `TauCeti.ThetaLift.definiteTopDiagram`, `TauCeti.ThetaLift.definiteBottomDiagram`: the Young
  diagrams of the definite weights.
* `TauCeti.ThetaLift.definiteShift`: the determinant shift of the last lift.
* `TauCeti.ThetaLift.branchingCellBound`: an explicit bound for the cells counted in the norm
  bound of a branching map.

## Main results

* `TauCeti.ThetaLift.interlaces_definiteTopWeight_definiteBottomWeight`: the weights interlace if
  the kept column counts are at most the top column counts at every positive height below the top
  rank.
* `TauCeti.ThetaLift.definiteBranchExponent_eq`: the branching exponent is `a - (m + 1) * g` if
  `0 < k`, `0 < step`, `step ≤ g` and `k / 2 + g ≤ κ₁`.
* `TauCeti.ThetaLift.definiteTopWeight_eq_rowLen_definiteTopDiagram` (and the bottom analogue):
  the definite weights are their diagrams twisted by the shift.
* `TauCeti.ThetaLift.rowLen_definiteBottomDiagram_eq_dropRows`: the rows of the bottom diagram
  split into the shifted rows of the shortened columns and the rows of the kept columns.
* `TauCeti.ThetaLift.definiteColumnCount_zero_of_lt`,
  `TauCeti.ThetaLift.branchColumnCount_definite_le`: vanishing and bounds of the column counts.
* `TauCeti.ThetaLift.sum_card_filter_cells_definiteBottomDiagram_le`: the cells of the bottom
  diagrams in columns of height `k ≤ h < N` are at most `TauCeti.ThetaLift.branchingCellBound`.

## Provenance

The diagram comparisons follow `New.Data.liftDiagram_eq_sum_columnCount`,
`New.Data.liftDiagram` and `New.Data.weightX_succ` in [ShortProof].
The column multiplicities, weights and exponent follow `New.Data.columnCount`,
`New.Data.keptColumns`, `New.Data.weightX_eq`, `New.Data.weightY_eq` and
`New.Data.branchExponent_eq` in the same file.

## References

* [ShortProof]: [grh-lean](https://github.com/lsernau/grh-lean), commit `72fead1`,
  `grh/src/New/UpperBound/Objects/Weights.lean`.
-/

public section

open Finset

namespace TauCeti.ThetaLift

/-- The multiplicity at height `h` in a definite chain with `m` steps, initial rank `k`
and rank increment `2 * step`. There are `a` extra height-one columns, `first` columns
at rank `k`, and `tail` columns at each of the later starting ranks. -/
def definiteColumnCount (k step m a first tail h : ℕ) : ℕ :=
  (if h = 1 then a else 0) +
    ∑ j ∈ range m, if h = k + j * (2 * step) then (if j = 0 then first else tail) else 0

/-- The column count is the sum of the contributions from the height-one columns and from
all lifts with starting rank `h`. -/
theorem definiteColumnCount_def (k step m a first tail h : ℕ) :
    definiteColumnCount k step m a first tail h = (if h = 1 then a else 0) +
      ∑ j ∈ range m, if h = k + j * (2 * step) then (if j = 0 then first else tail) else 0 :=
  (rfl)

/-- When the initial rank is not `1`, the multiplicity at height `1` is the extra count `a`. -/
@[simp] theorem definiteColumnCount_one {k : ℕ} (hk : k ≠ 1) (step m a first tail : ℕ) :
    definiteColumnCount k step m a first tail 1 = a := by
  rw [definiteColumnCount_def, ite_eq_left rfl, add_eq_left]
  refine sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hk (by simpa using h.symm)
  · rcases Nat.eq_zero_or_pos step with rfl | hs
    · exact hk (by simpa using h.symm)
    · have := Nat.le_mul_of_pos_left (2 * step) hj
      omega

/-- For positive half-increment `step`, `u < m`, and starting rank `k + u * (2 * step) ≠ 1`,
the multiplicity at the `u`-th starting rank is `first` if `u = 0` and `tail` otherwise. -/
theorem definiteColumnCount_startRank {k step m u : ℕ} (h1 : k + u * (2 * step) ≠ 1)
    (hs : 0 < step) (hu : u < m) (a first tail : ℕ) :
    definiteColumnCount k step m a first tail (k + u * (2 * step)) =
      if u = 0 then first else tail := by
  rw [definiteColumnCount_def, ite_eq_right h1, zero_add, sum_eq_single u]
  · rw [ite_eq_left rfl]
  · intro r _ hne
    refine ite_eq_right fun heq ↦ hne ?_
    exact (Nat.mul_right_cancel (by omega : 0 < 2 * step) (Nat.add_left_cancel heq)).symm
  · exact fun hnot ↦ (hnot (mem_range.mpr hu)).elim

/-- Adding one step does not change the multiplicity at any height other than the new starting
rank `k + m * (2 * step)`. -/
theorem definiteColumnCount_succ_of_ne {k step m h : ℕ} (hh : h ≠ k + m * (2 * step))
    (a first tail : ℕ) :
    definiteColumnCount k step (m + 1) a first tail h =
      definiteColumnCount k step m a first tail h := by
  rw [definiteColumnCount_def, definiteColumnCount_def, sum_range_succ, ← add_assoc,
    ite_eq_right hh, add_zero]

/-- Increasing the numbers of columns at the first and subsequent ranks increases every
column multiplicity, as does increasing the extra height-one count. -/
theorem definiteColumnCount_mono {k step m a a' first first' tail tail' : ℕ}
    (ha : a ≤ a') (hfirst : first ≤ first') (htail : tail ≤ tail') (h : ℕ) :
    definiteColumnCount k step m a first tail h ≤
      definiteColumnCount k step m a' first' tail' h := by
  simp only [definiteColumnCount_def]
  refine add_le_add (by split <;> simp_all) (sum_le_sum fun j _ ↦ ?_)
  split
  · split <;> assumption
  · exact le_rfl

/-- Above the last starting rank only the extra height-one columns can contribute. -/
theorem definiteColumnCount_of_gt_lastRank {k step m h : ℕ}
    (hgt : k + m * (2 * step) < h) (a first tail : ℕ) :
    definiteColumnCount k step (m + 1) a first tail h = if h = 1 then a else 0 := by
  rw [definiteColumnCount_def, add_eq_left]
  refine sum_eq_zero fun j hj ↦ ite_eq_right ?_
  exact ne_of_gt (lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hj))) _) hgt)

/-- Without extra height-one columns, the multiplicity one below a positive final rank is zero.
At zero increment the starting ranks equal the final rank; otherwise all are at least two below. -/
@[simp] theorem definiteColumnCount_pred_finalRank {k step m : ℕ}
    (hrank : 0 < k + (m + 1) * (2 * step)) (first tail : ℕ) :
    definiteColumnCount k step (m + 1) 0 first tail (k + (m + 1) * (2 * step) - 1) = 0 := by
  rcases Nat.eq_zero_or_pos step with rfl | hs
  · simp only [Nat.mul_zero, add_zero] at hrank ⊢
    have hk : k - 1 ≠ k := by omega
    simp [definiteColumnCount_def, hk]
  have hlast : k + m * (2 * step) < k + (m + 1) * (2 * step) - 1 := by
    rw [Nat.add_mul m 1, one_mul, ← add_assoc]
    omega
  rw [definiteColumnCount_of_gt_lastRank hlast, ite_self]

/-- Count all columns of the top weight, not their boxes. Every starting rank of a lift
lies strictly between zero and the final rank. -/
@[simp] theorem sum_definiteColumnCount {k step : ℕ} (hk : 0 < k) (hs : 0 < step)
    (m a first tail : ℕ) :
    ∑ h ∈ Ioo 0 (k + (m + 1) * (2 * step)), definiteColumnCount k step (m + 1) a first tail h =
      a + first + m * tail := by
  have hrank : 1 < k + (m + 1) * (2 * step) := by rw [Nat.succ_mul]; omega
  simp_rw [definiteColumnCount_def]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_Ioo.mpr ⟨by decide, hrank⟩), sum_comm]
  have hmem (j : ℕ) (hj : j ∈ range (m + 1)) :
      k + j * (2 * step) ∈ Ioo 0 (k + (m + 1) * (2 * step)) := by
    refine mem_Ioo.mpr ⟨by omega, Nat.add_lt_add_left ?_ _⟩
    exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) (by omega)
  simp_rw [sum_ite_eq']
  rw [sum_congr rfl (fun j hj ↦ ite_eq_left (hmem j hj)), sum_range_succ']
  simp [add_assoc, add_comm]

/-- The highest weight at the top of a chain of `m + 1` definite theta lifts, with determinant
shift `e`. Here `step` is half the rank increment, `g` is the half-gap, and `κ₁` is the first
lift weight. -/
def definiteTopWeight (k step m a g κ₁ : ℕ) (e : ℤ) :
    Fin (k + (m + 1) * (2 * step) - 1 + 1) → ℤ :=
  let c := definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step))
  fun i ↦ columnHighestWeight (k + (m + 1) * (2 * step) - 1 + 1) c e i

/-- The corank-one highest weight obtained by keeping `g - step` columns at each starting
rank and shortening the other columns by one. Its determinant shift is `e`. -/
def definiteBottomWeight (k step m a g κ₁ : ℕ) (e : ℤ) :
    Fin (k + (m + 1) * (2 * step) - 1) → ℤ :=
  let c := definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step))
  let kept := definiteColumnCount k step (m + 1) 0 (g - step) (g - step)
  fun i ↦ columnHighestWeight (k + (m + 1) * (2 * step) - 1) (branchColumnCount c kept) e i

/-- Entries of the top weight are read from the original definite column counts. -/
theorem definiteTopWeight_apply (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1 + 1)) :
    definiteTopWeight k step m a g κ₁ e i =
      columnHighestWeight (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step))) e i := (rfl)

/-- Entries of the bottom weight are read from the kept and shortened columns. -/
theorem definiteBottomWeight_apply (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1)) :
    definiteBottomWeight k step m a g κ₁ e i =
      columnHighestWeight (k + (m + 1) * (2 * step) - 1)
        (branchColumnCount
          (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
          (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))) e i := (rfl)

/-- The definite weights interlace if the prescribed kept columns fit within the top weight
at every positive column height below the top rank. The bound `k / 2 + g ≤ κ₁` suffices
by `definiteColumnCount_mono`, but when `k = 1` extra height-one columns can also cover
kept columns at the first starting rank. -/
theorem interlaces_definiteTopWeight_definiteBottomWeight (k step m a g κ₁ : ℕ) (e : ℤ)
    (hle : ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h) :
    Interlaces (definiteBottomWeight k step m a g κ₁ e)
      (definiteTopWeight k step m a g κ₁ e) := by
  let n := k + (m + 1) * (2 * step) - 1
  let c := definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step))
  let kept := definiteColumnCount k step (m + 1) 0 (g - step) (g - step)
  have hinter := interlaces_succ_iff.mp
    (interlaces_columnHighestWeight_branchColumnCount (n := n) (c := c) (kept := kept) hle e)
  refine interlaces_succ_iff.mpr fun i ↦ ?_
  have hi := i.isLt
  have hkept : kept n = 0 := definiteColumnCount_pred_finalRank (by omega) _ _
  simp only [definiteTopWeight_apply, definiteBottomWeight_apply]
  simpa only [hkept, Nat.cast_zero, add_zero] using hinter i

/-- The exponent of the last diagonal coordinate in definite branching: the difference of the
sums of the two weights with the determinant shift from the last lift. -/
def definiteBranchExponent (k step m a g κ₁ : ℕ) : ℤ :=
  let e : ℤ := (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))
  (∑ i, definiteTopWeight k step m a g κ₁ e i) - ∑ i, definiteBottomWeight k step m a g κ₁ e i

/-- The definite branching exponent is the difference of the top and bottom weight sums. -/
theorem definiteBranchExponent_def (k step m a g κ₁ : ℕ) :
    definiteBranchExponent k step m a g κ₁ =
      (∑ i, definiteTopWeight k step m a g κ₁
        ((k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))) i) -
      ∑ i, definiteBottomWeight k step m a g κ₁
        ((k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))) i := (rfl)

/-- The branching exponent for the last diagonal coordinate is `a - (m + 1) * g`. -/
theorem definiteBranchExponent_eq {k step g κ₁ : ℕ} (hk : 0 < k) (hs : 0 < step)
    (hg : step ≤ g) (hκ : k / 2 + g ≤ κ₁) (m a : ℕ) :
    definiteBranchExponent k step m a g κ₁ = (a : ℤ) - (m + 1 : ℤ) * g := by
  let n := k + (m + 1) * (2 * step) - 1
  let c := definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step))
  let kept := definiteColumnCount k step (m + 1) 0 (g - step) (g - step)
  let e : ℤ := (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))
  have hle (h : ℕ) : kept h ≤ c h :=
    definiteColumnCount_mono (Nat.zero_le a) (by omega) (by omega) h
  have hrank : 0 < k + (m + 1) * (2 * step) := by omega
  have hn : kept n = 0 := definiteColumnCount_pred_finalRank hrank _ _
  have hn' : n + 1 = k + (m + 1) * (2 * step) := by dsimp only [n]; omega
  have hsum := sum_columnHighestWeight_sub_sum_branchColumnCount
    (n := n) (fun h _ ↦ hle h) e
  rw [hn, Nat.cast_zero, add_zero] at hsum
  simp only [definiteBranchExponent_def, definiteTopWeight_apply, definiteBottomWeight_apply]
  rw [hsum, hn']
  simp only [Nat.cast_sub (hle _), sum_sub_distrib, ← Nat.cast_sum]
  dsimp only [c, kept, e]
  rw [sum_definiteColumnCount hk hs, sum_definiteColumnCount hk hs]
  have hκ' : k / 2 + step ≤ κ₁ := by omega
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zero_add,
    Nat.cast_sub hg, Nat.cast_sub hκ']
  push_cast
  ring

/-! ## Reading consecutive weights from lift diagrams

Here `step` is half the rank increment, whereas `liftDiagram` takes the full increment.
The base weight `κ` corresponds to first lift weight `κ + 3 * g`. -/

/-- The columns of a chain of `j + 1` lifts give the rows of the diagram at step `j`.
The sum stops at the old rank, including columns of full height there. -/
theorem rowLen_liftDiagram_eq_sum_definiteColumnCount (k step j a κ g i : ℕ) :
    (liftDiagram k (2 * step) j a κ g).rowLen i =
      ∑ h ∈ Ioc i (k + j * (2 * step)),
        definiteColumnCount k step (j + 1) a (κ + 3 * g - (k / 2 + step)) (2 * (g - step)) h := by
  by_cases hi : i < k + j * (2 * step)
  · refine rowLen_liftDiagram_eq_sum_Ioc ⟨i, hi⟩ fun h _ ↦ ?_
    rw [definiteColumnCount_def, sum_range_succ']
    rw [Nat.add_mul_div_left k step (by decide : 0 < 2), Nat.mul_sub]
    simp [add_assoc, add_comm]
  rw [rowLen_liftDiagram_eq_zero (le_of_not_gt hi), Ioc_eq_empty hi, sum_empty]

/-- For positive current rank and positive half-increment, the lift diagram at step `j` is the
column diagram built from the definite column counts of `j + 1` lifts up to the next rank. -/
theorem liftDiagram_eq_ofColCounts {k step j : ℕ}
    (hr : 0 < k + j * (2 * step)) (hs : 0 < step) (a κ g : ℕ) :
    liftDiagram k (2 * step) j a κ g =
      YoungDiagram.ofColCounts (k + (j + 1) * (2 * step))
        (definiteColumnCount k step (j + 1) a (κ + 3 * g - (k / 2 + step)) (2 * (g - step))) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have hlt : k + j * (2 * step) < k + (j + 1) * (2 * step) := by
    rw [Nat.add_mul j 1, one_mul]
    omega
  rw [YoungDiagram.rowLen_ofColCounts, rowLen_liftDiagram_eq_sum_definiteColumnCount]
  refine sum_subset (Ioc_subset_Ioo_right hlt) fun h hh hout ↦ ?_
  have hgt : k + j * (2 * step) < h :=
    lt_of_not_ge fun hle ↦ hout (mem_Ioc.mpr ⟨(mem_Ioo.mp hh).1, hle⟩)
  have hne : h ≠ 1 := by omega
  rw [definiteColumnCount_of_gt_lastRank hgt, ite_eq_right hne]

/-- The weight after a lift is the diagram extended by zero and shifted by the determinant
exponent `e`. For the chain this exponent is the previous half-rank minus the lift weight. -/
theorem definiteTopWeight_eq_rowLen_liftDiagram {k step j : ℕ}
    (hr : 0 < k + j * (2 * step)) (hs : 0 < step) (a κ g : ℕ) (e : ℤ)
    (i : Fin (k + (j + 1) * (2 * step) - 1 + 1)) :
    definiteTopWeight k step j a g (κ + 3 * g) e i =
      (liftDiagram k (2 * step) j a κ g).rowLen i + e := by
  have hn : 0 < k + (j + 1) * (2 * step) := by
    rw [Nat.add_mul j 1, one_mul]
    omega
  rw [definiteTopWeight_apply, columnHighestWeight_def, liftDiagram_eq_ofColCounts hr hs,
    YoungDiagram.rowLen_ofColCounts, Nat.cast_sum, add_comm]
  simp only [Nat.sub_add_cancel hn]

/-- On the old rows, the next diagram is the current weight plus the next lift weight
minus half the next rank. Here `w` is the current lift weight, so the next is `w + 2g`. -/
theorem rowLen_liftDiagram_succ_eq_definiteTopWeight {k step j g : ℕ}
    (hs : 0 < step) (hg : step ≤ g) (a κ : ℕ) (w : ℤ)
    (i : Fin (k + (j + 1) * (2 * step) - 1 + 1)) :
    ((liftDiagram k (2 * step) (j + 1) a κ g).rowLen i : ℤ) =
      definiteTopWeight k step j a g (κ + 3 * g) (((k + j * (2 * step)) / 2 : ℕ) - w) i +
        (w + 2 * g) - (((k + (j + 2) * (2 * step)) / 2 : ℕ) : ℤ) := by
  have hi : i.val < k + (j + 1) * (2 * step) := by
    have hn : 0 < k + (j + 1) * (2 * step) := by positivity
    exact lt_of_lt_of_eq i.isLt (Nat.sub_add_cancel hn)
  by_cases hr : 0 < k + j * (2 * step)
  · rw [definiteTopWeight_eq_rowLen_liftDiagram hr hs, rowLen_liftDiagram_succ hr hi]
    rw [Nat.add_mul j 2]
    omega
  -- At rank zero the first diagram is empty, but the weight still counts height one.
  obtain rfl : k = 0 := by omega
  obtain rfl : j = 0 := by
    by_contra! hj
    exact hr (by positivity)
  rw [rowLen_liftDiagram 0 (2 * step) 1 a κ g ⟨i, hi⟩, definiteTopWeight_apply,
    columnHighestWeight_def]
  simp only [zero_add, zero_mul, one_mul] at hi ⊢
  have hstep : 1 < 2 * step := by omega
  simp [definiteColumnCount_def, hi, Nat.sub_add_cancel hstep.le,
    sum_add_distrib, sum_ite_eq', mem_Ioo, hstep, Nat.cast_ite]
  split_ifs <;> omega

/-! ## The Young diagrams of the definite weights -/

/-- The Young diagram of the top weight of a chain of `m + 1` definite theta lifts: it has the
definite column counts of `definiteTopWeight` as columns of height `h` below the top rank. -/
def definiteTopDiagram (k step m a g κ₁ : ℕ) : YoungDiagram :=
  YoungDiagram.ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
    (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))

/-- The top diagram is the diagram of the definite column counts of `definiteTopWeight`. -/
theorem definiteTopDiagram_def (k step m a g κ₁ : ℕ) :
    definiteTopDiagram k step m a g κ₁ =
      YoungDiagram.ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step))) := (rfl)

/-- The Young diagram of the bottom weight: it has the kept and shortened column counts of
`definiteBottomWeight` as columns of height `h` below the corank-one rank. -/
def definiteBottomDiagram (k step m a g κ₁ : ℕ) : YoungDiagram :=
  YoungDiagram.ofColCounts (k + (m + 1) * (2 * step) - 1)
    (branchColumnCount
      (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
      (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)))

/-- The bottom diagram is the diagram of the kept and shortened column counts of
`definiteBottomWeight`. -/
theorem definiteBottomDiagram_def (k step m a g κ₁ : ℕ) :
    definiteBottomDiagram k step m a g κ₁ =
      YoungDiagram.ofColCounts (k + (m + 1) * (2 * step) - 1)
        (branchColumnCount
          (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
          (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))) := (rfl)

/-- The row `i` of the top diagram counts the top columns of height above `i`. -/
@[simp]
theorem rowLen_definiteTopDiagram (k step m a g κ₁ i : ℕ) :
    (definiteTopDiagram k step m a g κ₁).rowLen i =
      ∑ h ∈ Ioo i (k + (m + 1) * (2 * step) - 1 + 1),
        definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h := by
  rw [definiteTopDiagram_def, YoungDiagram.rowLen_ofColCounts]

/-- The row `i` of the bottom diagram counts the kept and shortened columns of height above `i`. -/
@[simp]
theorem rowLen_definiteBottomDiagram (k step m a g κ₁ i : ℕ) :
    (definiteBottomDiagram k step m a g κ₁).rowLen i =
      ∑ h ∈ Ioo i (k + (m + 1) * (2 * step) - 1),
        branchColumnCount
          (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
          (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)) h := by
  rw [definiteBottomDiagram_def, YoungDiagram.rowLen_ofColCounts]

/-- The top weight with determinant shift `e` is the top diagram twisted by `e`. -/
theorem definiteTopWeight_eq_rowLen_definiteTopDiagram (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1 + 1)) :
    definiteTopWeight k step m a g κ₁ e i = (definiteTopDiagram k step m a g κ₁).rowLen i + e := by
  rw [definiteTopWeight_apply, columnHighestWeight_eq_rowLen_ofColCounts, definiteTopDiagram_def]

/-- The bottom weight with determinant shift `e` is the bottom diagram twisted by `e`. -/
theorem definiteBottomWeight_eq_rowLen_definiteBottomDiagram (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1)) :
    definiteBottomWeight k step m a g κ₁ e i =
      (definiteBottomDiagram k step m a g κ₁).rowLen i + e := by
  rw [definiteBottomWeight_apply, columnHighestWeight_eq_rowLen_ofColCounts,
    definiteBottomDiagram_def]

/-- The determinant shift of the last of `m + 1` definite lifts: the floor of half the rank
`k + 2 m step` before the lift minus the last lift weight `κ₁ + 2 m g`. -/
def definiteShift (k step m g κ₁ : ℕ) : ℤ :=
  (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))

/-- The determinant shift is `⌊k / 2⌋ + m step - (κ₁ + 2 m g)`: the floor of half the old rank
minus the last lift weight. -/
theorem definiteShift_def (k step m g κ₁ : ℕ) :
    definiteShift k step m g κ₁ =
      (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ))) := (rfl)

/-- Without extra height-one columns, a definite column count vanishes below the initial rank. -/
theorem definiteColumnCount_zero_of_lt {k step M first tail h : ℕ} (hh : h < k) :
    definiteColumnCount k step M 0 first tail h = 0 := by
  rw [definiteColumnCount_def, ite_self, zero_add]
  exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hj ↦ by omega

/-- At a positive height `k ≤ h < k + (m + 1) * (2 * step) - 1`, the bottom column count is at
most `3 * (g - step)`. -/
theorem branchColumnCount_definite_le {k step m a g κ₁ h : ℕ} (hk : k ≤ h) (hh : 0 < h)
    (hlt : h < k + (m + 1) * (2 * step) - 1) :
    branchColumnCount
        (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)) h ≤
      3 * (g - step) := by
  -- if `step = 0` the height range is empty; otherwise `j ↦ k + j * (2 * step)` is injective, so
  -- at most one lift keeps `g - step` columns at `h` and at most one shortens `2 * (g - step)` at
  -- `h + 1` (the first lift and the height-one columns lie too low)
  have hstep : 0 < step := by
    by_contra hs
    have : step = 0 := by omega
    subst this
    omega
  rw [branchColumnCount_def]
  refine (Nat.add_le_add_left (Nat.sub_le _ _) _).trans ?_
  have h1 : h + 1 ≠ 1 := by omega
  simp only [definiteColumnCount_def, h1, ↓reduceIte, ite_self, zero_add]
  have hsum (t B : ℕ) (f : ℕ → ℕ) (hf : ∀ j ∈ range (m + 1), t = k + j * (2 * step) → f j ≤ B) :
      ∑ j ∈ range (m + 1), (if t = k + j * (2 * step) then f j else 0) ≤ B := by
    calc ∑ j ∈ range (m + 1), (if t = k + j * (2 * step) then f j else 0)
        ≤ ∑ j ∈ range (m + 1), (if t = k + j * (2 * step) then B else 0) :=
          sum_le_sum fun j hj ↦ by split_ifs with htj <;> [exact hf j hj htj; exact le_rfl]
      _ ≤ B := by
          rw [sum_ite_zero _ _ fun i _ j _ hi hj ↦
            Nat.eq_of_mul_eq_mul_right (m := 2 * step) (by omega) (by omega)]
          split_ifs <;> simp
  calc _ ≤ (g - step) + 2 * (g - step) :=
        add_le_add (hsum h (g - step) _ fun _ _ _ ↦ le_rfl)
          (hsum (h + 1) (2 * (g - step)) _ fun j _ hj ↦ by
            split_ifs with hj0
            · subst hj0; rw [zero_mul] at hj; omega
            · exact le_rfl)
    _ = 3 * (g - step) := by ring

/-- The row `i` of the bottom diagram is the row `i + 1` of the diagram of the shortened columns
plus the row `i` of the diagram of the kept columns. -/
theorem rowLen_definiteBottomDiagram_eq_dropRows (k step m a g κ₁ i : ℕ) :
    (definiteBottomDiagram k step m a g κ₁).rowLen i =
      ((YoungDiagram.ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).dropRows 1).rowLen i +
      (YoungDiagram.ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
  rw [rowLen_definiteBottomDiagram, YoungDiagram.rowLen_dropRows, YoungDiagram.rowLen_ofColCounts,
    YoungDiagram.rowLen_ofColCounts, add_comm 1 i]
  simp only [branchColumnCount_def, sum_add_distrib]
  rw [add_comm]
  congr 1
  · simpa only [Ico_add_one_left_eq_Ioo] using sum_Ico_add' (fun h ↦
      definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h -
        definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h) (i + 1)
          (k + (m + 1) * (2 * step) - 1) 1
  · refine sum_subset (Ioo_subset_Ioo_right (Nat.le_succ _)) fun h hh hout ↦ ?_
    -- the extra height is the bottom rank, which lies above `i`, so the final rank is positive
    simp only [mem_Ioo] at hh hout
    obtain rfl : h = k + (m + 1) * (2 * step) - 1 := by omega
    exact definiteColumnCount_pred_finalRank (by omega) _ _

/-- The explicit bound `c * (N * (N * B))` for the cells counted in the norm bound of a branching
map, with `c` the number of places, `N = k + (m + 1) * (2 * step) - 1` the bottom rank and
`B = 3 * (g - step)` the bound for the bottom column counts at the positive heights
`k ≤ h < N`. -/
def branchingCellBound (c k step m g : ℕ) : ℕ :=
  c * ((k + (m + 1) * (2 * step) - 1) *
    ((k + (m + 1) * (2 * step) - 1) * (3 * (g - step))))

/-- The cell bound is `c * (N * (N * B))`, `N` the bottom rank and `B = 3 * (g - step)` the
column bound. -/
theorem branchingCellBound_def (c k step m g : ℕ) :
    branchingCellBound c k step m g = c * ((k + (m + 1) * (2 * step) - 1) *
      ((k + (m + 1) * (2 * step) - 1) * (3 * (g - step)))) := (rfl)

/-- **Explicit bound for the norm count.** Summed over the places, at most
`branchingCellBound |Φ| k step m g` cells of the bottom diagrams lie in columns of height
`k ≤ h < N`, `N = k + (m + 1) * (2 * step) - 1` the bottom rank. -/
theorem sum_card_filter_cells_definiteBottomDiagram_le {Φ : Type*} [Fintype Φ]
    (k step m g : ℕ) (a κ₁ : Φ → ℕ) :
    ∑ τ, ((definiteBottomDiagram k step m (a τ) g (κ₁ τ)).cells.filter fun x ↦
        k ≤ (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).colLen x.2 ∧
          (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).colLen x.2 <
            k + (m + 1) * (2 * step) - 1).card ≤
      branchingCellBound (Fintype.card Φ) k step m g := by
  rw [branchingCellBound_def, ← smul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun τ _ ↦ ?_
  rw [definiteBottomDiagram_def]
  exact YoungDiagram.card_filter_cells_ofColCounts_le fun h hk hh hlt ↦
    branchColumnCount_definite_le hk hh hlt

end TauCeti.ThetaLift
