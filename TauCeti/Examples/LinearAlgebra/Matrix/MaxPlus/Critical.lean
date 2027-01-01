/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Matrix.MaxPlus.Eigenvalue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the critical graph and the eigenspace

Max-plus matrices over `ℝ` that test the theorems on the critical graph and the eigenspace:
`Matrix.kleenePlus_apply_self_eq_zero_iff`, `Matrix.isCriticalCycle_of_isCriticalArc`,
`Matrix.walkWeight_eq_of_isCriticalArc`, `Matrix.eq_sup_kleenePlus_of_isEigenpair`,
`Matrix.isEigenpair_kleenePlus_col` and `Matrix.kleenePlus_col_eq_of_reflTransGen`.

* `bcoqExample = [[0, 0, ε, ε], [-1, -2, ε, ε], [ε, -1, -1, 0], [ε, ε, 0, 0]]` is the matrix
  of Baccelli, Cohen, Olsder and Quadrat, Example 3.95, with their indices `1, 2, 3, 4` written
  `0, 1, 2, 3`. Arcs follow `Matrix.IsCriticalArc`: the entry `A i j` is the arc `i → j`, while
  the book draws `j → i`. The maximum cycle mean is `0`, the critical arcs are `0 → 0`, `2 → 3`,
  `3 → 2` and `3 → 3`, and the critical nodes are `0`, `2` and `3`. The Kleene plus is the
  matrix of their Example 3.102. The closed walk `2 → 3 → 3 → 2` of critical arcs is critical,
  while `0 → 1 → 0` has weight `-1`. The walks `0` and `0 → 1 → 0` have the same ends and
  different weights, and the second uses the non-critical arc `0 → 1`. The eigenvector
  `(0, -1, -2, -2)` of the book, p. 144, is the maximum of the critical columns of the Kleene plus
  at `0`, `2` and `3`, shifted by its entries there. The columns at `2` and `3` coincide, while the
  column at `0` is not a shift of them. The powers are constant from the exponent `3` on, so the
  critical cyclicity is `1` (`Matrix.criticalCyclicity_dvd`), as the gcds `1` of the two critical
  components predict.
* `singleCriticalLoop = [[-2, -2], [-2, 0]]` is irreducible with maximum cycle mean `0` and the
  single critical node `1`. The column of its Kleene plus at the non-critical node `0` is not an
  eigenvector, so the criticality hypothesis of `Matrix.isEigenpair_kleenePlus_col` is needed.
* `diagTwo 0 1 = diag(0, 1)` has the eigenpair `(0, (0, ε))` and the single critical node `1`,
  at which the eigenvector is `⊥`, so the combination of critical columns is `(ε, ε)`. The
  normalization of the maximum cycle mean to `0` is needed in
  `Matrix.eq_sup_kleenePlus_of_isEigenpair`.
* The loop `(3)` has the critical arc `0 → 0`, and the walks `0 → 0` and `0 → 0 → 0` of critical
  arcs have the weights `3` and `6`: the normalization is needed in
  `Matrix.walkWeight_eq_of_isCriticalArc` as well.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Example 3.95, p. 143, the eigenvector of
  p. 144, and Example 3.102, p. 146.
-/

public section

namespace TauCeti.MaxPlus.Examples

open Matrix Finset

/-! ### The matrix of Baccelli, Cohen, Olsder and Quadrat -/

/-- The matrix `[[0, 0, ε, ε], [-1, -2, ε, ε], [ε, -1, -1, 0], [ε, ε, 0, 0]]` of Baccelli,
Cohen, Olsder and Quadrat, Example 3.95, with the indices shifted down by one. -/
def bcoqExample : Matrix (Fin 4) (Fin 4) (WithBot ℝ) :=
  !![0, 0, ⊥, ⊥;
    ((-1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ⊥, ⊥;
    ⊥, ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0;
    ⊥, ⊥, 0, 0]

/-- Unfolds `bcoqExample`. -/
theorem bcoqExample_def : bcoqExample =
    !![0, 0, ⊥, ⊥;
      ((-1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ⊥, ⊥;
      ⊥, ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0;
      ⊥, ⊥, 0, 0] :=
  (rfl)

/-- The second power of `bcoqExample`. -/
theorem mpPow_bcoqExample_two : mpPow bcoqExample 2 =
    !![0, 0, ⊥, ⊥;
      ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), ⊥, ⊥;
      ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), 0, 0;
      ⊥, ((-1 : ℝ) : WithBot ℝ), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpPow_succ, mpMul_apply, bcoqExample_def, Fin.univ_succ, ← WithBot.coe_zero,
      ← WithBot.coe_add] <;> norm_num

/-- The third power of `bcoqExample`. -/
theorem mpPow_bcoqExample_three : mpPow bcoqExample 3 =
    !![0, 0, ⊥, ⊥;
      ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), ⊥, ⊥;
      ((-2 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0, 0;
      ((-2 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0, 0] := by
  rw [mpPow_succ, mpPow_bcoqExample_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpMul_apply, bcoqExample_def, Fin.univ_succ, ← WithBot.coe_zero,
      ← WithBot.coe_add] <;> norm_num

/-- The fourth power of `bcoqExample` is its third power. -/
theorem mpPow_bcoqExample_four : mpPow bcoqExample 4 = mpPow bcoqExample 3 := by
  rw [mpPow_succ, mpPow_bcoqExample_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpMul_apply, bcoqExample_def, Fin.univ_succ, ← WithBot.coe_zero,
      ← WithBot.coe_add] <;> norm_num

/-- The Kleene plus of `bcoqExample`, the matrix of Baccelli, Cohen, Olsder and Quadrat,
Example 3.102. -/
theorem kleenePlus_bcoqExample : kleenePlus bcoqExample =
    !![0, 0, ⊥, ⊥;
      ((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), ⊥, ⊥;
      ((-2 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0, 0;
      ((-2 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ), 0, 0] := by
  have hI : Icc 1 (Fintype.card (Fin 4)) = {1, 2, 3, 4} := by decide
  ext i j
  rw [kleenePlus_apply, hI]
  simp only [sup_insert, sup_singleton, mpPow_one, mpPow_bcoqExample_four,
    mpPow_bcoqExample_three, mpPow_bcoqExample_two]
  fin_cases i <;> fin_cases j <;> simp [bcoqExample_def, ← WithBot.coe_zero]

/-- The vector `(0, -1, -2, -2)` is an eigenvector of `bcoqExample` for the eigenvalue `0`. -/
theorem isEigenpair_bcoqExample :
    bcoqExample.IsEigenpair 0
      ![0, ((-1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] := by
  refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;>
    norm_num [mpMulVec_apply, bcoqExample_def, Fin.univ_succ, ← WithBot.coe_zero,
      ← WithBot.coe_add]

/-- The maximum cycle mean of `bcoqExample` is `0`. -/
theorem isGreatest_cycleMeans_bcoqExample : IsGreatest bcoqExample.cycleMeans 0 :=
  isEigenpair_bcoqExample.isGreatest_cycleMeans fun i ↦ by fin_cases i <;> simp

/-- The critical nodes of `bcoqExample` are `0`, `2` and `3`: the diagonal of its Kleene plus is
`(0, -1, 0, 0)`. -/
theorem isCriticalNode_bcoqExample_iff {i : Fin 4} : bcoqExample.IsCriticalNode i ↔ i ≠ 1 := by
  rw [← kleenePlus_apply_self_eq_zero_iff isGreatest_cycleMeans_bcoqExample,
    kleenePlus_bcoqExample]
  fin_cases i <;> simp [← WithBot.coe_zero]

/-- The critical arcs of `bcoqExample` are `0 → 0`, `2 → 3`, `3 → 2` and `3 → 3`. The arcs
`0 → 1`, `1 → 0`, `1 → 1` and `2 → 1` meet the non-critical node `1`, and the loop `2 → 2` has
weight `-1`. -/
theorem isCriticalArc_bcoqExample_iff {i j : Fin 4} :
    bcoqExample.IsCriticalArc i j ↔
      i = 0 ∧ j = 0 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2 ∨ i = 3 ∧ j = 3 := by
  have h0 := isGreatest_cycleMeans_bcoqExample
  constructor
  · intro h
    have hi := isCriticalNode_bcoqExample_iff.mp (isCriticalNode_iff.mpr ⟨j, h⟩)
    have hj := isCriticalNode_bcoqExample_iff.mp
      (isCriticalNode_iff_exists_isCriticalArc.mpr ⟨i, h⟩)
    have hne := h.apply_ne_bot
    fin_cases i <;> fin_cases j <;> simp [bcoqExample_def] at hi hj hne ⊢
    -- The loop at `2` would be a critical closed walk of weight `-1`.
    have := cycleWeight_eq_zero_of_isCriticalArc h0 (fun _ : Fin 1 ↦ 2) fun _ ↦ h
    norm_num [bcoqExample_def] at this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isCriticalArc_of_apply_add_mpPow_nonneg h0.2 (l := 0) (by simp [bcoqExample_def])
    · exact isCriticalArc_of_apply_add_mpPow_nonneg h0.2 (l := 1) (by simp [bcoqExample_def])
    · exact isCriticalArc_of_apply_add_mpPow_nonneg h0.2 (l := 1) (by simp [bcoqExample_def])
    · exact isCriticalArc_of_apply_add_mpPow_nonneg h0.2 (l := 0) (by simp [bcoqExample_def])

/-- The closed walk `2 → 3 → 3 → 2` uses only critical arcs, so it is critical
(`Matrix.isCriticalCycle_of_isCriticalArc`). -/
theorem isCriticalCycle_bcoqExample_two_three_three : bcoqExample.IsCriticalCycle ![2, 3, 3] :=
  isCriticalCycle_of_isCriticalArc _ fun t ↦ isCriticalArc_bcoqExample_iff.mpr (by
    fin_cases t <;> decide)

/-- The critical closed walk `2 → 3 → 3 → 2` has weight `0 + 0 + 0 = 0`. -/
theorem cycleWeight_bcoqExample_two_three_three : bcoqExample.cycleWeight ![2, 3, 3] = 0 :=
  (isCriticalCycle_iff_cycleWeight_eq_zero isGreatest_cycleMeans_bcoqExample _).mp
    isCriticalCycle_bcoqExample_two_three_three

/-- The closed walk `0 → 1 → 0` has weight `-1`. -/
theorem cycleWeight_bcoqExample_zero_one : bcoqExample.cycleWeight ![0, 1] = ↑(-1 : ℝ) := by
  simp [cycleWeight_def, Fin.sum_univ_succ, bcoqExample_def, ← WithBot.coe_zero,
    ← WithBot.coe_add]

/-- The closed walk `0 → 1 → 0` is not critical: it uses the non-critical arc `0 → 1`. -/
theorem not_isCriticalCycle_bcoqExample_zero_one : ¬bcoqExample.IsCriticalCycle ![0, 1] := by
  rw [isCriticalCycle_iff_cycleWeight_eq_zero isGreatest_cycleMeans_bcoqExample,
    cycleWeight_bcoqExample_zero_one]
  norm_num [← WithBot.coe_zero]

/-- The walk of length `0` at `0` and the walk `0 → 1 → 0` have the same ends but the weights `0`
and `-1`: the criticality of the arcs is needed in `Matrix.walkWeight_eq_of_isCriticalArc`. -/
example : bcoqExample.walkWeight ![0] = 0 ∧ bcoqExample.walkWeight ![0, 1, 0] = ↑(-1 : ℝ) ∧
    ¬bcoqExample.IsCriticalArc 0 1 := by
  refine ⟨by simp, ?_, fun h ↦ by simpa using isCriticalArc_bcoqExample_iff.mp h⟩
  simp [walkWeight_def, Fin.sum_univ_succ, bcoqExample_def, ← WithBot.coe_zero,
    ← WithBot.coe_add]

/-- The eigenvector `(0, -1, -2, -2)` is the maximum of the columns of the Kleene plus at all
the critical nodes `0`, `2` and `3`, shifted by its entries `0`, `-2` and `-2` there, as
`Matrix.eq_sup_kleenePlus_of_isEigenpair` predicts. The terms at `2` and `3` coincide. -/
example :
    ![0, ((-1 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] =
      fun l ↦ max (max (kleenePlus bcoqExample l 0 + 0)
        (kleenePlus bcoqExample l 2 + ((-2 : ℝ) : WithBot ℝ)))
          (kleenePlus bcoqExample l 3 + ((-2 : ℝ) : WithBot ℝ)) := by
  ext l
  fin_cases l <;> simp [kleenePlus_bcoqExample, ← WithBot.coe_zero, ← WithBot.coe_add]

/-- The columns of the Kleene plus of `bcoqExample` at the critical nodes `0` and `2` are
eigenvectors for the eigenvalue `0` (`Matrix.isEigenpair_kleenePlus_col`). The first one is the
eigenvector `(0, -1, -2, -2)`. -/
example : bcoqExample.IsEigenpair 0 (fun l ↦ kleenePlus bcoqExample l 0) ∧
    bcoqExample.IsEigenpair 0 fun l ↦ kleenePlus bcoqExample l 2 :=
  ⟨isEigenpair_kleenePlus_col isGreatest_cycleMeans_bcoqExample
      (isCriticalNode_bcoqExample_iff.mpr (by decide)),
    isEigenpair_kleenePlus_col isGreatest_cycleMeans_bcoqExample
      (isCriticalNode_bcoqExample_iff.mpr (by decide))⟩

/-- The columns of the Kleene plus of `bcoqExample` at the critical nodes `2` and `3`, joined by
the critical arc `2 → 3`, coincide. -/
theorem kleenePlus_bcoqExample_col_three_eq_col_two (l : Fin 4) :
    kleenePlus bcoqExample l 3 = kleenePlus bcoqExample l 2 := by
  rw [kleenePlus_bcoqExample]
  fin_cases l <;> simp

/-- `Matrix.kleenePlus_col_eq_of_reflTransGen` applied to the critical arc `2 → 3` of
`bcoqExample` gives the same equality of columns, since the entry at `(2, 3)` is `0`. -/
example (l : Fin 4) :
    kleenePlus bcoqExample l 3 = kleenePlus bcoqExample l 2 + kleenePlus bcoqExample 2 3 :=
  kleenePlus_col_eq_of_reflTransGen isGreatest_cycleMeans_bcoqExample
    (isCriticalNode_bcoqExample_iff.mpr (by decide))
    (.single (isCriticalArc_bcoqExample_iff.mpr (by decide))) l

/-- The column of the Kleene plus of `bcoqExample` at the critical node `0` is not a shift of the
column at `2`, in either direction: its first entry is finite, theirs is `⊥`. The nodes `0` and
`2` are not joined by a walk of critical arcs. -/
theorem kleenePlus_bcoqExample_col_zero_ne (a : ℝ) :
    (∃ l, kleenePlus bcoqExample l 0 ≠ kleenePlus bcoqExample l 2 + a) ∧
      ∃ l, kleenePlus bcoqExample l 2 ≠ kleenePlus bcoqExample l 0 + a :=
  ⟨⟨0, by simp [kleenePlus_bcoqExample]⟩, ⟨0, by simp [kleenePlus_bcoqExample]⟩⟩

/-- The critical cyclicity of `bcoqExample` is `1`: its powers are constant from the exponent `3`
on, so `1` is an eventual period (`Matrix.criticalCyclicity_dvd`). -/
theorem criticalCyclicity_bcoqExample : bcoqExample.criticalCyclicity = 1 :=
  Nat.dvd_one.mp <| criticalCyclicity_dvd (p := 1) (μ := 0) <|
    Filter.eventually_atTop.mpr ⟨3, fun k hk ↦ by
      rw [bcoqExample.mpPow_add_eq_of_le mpPow_bcoqExample_four hk]
      ext
      simp⟩

/-! ### A matrix with a single critical node -/

/-- The matrix `[[-2, -2], [-2, 0]]`, whose only critical arc is the loop at `1`. -/
def singleCriticalLoop : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  !![((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ); ((-2 : ℝ) : WithBot ℝ), 0]

/-- Unfolds `singleCriticalLoop`. -/
theorem singleCriticalLoop_def : singleCriticalLoop =
    !![((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ); ((-2 : ℝ) : WithBot ℝ), 0] :=
  (rfl)

/-- The pattern of finite entries of `singleCriticalLoop` is irreducible: every entry is
finite. -/
theorem isIrreducible_mpPattern_singleCriticalLoop :
    singleCriticalLoop.mpPattern.IsIrreducible :=
  (isIrreducible_mpPattern_iff _).mpr fun i j ↦ ⟨1, one_pos, by
    fin_cases i <;> fin_cases j <;> simp [singleCriticalLoop_def]⟩

/-- The Kleene plus of `singleCriticalLoop` is the matrix itself: its square
`[[-4, -2], [-2, 0]]` is smaller entrywise. -/
theorem kleenePlus_singleCriticalLoop : kleenePlus singleCriticalLoop = singleCriticalLoop := by
  have hI : Icc 1 (Fintype.card (Fin 2)) = {1, 2} := by decide
  ext i j
  rw [kleenePlus_apply, hI]
  fin_cases i <;> fin_cases j <;>
    simp [mpPow_succ, mpMul_apply, singleCriticalLoop_def, Finset.univ_fin2, ← WithBot.coe_zero,
      ← WithBot.coe_add]

/-- The vector `(-2, 0)` is an eigenvector of `singleCriticalLoop` for the eigenvalue `0`. -/
theorem isEigenpair_singleCriticalLoop :
    singleCriticalLoop.IsEigenpair 0 ![((-2 : ℝ) : WithBot ℝ), 0] := by
  refine ⟨⟨1, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;>
    simp [mpMulVec_apply, singleCriticalLoop_def, Finset.univ_fin2, ← WithBot.coe_zero,
      ← WithBot.coe_add]

/-- The maximum cycle mean of `singleCriticalLoop` is `0`. -/
theorem isGreatest_cycleMeans_singleCriticalLoop : IsGreatest singleCriticalLoop.cycleMeans 0 :=
  isEigenpair_singleCriticalLoop.isGreatest_cycleMeans fun i ↦ by fin_cases i <;> simp

/-- The only critical node of `singleCriticalLoop` is `1`. -/
theorem isCriticalNode_singleCriticalLoop_iff {i : Fin 2} :
    singleCriticalLoop.IsCriticalNode i ↔ i = 1 := by
  rw [← kleenePlus_apply_self_eq_zero_iff isGreatest_cycleMeans_singleCriticalLoop,
    kleenePlus_singleCriticalLoop]
  fin_cases i <;> simp [singleCriticalLoop_def, ← WithBot.coe_zero]

/-- The column `(-2, -2)` of the Kleene plus of `singleCriticalLoop` at the non-critical node `0`
is not an eigenvector for the eigenvalue `0`: its image is `(-4, -2)`. So the criticality
hypothesis of `Matrix.isEigenpair_kleenePlus_col` is needed. -/
theorem not_isEigenpair_kleenePlus_singleCriticalLoop_col_zero :
    ¬singleCriticalLoop.IsEigenpair 0 fun l ↦ kleenePlus singleCriticalLoop l 0 := by
  intro h
  have h0 := h.apply_eq 0
  rw [kleenePlus_singleCriticalLoop] at h0
  simp [mpMulVec_apply, singleCriticalLoop_def, Finset.univ_fin2,
    ← WithBot.coe_zero, ← WithBot.coe_add] at h0

/-! ### The normalization hypotheses -/

/-- If `a < b`, the only critical node of `diagTwo a b` is `1`: a critical closed walk at `0`
would be the loop of mean `a`, below the maximum cycle mean `b`. -/
theorem isCriticalNode_diagTwo_iff {a b : ℝ} (hab : a < b) {i : Fin 2} :
    (diagTwo a b).IsCriticalNode i ↔ i = 1 := by
  have hb := isGreatest_cycleMeans_diagTwo hab.le
  constructor
  · intro hi
    by_contra hne
    obtain rfl : i = 0 := by fin_cases i <;> simp_all
    obtain ⟨j, hj⟩ := isCriticalNode_iff.mp hi
    obtain rfl : j = 0 := by
      by_contra hj0
      exact hj.apply_ne_bot (by fin_cases j <;> simp_all [diagTwo_def])
    -- The loop at `0` would be a critical closed walk, of mean `a`.
    obtain ⟨μ, hμ, hw⟩ := (isCriticalCycle_of_isCriticalArc (fun _ : Fin 1 ↦ (0 : Fin 2))
      fun _ ↦ hj).exists_isGreatest_cycleMeans
    rw [hμ.unique hb] at hw
    exact hab.ne (by simpa [diagTwo_def] using hw)
  · rintro rfl
    refine isCriticalNode_iff_exists_isCriticalCycle.mpr ⟨0, fun _ ↦ 1, ?_, 0, rfl⟩
    exact isCriticalCycle_of_cycleWeight_eq_nsmul hb.2 (by simp [diagTwo_def])

open Classical in
/-- The eigenvector `(0, ε)` of `diag(0, 1)` for the eigenvalue `0` is not the combination of the
critical columns of the Kleene plus: the only critical node is `1`, where the eigenvector is `⊥`.
The maximum cycle mean is `1`, so the normalization of the maximum cycle mean to `0` is needed in
`Matrix.eq_sup_kleenePlus_of_isEigenpair`. -/
example : (diagTwo 0 1).IsEigenpair 0 ![0, ⊥] ∧
    ![0, ⊥] ≠ fun l ↦ (univ.filter (diagTwo 0 1).IsCriticalNode).sup fun i ↦
      kleenePlus (diagTwo 0 1) l i + ![(0 : WithBot ℝ), ⊥] i := by
  refine ⟨isEigenpair_diagTwo_left 0 1, fun h ↦ ?_⟩
  have hfilter : univ.filter (diagTwo 0 1).IsCriticalNode = {1} := by
    ext i
    simp [isCriticalNode_diagTwo_iff zero_lt_one]
  simpa [hfilter] using congrFun h 0

/-- The loop of `(3)` is a critical arc. -/
theorem isCriticalArc_positiveLoop : positiveLoop.IsCriticalArc 0 0 :=
  isCriticalArc_iff.mpr ⟨0, fun _ ↦ 0, isCriticalCycle_of_cycleWeight_eq_nsmul
    (isEigenpair_positiveLoop.isGreatest_cycleMeans fun _ ↦ by simp).2 (by simp), 0, rfl, rfl⟩

/-- The walks `0 → 0` and `0 → 0 → 0` of `(3)` consist of critical arcs and have the same ends,
but their weights are `3` and `6`: the normalization of the maximum cycle mean to `0` is needed in
`Matrix.walkWeight_eq_of_isCriticalArc`. -/
example : positiveLoop.IsCriticalArc 0 0 ∧ positiveLoop.walkWeight ![0, 0] = 3 ∧
    positiveLoop.walkWeight ![0, 0, 0] = 6 := by
  refine ⟨isCriticalArc_positiveLoop, by simp [walkWeight_def], ?_⟩
  simp only [walkWeight_def, Fin.sum_univ_two]
  norm_num [← WithBot.coe_ofNat, ← WithBot.coe_add]

end TauCeti.MaxPlus.Examples
