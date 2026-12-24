/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Examples: small hard-margin problems

Samples on which the hard-margin support vector machine can be solved by hand. They exercise the
definitions `TauCeti.hardFeasible`, `TauCeti.IsHardMarginSolution`, `TauCeti.classDistance` and
`TauCeti.marginSet`, the equivalence with the maximum affine margin
(`TauCeti.existsUnique_isHardMarginSolution` and its companions), and the support-vector theorem
`TauCeti.isHardMarginSolution_iff_exists_isMarginMultiplier`, and show which hypotheses of those
results cannot be dropped.

* The points `1, 2` of `ℝ` labelled `1` and `-1` labelled `-1`. The constraints force `w ≥ 1`,
  the unique solution is `(1, 0)`, its margin is the points `1` and `-1`, and the class distance
  is `2`. Among the pairs with `|w| ≤ 1` the affine margin attains its largest value `1` only at
  `(1, 0)`; the pairs `(1, 1/2)` and `(1/2, 0)` have affine margin `1/2`. The multiplier vector of
  `(1, 0)` is unique, `(1/2, 0, 1/2)`.
* The condition `∑ i, α i * y i = 0` cannot be dropped from the converse of the support-vector
  theorem: on the same sample, `(2, -1)` is feasible with margin `{1}`, and `α = (2, 0, 0)`
  satisfies every other condition on a multiplier vector, yet `(2, -1)` is not a solution.
* Multiplier vectors need not be unique. In `ℝ²`, with `(1, 0), (1, 1)` labelled `1` and
  `(-1, 0), (-1, 1)` labelled `-1`, the solution is `((1, 0), 0)`, every point lies on its
  margin, and `(1/2, 0, 1/2, 0)` and `(0, 1/2, 0, 1/2)` are both multiplier vectors.
* A point repeated with opposite labels makes the problem infeasible, and the class distance is
  `0`. A point `0` imposes only a condition on the offset.
* Both labels are needed for uniqueness. With a single point labelled `1`, the problem is feasible
  while the class distance is `0`, and its solutions are the pairs `(0, b)` with `1 ≤ b`; the
  margin of `(0, 1)` is the whole sample and that of `(0, 2)` is empty, so the margin depends on
  the chosen solution.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.2) and Lemma 15.2, p. 204, and Theorem 15.8, p. 210.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, (5.5)–(5.7), pp. 81–82, and §5.2.2, (5.9)–(5.11), p. 83.
-/

public section

open Finset

namespace TauCeti.Examples.HardMargin

/-! ### Three points on the line -/

/-- The points `1, 2, -1` of `ℝ`. -/
abbrev lineX : Fin 3 → ℝ := ![1, 2, -1]

/-- The labels `1, 1, -1`. -/
abbrev lineY : Fin 3 → ℝ := ![1, 1, -1]

/-- The constraint values of `(w, b)` on the three-point sample are `w + b`, `2 * w + b` and
`w - b`; the second is at least `1` as soon as the other two are. -/
theorem mem_hardFeasible_line_iff {p : ℝ × ℝ} :
    p ∈ hardFeasible lineX lineY ↔ 1 ≤ p.1 + p.2 ∧ 1 ≤ p.1 - p.2 := by
  rw [mem_hardFeasible]
  constructor
  · intro h
    have h0 : 1 ≤ p.1 + p.2 := by simpa using h 0
    have h2 : p.2 + 1 ≤ p.1 := by simpa using h 2
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h2⟩ i
    fin_cases i <;> simp <;> linarith

/-- On the three-point sample every feasible pair has `1 ≤ w`: the first and third constraints
add up to `2 ≤ 2 * w`. -/
theorem one_le_fst_of_mem_hardFeasible_line {p : ℝ × ℝ} (hp : p ∈ hardFeasible lineX lineY) :
    1 ≤ p.1 := by
  obtain ⟨h0, h2⟩ := mem_hardFeasible_line_iff.1 hp
  linarith

/-- `(1, 0)` is feasible for the three-point sample. -/
theorem one_zero_mem_hardFeasible_line : ((1 : ℝ), (0 : ℝ)) ∈ hardFeasible lineX lineY :=
  mem_hardFeasible_line_iff.2 ⟨by norm_num, by norm_num⟩

/-- `(1, 0)` solves the hard-margin problem of the three-point sample: the least `|w|` is `1`. -/
theorem isHardMarginSolution_line_one_zero :
    IsHardMarginSolution lineX lineY ((1 : ℝ), (0 : ℝ)) := by
  refine isHardMarginSolution_iff.2 ⟨one_zero_mem_hardFeasible_line, fun q hq => ?_⟩
  have := one_le_fst_of_mem_hardFeasible_line hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos (by linarith)]
  exact this

/-- `(1, 0)` is the only solution of the hard-margin problem of the three-point sample. -/
theorem isHardMarginSolution_line_iff {p : ℝ × ℝ} :
    IsHardMarginSolution lineX lineY p ↔ p = (1, 0) :=
  ⟨fun h => (isHardMarginSolution_line_one_zero.unique h one_ne_zero).symm,
    fun h => h ▸ isHardMarginSolution_line_one_zero⟩

/-- Both labels occur in the three-point sample, so the results for labels `±1` apply. -/
theorem lineY_eq_one_or_eq_neg_one (i : Fin 3) : lineY i = 1 ∨ lineY i = -1 := by
  fin_cases i <;> simp

/-- The class distance of the three-point sample is `2`, the distance between the hulls `[1, 2]`
and `{-1}`. It follows from `‖w⋆‖ = 2 / δ` at the solution `(1, 0)`. -/
theorem classDistance_line : classDistance lineX lineY = 2 := by
  have h := isHardMarginSolution_line_one_zero.norm_fst_eq lineY_eq_one_or_eq_neg_one
    ⟨0, rfl⟩ ⟨2, rfl⟩
  rw [norm_one, eq_div_iff (classDistance_pos_of_mem_hardFeasible
    one_zero_mem_hardFeasible_line ⟨0, rfl⟩ ⟨2, rfl⟩).ne', one_mul] at h
  exact h

/-- The margin of `(1, 0)` consists of the points `1` and `-1`; the point `2` has the value `2`.
So each class has a point on the margin. -/
theorem marginSet_line_one_zero :
    marginSet lineX lineY ((1 : ℝ), (0 : ℝ)) = {0, 2} := by
  ext i
  fin_cases i <;> simp

/-- The affine margin of the three-point sample at `(w, b)` is the least of `w + b`, `2 * w + b`
and `w - b`. -/
theorem affineMargin_line (w b : ℝ) :
    affineMargin lineX lineY w b = min (w + b) (min (2 * w + b) (w - b)) := by
  refine le_antisymm ?_ (le_affineMargin_iff.2 fun i => ?_)
  · exact le_min ((affineMargin_le lineX lineY w b 0).trans_eq (by simp))
      (le_min ((affineMargin_le lineX lineY w b 1).trans_eq (by simp))
        ((affineMargin_le lineX lineY w b 2).trans_eq (by simp; ring)))
  · fin_cases i
    · exact (min_le_left _ _).trans_eq (by simp)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by simp)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by simp; ring)

/-- The solution `(1, 0)` has affine margin `1 = δ / 2`. -/
theorem affineMargin_line_one_zero : affineMargin lineX lineY 1 0 = 1 :=
  isHardMarginSolution_line_one_zero.affineMargin_eq_one lineY_eq_one_or_eq_neg_one
    ⟨0, rfl⟩ ⟨2, rfl⟩

/-- Among the pairs `(w, b)` with `|w| ≤ 1`, the affine margin of the three-point sample is
`δ / 2 = 1` exactly at `(1, 0)`, the solution divided by its weight norm. -/
theorem affineMargin_line_eq_one_iff {w b : ℝ} (hw : ‖w‖ ≤ 1) :
    affineMargin lineX lineY w b = 1 ↔ w = 1 ∧ b = 0 := by
  have h := isHardMarginSolution_line_one_zero.affineMargin_eq_iff lineY_eq_one_or_eq_neg_one
    ⟨0, rfl⟩ ⟨2, rfl⟩ (b := b) hw
  rw [classDistance_line] at h
  norm_num at h
  exact h

/-- The pair `(1, 1/2)` has affine margin `1/2`, attained at the point `-1`. -/
theorem affineMargin_line_one_half : affineMargin lineX lineY 1 (1 / 2) = 1 / 2 := by
  rw [affineMargin_line]
  norm_num

/-- The pair `(1/2, 0)` has affine margin `1/2`. -/
theorem affineMargin_line_half_zero : affineMargin lineX lineY (1 / 2) 0 = 1 / 2 := by
  rw [affineMargin_line]
  norm_num

/-- The multiplier vector of the solution `(1, 0)` is unique: it is `(1/2, 0, 1/2)`. The point
`2` is off the margin, and `α 0 + α 2 = 1`, `α 0 - α 2 = 0`. -/
theorem isMarginMultiplier_line_iff {α : Fin 3 → ℝ} :
    IsMarginMultiplier lineX lineY ((1 : ℝ), (0 : ℝ)) α ↔ α = ![1 / 2, 0, 1 / 2] := by
  rw [isMarginMultiplier_iff, marginSet_line_one_zero]
  constructor
  · rintro ⟨-, hm, hy, hw⟩
    have h1 : α 1 = 0 := by
      by_contra h
      simpa using hm 1 h
    simp [Fin.sum_univ_three, h1] at hy hw
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> simp_all
    · norm_num [Fin.sum_univ_three]
    · norm_num [Fin.sum_univ_three]

/-! ### The condition `∑ i, α i * y i = 0` in the converse -/

/-- The pair `(2, -1)` is feasible for the three-point sample, with constraint values `1, 3, 3`. -/
theorem two_neg_one_mem_hardFeasible_line : ((2 : ℝ), (-1 : ℝ)) ∈ hardFeasible lineX lineY :=
  mem_hardFeasible_line_iff.2 ⟨by norm_num, by norm_num⟩

/-- The margin of `(2, -1)` is the point `1` alone. -/
theorem marginSet_line_two_neg_one :
    marginSet lineX lineY ((2 : ℝ), (-1 : ℝ)) = {0} := by
  ext i
  fin_cases i <;> norm_num

/-- The feasible pair `(2, -1)` is not a solution of the three-point problem: `(1, 0)` is
feasible with a shorter weight vector. -/
theorem not_isHardMarginSolution_line_two_neg_one :
    ¬IsHardMarginSolution lineX lineY ((2 : ℝ), (-1 : ℝ)) := fun h => by
  have := isHardMarginSolution_line_iff.1 h
  norm_num at this

/-- The condition `∑ i, α i * y i = 0` cannot be dropped from the converse of the support-vector
theorem: the feasible pair `(2, -1)` is not a solution, while `α = (2, 0, 0)` is nonnegative,
vanishes off its margin and expands its weight `2` as `∑ i, (α i * y i) • x i`. -/
theorem exists_mem_hardFeasible_not_isHardMarginSolution :
    ∃ p ∈ hardFeasible lineX lineY, ∃ α : Fin 3 → ℝ, (∀ i, 0 ≤ α i) ∧
      (∀ i, α i ≠ 0 → i ∈ marginSet lineX lineY p) ∧ p.1 = ∑ i, (α i * lineY i) • lineX i ∧
      ¬IsHardMarginSolution lineX lineY p := by
  refine ⟨_, two_neg_one_mem_hardFeasible_line, ![2, 0, 0], fun i => ?_, fun i hi => ?_, ?_,
    not_isHardMarginSolution_line_two_neg_one⟩
  · fin_cases i <;> norm_num
  · rw [marginSet_line_two_neg_one]
    fin_cases i <;> simp_all
  · simp [Fin.sum_univ_three]

/-! ### Non-unique multiplier vectors in the plane -/

/-- The points `(1, 0), (1, 1), (-1, 0), (-1, 1)` of the Euclidean plane. -/
noncomputable abbrev planeX : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1, 1], !₂[-1, 0], !₂[-1, 1]]

/-- The labels `1, 1, -1, -1`. -/
abbrev planeY : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The weight vector `(1, 0)`. -/
noncomputable abbrev planeW : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Every point of the plane sample lies on the margin of `((1, 0), 0)`. -/
theorem marginSet_plane : marginSet planeX planeY (planeW, 0) = univ := by
  ext i
  simp only [mem_marginSet, mem_univ, iff_true, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

/-- `((1, 0), 0)` is feasible for the plane sample: every constraint value is `1`. -/
theorem planeW_zero_mem_hardFeasible : (planeW, (0 : ℝ)) ∈ hardFeasible planeX planeY := by
  refine mem_hardFeasible.2 fun i => ?_
  have hi : i ∈ marginSet planeX planeY (planeW, 0) := marginSet_plane ▸ mem_univ i
  exact (mem_marginSet.1 hi).ge

/-- The vector `(1/2, 0, 1/2, 0)` is a multiplier vector of `((1, 0), 0)` for the plane sample: it
charges the points `(1, 0)` and `(-1, 0)`, with opposite labels. -/
theorem isMarginMultiplier_plane_left :
    IsMarginMultiplier planeX planeY (planeW, 0) ![1 / 2, 0, 1 / 2, 0] := by
  refine isMarginMultiplier_iff.2 ⟨fun i => ?_, fun i _ => marginSet_plane ▸ mem_univ i, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]
  · ext j
    fin_cases j <;> norm_num [Fin.sum_univ_four]

/-- The vector `(0, 1/2, 0, 1/2)` is a multiplier vector of `((1, 0), 0)` for the plane sample: it
charges the points `(1, 1)` and `(-1, 1)`, with opposite labels. -/
theorem isMarginMultiplier_plane_right :
    IsMarginMultiplier planeX planeY (planeW, 0) ![0, 1 / 2, 0, 1 / 2] := by
  refine isMarginMultiplier_iff.2 ⟨fun i => ?_, fun i _ => marginSet_plane ▸ mem_univ i, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]
  · ext j
    fin_cases j <;> norm_num [Fin.sum_univ_four]

/-- `((1, 0), 0)` solves the hard-margin problem of the plane sample, by the converse of the
support-vector theorem. -/
theorem isHardMarginSolution_plane : IsHardMarginSolution planeX planeY (planeW, 0) :=
  isMarginMultiplier_plane_left.isHardMarginSolution planeW_zero_mem_hardFeasible

/-- Multiplier vectors are not unique: the solution `((1, 0), 0)` of the plane sample has the two
distinct multiplier vectors `(1/2, 0, 1/2, 0)` and `(0, 1/2, 0, 1/2)`. -/
theorem exists_isMarginMultiplier_plane_ne :
    ∃ α β, IsMarginMultiplier planeX planeY (planeW, 0) α ∧
      IsMarginMultiplier planeX planeY (planeW, 0) β ∧ α ≠ β := by
  refine ⟨_, _, isMarginMultiplier_plane_left, isMarginMultiplier_plane_right, fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

/-! ### Degenerate samples -/

section Degenerate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point repeated with opposite labels makes the hard-margin problem infeasible: the two
constraint values are negatives of each other. -/
theorem hardFeasible_dup_eq_empty (a : E) : hardFeasible ![a, a] ![1, -1] = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have h0 := mem_hardFeasible.1 hp 0
  have h1 := mem_hardFeasible.1 hp 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
  linarith

/-- A point repeated with opposite labels gives class distance `0`: the two hulls meet. -/
theorem classDistance_dup (a : E) : classDistance ![a, a] ![1, -1] = 0 := by
  rw [classDistance_def]
  exact Metric.infDist_zero_of_mem ⟨a, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩, a,
    subset_convexHull ℝ _ ⟨1, by simp, rfl⟩, sub_self a⟩

/-- A point `0` imposes only a condition on the offset: with `0` labelled `1` and `2` labelled
`-1` in `ℝ`, the pair `(-1, 1)` is feasible, with both constraint values equal to `1`. -/
theorem neg_one_one_mem_hardFeasible_zero_two :
    ((-1 : ℝ), (1 : ℝ)) ∈ hardFeasible ![(0 : ℝ), 2] ![1, -1] := by
  refine mem_hardFeasible.2 fun i => ?_
  fin_cases i <;> norm_num

/-- With a single point labelled `1`, the hard-margin solutions are exactly the pairs `(0, b)`
with `1 ≤ b`: the offset of a solution is not unique. -/
theorem isHardMarginSolution_single_iff (a : E) {p : E × ℝ} :
    IsHardMarginSolution ![a] ![1] p ↔ p.1 = 0 ∧ 1 ≤ p.2 := by
  have hfeas (q : E × ℝ) (hq : q.1 = 0) : q ∈ hardFeasible ![a] ![1] ↔ 1 ≤ q.2 := by
    simp [hq]
  constructor
  · intro h
    have h0 : p.1 = 0 := norm_le_zero_iff.1 <|
      (h.norm_le ((hfeas (0, 1) rfl).2 le_rfl)).trans_eq norm_zero
    exact ⟨h0, (hfeas p h0).1 h.mem_hardFeasible⟩
  · rintro ⟨h0, hb⟩
    refine isHardMarginSolution_iff.2 ⟨(hfeas p h0).2 hb, fun q _ => ?_⟩
    rw [h0, norm_zero]
    exact norm_nonneg _

/-- With a single point labelled `1`, the class distance is `0`, Mathlib's distance to the empty
set, although the hard-margin problem is feasible. -/
theorem classDistance_single (a : E) : classDistance ![a] ![1] = 0 := by
  have h : {i : Fin 1 | ![(1 : ℝ)] i = -1} = ∅ := by
    ext i
    fin_cases i
    norm_num
  rw [classDistance_def, h, Set.image_empty, convexHull_empty, Set.sub_empty,
    Metric.infDist_empty]

/-- With a single point labelled `1`, the margin of the solution `(0, 1)` is the whole sample. -/
theorem marginSet_single_zero_one (a : E) : marginSet ![a] ![1] ((0 : E), (1 : ℝ)) = univ := by
  ext i
  fin_cases i
  simp

/-- With a single point labelled `1`, the margin of the solution `(0, 2)` is empty: the margin
depends on the chosen solution. -/
theorem marginSet_single_zero_two (a : E) : marginSet ![a] ![1] ((0 : E), (2 : ℝ)) = ∅ := by
  ext i
  norm_num

end Degenerate

end TauCeti.Examples.HardMargin
