/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin

/-!
# Examples: hard-margin solutions, margins and multiplier vectors on small samples

Small samples on which the hard-margin problem, its margin set and its multiplier vectors can be
computed by hand.

* The sample `1, 2` labelled `1` and `-1` labelled `-1` in `ℝ`. A pair `(w, b)` is feasible exactly
  when `1 + |b| ≤ w`, so `(1, 0)` is the only solution. Its margin is `{1, -1}`: the point `2`
  has value `2`. The distance between the two hulls `[1, 2]` and `{-1}` is `2 = 2 / ‖1‖`. A pair
  `(w, b)` with `0 ≤ w` has affine margin `w - |b|`, so `(1, 0)` has affine margin `1`, while
  `(1, 1 / 2)` and `(1 / 2, 0)` have affine margin `1 / 2`. The only multiplier vector of `(1, 0)`
  is `(1 / 2, 0, 1 / 2)`.
* The condition `∑ i, α i * y i = 0` cannot be dropped from the converse of the support-vector
  theorem: on the same sample, `(2, -1)` is feasible with margin `{1}`, and `α = (2, 0, 0)` is
  nonnegative, vanishes off that margin and expands the weight `2`, yet `(2, -1)` is no solution.
* Multiplier vectors need not be unique. In `ℝ²`, with `(1, 0), (1, 1)` labelled `1` and
  `(-1, 0), (-1, 1)` labelled `-1`, the pair `((1, 0), 0)` has all four points on its margin, and
  both `(1 / 2, 0, 1 / 2, 0)` and `(0, 1 / 2, 0, 1 / 2)` are multiplier vectors of it. So it is a
  solution, by the converse of the support-vector theorem.
* Two points equal to the same vector `v`, labelled `1` and `-1`, make the problem infeasible, and
  the two hulls meet. A point `0` constrains only the offset: with `0` labelled `1` and `2`
  labelled `-1`, a pair `(w, b)` is feasible exactly when `1 ≤ b` and `2 * w + b ≤ -1`.
* A sample whose labels are all `1` has class distance `0`. For a nonempty such sample, the
  solutions are the `(0, b)` with `1 ≤ b`: the problem is feasible, but neither the offset of a
  solution nor its margin is determined, since `(0, 1)` has every point on its margin and `(0, 2)`
  none.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), (15.2), Lemma 15.2 and Theorem 15.8.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press (2018), (5.7) and §5.2.2.
-/

public section

open Finset

namespace TauCeti.Examples.HardMargin

/-! ### The sample `1, 2` labelled `1` and `-1` labelled `-1` -/

/-- On the sample `1, 2` labelled `1` and `-1` labelled `-1`, a pair `(w, b)` is feasible exactly
when `1 + |b| ≤ w`: the constraints at `1` and `-1` read `1 ≤ w + b` and `1 ≤ w - b`, and they
imply the constraint `1 ≤ 2 * w + b` at `2`. -/
theorem mem_hardFeasible_iff_one_add_abs_le {p : ℝ × ℝ} :
    p ∈ hardFeasible ![1, 2, -1] ![1, 1, -1] ↔ 1 + |p.2| ≤ p.1 := by
  simp only [mem_hardFeasible, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Real.inner_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h₁, -, h₃⟩
    rcases abs_cases p.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · intro h
    have := le_abs_self p.2
    have := neg_abs_le p.2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- On the sample `1, 2` labelled `1` and `-1` labelled `-1`, the only hard-margin solution is
`(1, 0)`. -/
theorem isHardMarginSolution_iff_eq_one_zero {p : ℝ × ℝ} :
    IsHardMarginSolution ![1, 2, -1] ![1, 1, -1] p ↔ p = (1, 0) := by
  have hsol : IsHardMarginSolution ![(1 : ℝ), 2, -1] ![1, 1, -1] (1, 0) := by
    refine isHardMarginSolution_iff.2
      ⟨by rw [mem_hardFeasible_iff_one_add_abs_le]; norm_num, fun q hq ↦ ?_⟩
    rw [mem_hardFeasible_iff_one_add_abs_le] at hq
    simp only [Real.norm_eq_abs, abs_one]
    exact hq.trans' (by linarith [abs_nonneg q.2]) |>.trans (le_abs_self q.1)
  exact ⟨fun hp ↦ (hsol.unique hp one_ne_zero).symm, fun h ↦ h ▸ hsol⟩

/-- The hull `[1, 2]` of the points labelled `1` is at distance `2` from the hull `{-1}` of the
points labelled `-1`. This is `2 / ‖w‖` for the solution `(1, 0)`. -/
theorem classDistance_eq_two : classDistance ![(1 : ℝ), 2, -1] ![1, 1, -1] = 2 := by
  have hy : ∀ i, ![(1 : ℝ), 1, -1] i = 1 ∨ ![(1 : ℝ), 1, -1] i = -1 := by
    simp [Fin.forall_fin_succ]
  have h := (isHardMarginSolution_iff_eq_one_zero.2 rfl).norm_fst_eq hy ⟨0, rfl⟩ ⟨2, rfl⟩
  rw [Prod.fst, norm_one] at h
  exact (eq_of_div_eq_one h.symm).symm

/-- The margin of the solution `(1, 0)` consists of the indices `0` and `2`, of the points `1`
and `-1`, one of each label; the point `2` has value `2`. -/
theorem marginSet_one_zero : marginSet ![1, 2, -1] ![1, 1, -1] ((1 : ℝ), (0 : ℝ)) = {0, 2} := by
  ext i
  fin_cases i <;> norm_num [Real.inner_apply]

/-- On the sample `1, 2` labelled `1` and `-1` labelled `-1`, a pair `(w, b)` with `0 ≤ w` has
affine margin `w - |b|`, the smaller of the values `w + b` at `1` and `w - b` at `-1`; the value
`2 * w + b` at `2` is never smaller. -/
theorem affineMargin_eq_sub_abs {w b : ℝ} (hw : 0 ≤ w) :
    affineMargin ![1, 2, -1] ![1, 1, -1] w b = w - |b| := by
  refine le_antisymm (affineMargin_le_iff.2 ?_) (le_affineMargin_iff.2 fun i ↦ ?_)
  · rcases abs_cases b with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨2, by norm_num [Real.inner_apply, h]⟩
    · exact ⟨0, by norm_num [Real.inner_apply, h]⟩
  · have := le_abs_self b
    have := neg_abs_le b
    fin_cases i <;> norm_num [Real.inner_apply] <;> linarith

/-- The solution `(1, 0)` has affine margin `1`, the largest value `classDistance / 2` among the
pairs with `|w| ≤ 1`. -/
theorem affineMargin_one_zero : affineMargin ![1, 2, -1] ![1, 1, -1] (1 : ℝ) 0 = 1 :=
  (isHardMarginSolution_iff_eq_one_zero.2 rfl).affineMargin_eq_one
    (by simp [Fin.forall_fin_succ]) ⟨0, rfl⟩ ⟨2, rfl⟩

/-- Moving the offset away from the solution lowers the affine margin: `(1, 1 / 2)` has affine
margin `1 / 2`, attained at the point `-1`. -/
theorem affineMargin_one_one_half :
    affineMargin ![1, 2, -1] ![1, 1, -1] (1 : ℝ) (1 / 2) = 1 / 2 := by
  rw [affineMargin_eq_sub_abs zero_le_one]
  norm_num

/-- Shrinking the weight lowers the affine margin: `(1 / 2, 0)` has affine margin `1 / 2`. -/
theorem affineMargin_one_half_zero :
    affineMargin ![1, 2, -1] ![1, 1, -1] (1 / 2 : ℝ) 0 = 1 / 2 := by
  simpa [affineMargin_one_zero] using
    affineMargin_smul_of_nonneg ![(1 : ℝ), 2, -1] ![1, 1, -1] 1 0 (c := 1 / 2) (by norm_num)

/-- The only multiplier vector of the solution `(1, 0)` is `(1 / 2, 0, 1 / 2)`: the point `2` is
off the margin, and `α 0 + α 2 = 1`, `α 0 - α 2 = 0`. -/
theorem isMarginMultiplier_one_zero_iff {α : Fin 3 → ℝ} :
    IsMarginMultiplier ![1, 2, -1] ![1, 1, -1] ((1 : ℝ), (0 : ℝ)) α ↔ α = ![1 / 2, 0, 1 / 2] := by
  rw [isMarginMultiplier_iff, marginSet_one_zero]
  simp only [Fin.sum_univ_three, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, ⟨-, h₁, -, -⟩, hs, hw⟩
    have h₁ : α 1 = 0 := by
      by_contra h
      simpa using h₁ h
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    norm_num

/-- The margin of the feasible pair `(2, -1)` is the index `0` of the point `1`: the points `2`
and `-1` have value `3`. -/
theorem marginSet_two_neg_one :
    marginSet ![1, 2, -1] ![1, 1, -1] ((2 : ℝ), (-1 : ℝ)) = {0} := by
  ext i
  fin_cases i <;> norm_num [Real.inner_apply]

/-- The condition `∑ i, α i * y i = 0` cannot be dropped from the converse of the support-vector
theorem: some feasible pair has a nonnegative vector `α`, vanishing off its margin and expanding
its weight as `∑ i, (α i * y i) • x i`, without being a solution. The pair is `(2, -1)`, with
margin the index of the point `1`, and `α = (2, 0, 0)`, for which `∑ i, α i * y i = 2`; the pair
`(1, 0)` has a shorter weight. -/
theorem exists_mem_hardFeasible_not_isHardMarginSolution :
    ∃ p ∈ hardFeasible ![1, 2, -1] ![1, 1, -1], ∃ α : Fin 3 → ℝ, (∀ i, 0 ≤ α i) ∧
      (∀ i, α i ≠ 0 → i ∈ marginSet ![1, 2, -1] ![1, 1, -1] p) ∧
      p.1 = ∑ i, (α i * ![1, 1, -1] i) • ![(1 : ℝ), 2, -1] i ∧
      ¬ IsHardMarginSolution ![1, 2, -1] ![1, 1, -1] p := by
  refine ⟨(2, -1), by rw [mem_hardFeasible_iff_one_add_abs_le]; norm_num, ![2, 0, 0],
    fun i ↦ ?_, fun i hi ↦ ?_, by simp [Fin.sum_univ_three], ?_⟩
  · fin_cases i <;> norm_num
  · rw [marginSet_two_neg_one]
    fin_cases i <;> simp_all
  · rw [isHardMarginSolution_iff_eq_one_zero]
    norm_num

/-! ### Two pairs of points in the plane: multiplier vectors are not unique -/

/-- The points `(1, 0), (1, 1), (-1, 0), (-1, 1)` of the Euclidean plane. -/
abbrev planePoints : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1, 1], !₂[-1, 0], !₂[-1, 1]]

/-- Every point of the plane sample lies on the margin of `((1, 0), 0)`. -/
theorem marginSet_plane :
    marginSet planePoints ![1, 1, -1, -1] (!₂[1, 0], 0) = univ := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq]

/-- On the plane sample, every vector `(a, b, a, b)` with `0 ≤ a`, `0 ≤ b` and `a + b = 1 / 2` is a
multiplier vector of `((1, 0), 0)`. -/
theorem isMarginMultiplier_plane {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1 / 2) :
    IsMarginMultiplier planePoints ![1, 1, -1, -1] (!₂[1, 0], 0) ![a, b, a, b] := by
  refine isMarginMultiplier_iff.2 ⟨fun i ↦ ?_, fun i _ ↦ marginSet_plane ▸ mem_univ i, ?_, ?_⟩
  · fin_cases i <;> simpa
  · simp [Fin.sum_univ_four]
  · ext j
    fin_cases j
    · norm_num [Fin.sum_univ_four]
      linarith
    · norm_num [Fin.sum_univ_four]

/-- The multiplier vector `(1 / 2, 0, 1 / 2, 0)` of `((1, 0), 0)` on the plane sample. -/
theorem isMarginMultiplier_plane_one_half_zero :
    IsMarginMultiplier planePoints ![1, 1, -1, -1] (!₂[1, 0], 0) ![1 / 2, 0, 1 / 2, 0] :=
  isMarginMultiplier_plane (by norm_num) le_rfl (by norm_num)

/-- The multiplier vector `(0, 1 / 2, 0, 1 / 2)` of `((1, 0), 0)` on the plane sample. -/
theorem isMarginMultiplier_plane_zero_one_half :
    IsMarginMultiplier planePoints ![1, 1, -1, -1] (!₂[1, 0], 0) ![0, 1 / 2, 0, 1 / 2] :=
  isMarginMultiplier_plane le_rfl (by norm_num) (by norm_num)

/-- On the plane sample, `((1, 0), 0)` is a hard-margin solution, by the converse of the
support-vector theorem. It has the two different multiplier vectors
`TauCeti.Examples.HardMargin.isMarginMultiplier_plane_one_half_zero` and
`TauCeti.Examples.HardMargin.isMarginMultiplier_plane_zero_one_half`, so multiplier vectors are not
determined by the solution and cannot define its support vectors. -/
theorem isHardMarginSolution_plane :
    IsHardMarginSolution planePoints ![1, 1, -1, -1] (!₂[1, 0], 0) := by
  refine isMarginMultiplier_plane_one_half_zero.isHardMarginSolution (mem_hardFeasible.2 fun i ↦ ?_)
  rw [mem_marginSet.1 (marginSet_plane ▸ mem_univ i)]

/-! ### Degenerate samples -/

section Degenerate

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two copies of a point `v` labelled `1` and `-1` make the hard-margin problem infeasible: the two
constraints read `1 ≤ ⟪w, v⟫ + b` and `1 ≤ -(⟪w, v⟫ + b)`. -/
theorem hardFeasible_duplicate_eq_empty (v : E) : hardFeasible ![v, v] ![1, -1] = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  have h₀ := mem_hardFeasible.1 hp 0
  have h₁ := mem_hardFeasible.1 hp 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  linarith

/-- Two copies of a point `v` labelled `1` and `-1` have class distance `0`: both hulls contain
`v`. -/
theorem classDistance_duplicate (v : E) : classDistance ![v, v] ![1, -1] = 0 := by
  rw [classDistance_def]
  refine Metric.infDist_zero_of_mem ⟨v, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩, v,
    subset_convexHull ℝ _ ⟨1, by simp, by simp⟩, sub_self v⟩

/-- A point `0` constrains only the offset: with `0` labelled `1` and `2` labelled `-1`, a pair
`(w, b)` is feasible exactly when `1 ≤ b` and `2 * w + b ≤ -1`. For instance `(-1, 1)` is
feasible. -/
theorem mem_hardFeasible_zero_two_iff {p : ℝ × ℝ} :
    p ∈ hardFeasible ![0, 2] ![1, -1] ↔ 1 ≤ p.2 ∧ 2 * p.1 + p.2 ≤ -1 := by
  simp only [mem_hardFeasible, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.inner_apply]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith

variable {ι : Type*} {x : ι → E}

/-- With every label equal to `1` there are no points labelled `-1`, so the class distance is
`0`, Mathlib's distance to the empty set. -/
theorem classDistance_const_one : classDistance x (fun _ ↦ 1) = 0 := by
  rw [classDistance_def]
  norm_num

/-- For a sample with every label equal to `1`, every point lies on the margin of `(0, 1)`. -/
theorem marginSet_const_one_zero_one [Fintype ι] :
    marginSet x (fun _ ↦ 1) ((0 : E), (1 : ℝ)) = univ := by
  ext
  simp

/-- For a sample with every label equal to `1`, no point lies on the margin of `(0, 2)`, although
for a nonempty sample `(0, 2)` is a solution, like `(0, 1)`. So the margin of a solution depends on
the solution when only one label is present. -/
theorem marginSet_const_one_zero_two [Fintype ι] :
    marginSet x (fun _ ↦ 1) ((0 : E), (2 : ℝ)) = ∅ := by
  ext
  simp only [mem_marginSet, inner_zero_left, zero_add, one_mul, notMem_empty, iff_false]
  norm_num

end Degenerate

section DegenerateNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} {x : ι → E}

/-- For a nonempty sample with every label equal to `1`, the hard-margin solutions are the pairs
`(0, b)` with `1 ≤ b`. So the problem is feasible although the class distance is `0`, and the
offset of a solution is not unique. -/
theorem isHardMarginSolution_const_one_iff [Nonempty ι] {p : E × ℝ} :
    IsHardMarginSolution x (fun _ ↦ 1) p ↔ p.1 = 0 ∧ 1 ≤ p.2 := by
  have hfeas {q : E × ℝ} (hq : q.1 = 0) : q ∈ hardFeasible x (fun _ ↦ 1) ↔ 1 ≤ q.2 := by
    simp [hq]
  rw [isHardMarginSolution_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    have h0 : p.1 = 0 := norm_le_zero_iff.1 (by simpa using hmin (0, 1) ((hfeas rfl).2 le_rfl))
    exact ⟨h0, (hfeas h0).1 hp⟩
  · rintro ⟨h0, hb⟩
    exact ⟨(hfeas h0).2 hb, fun q _ ↦ by simp [h0]⟩

end DegenerateNormed

end TauCeti.Examples.HardMargin
