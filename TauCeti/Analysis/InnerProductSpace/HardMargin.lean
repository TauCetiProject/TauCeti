/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.Optimization.NonlinearProgramming.ConstraintQualification
import TauCeti.Analysis.Optimization.NonlinearProgramming.KKTMultiplier

/-!
# The hard-margin support vector machine

A labelled sample is a family of points `x : ι → E` in a real inner product space with real labels
`y : ι → ℝ`. A pair `p = (w, b) : E × ℝ` is the affine classifier `v ↦ ⟪w, v⟫ + b`. The
*hard-margin problem* asks for a pair of least `‖w‖` among the pairs with
`1 ≤ y i * (⟪w, x i⟫ + b)` for every `i`. Its solutions are characterized by multiplier vectors
supported on the *margin*, the indices where the constraint is active: this is the support-vector
theorem, stated here with its converse and for arbitrary real labels.

## Main definitions

* `TauCeti.hardFeasible x y`: the feasible set of the hard-margin problem.
* `TauCeti.IsHardMarginSolution x y p`: `p` is feasible and of least weight norm among the
  feasible pairs.
* `TauCeti.classDistance x y`: the distance between the convex hulls of the points labelled `1`
  and `-1`; it is `0` when a class is absent.
* `TauCeti.marginSet x y p`: the indices `i` with `y i * (⟪w, x i⟫ + b) = 1`.
* `TauCeti.IsMarginMultiplier x y p α`: `α` is nonnegative, vanishes off the margin of `p`,
  satisfies `∑ i, α i * y i = 0` and expands `w` as `∑ i, (α i * y i) • x i`.

## Main results

* `TauCeti.IsMarginMultiplier.sum_eq_norm_sq`: the weights of a multiplier vector of `p` sum to
  `‖p.1‖ ^ 2`.
* `TauCeti.IsMarginMultiplier.isHardMarginSolution`: a feasible pair with a multiplier vector
  solves the hard-margin problem.
* `TauCeti.IsHardMarginSolution.exists_isMarginMultiplier`: the support-vector theorem, every
  solution has a multiplier vector; it follows from the Karush–Kuhn–Tucker conditions, which hold
  since the constraints are affine.
* `TauCeti.isHardMarginSolution_iff_exists_isMarginMultiplier`: the two together.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.2), p. 204, and Theorem 15.8, p. 210.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, (5.7), p. 82, and §5.2.2, (5.9)–(5.11), p. 83.
-/

public section

noncomputable section

open Finset TauCeti.NonlinearProgramming
open scoped Pointwise

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The feasible set of the hard-margin problem: the pairs `(w, b)` with
`1 ≤ y i * (⟪w, x i⟫ + b)` for every `i`. -/
def hardFeasible (x : ι → E) (y : ι → ℝ) : Set (E × ℝ) :=
  {p | ∀ i, 1 ≤ y i * (inner ℝ p.1 (x i) + p.2)}

/-- Membership in the feasible set of the hard-margin problem. -/
@[simp]
theorem mem_hardFeasible {x : ι → E} {y : ι → ℝ} {p : E × ℝ} :
    p ∈ hardFeasible x y ↔ ∀ i, 1 ≤ y i * (inner ℝ p.1 (x i) + p.2) :=
  Iff.rfl

/-- `p` solves the hard-margin problem: it is feasible, and no feasible pair has a weight vector
of smaller norm. -/
def IsHardMarginSolution (x : ι → E) (y : ι → ℝ) (p : E × ℝ) : Prop :=
  p ∈ hardFeasible x y ∧ ∀ q ∈ hardFeasible x y, ‖p.1‖ ≤ ‖q.1‖

/-- The defining property of a hard-margin solution. -/
theorem isHardMarginSolution_iff {x : ι → E} {y : ι → ℝ} {p : E × ℝ} :
    IsHardMarginSolution x y p ↔ p ∈ hardFeasible x y ∧ ∀ q ∈ hardFeasible x y, ‖p.1‖ ≤ ‖q.1‖ :=
  Iff.rfl

/-- The distance between the convex hulls of the points labelled `1` and of the points labelled
`-1`, as the distance from the origin to the difference of the two hulls. When one of the two
classes is absent the difference is empty and the distance is `0`. -/
def classDistance (x : ι → E) (y : ι → ℝ) : ℝ :=
  Metric.infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1}))

/-- The class distance is the distance from the origin to the difference of the hulls. -/
theorem classDistance_def (x : ι → E) (y : ι → ℝ) :
    classDistance x y =
      Metric.infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})) :=
  (rfl)

/-- The class distance is nonnegative. -/
theorem classDistance_nonneg (x : ι → E) (y : ι → ℝ) : 0 ≤ classDistance x y :=
  Metric.infDist_nonneg

/-- The margin of the pair `p`: the indices `i` where `y i * (⟪w, x i⟫ + b) = 1`. -/
def marginSet [Fintype ι] (x : ι → E) (y : ι → ℝ) (p : E × ℝ) : Finset ι :=
  {i | y i * (inner ℝ p.1 (x i) + p.2) = 1}

/-- Membership in the margin of a pair. -/
@[simp]
theorem mem_marginSet [Fintype ι] {x : ι → E} {y : ι → ℝ} {p : E × ℝ} {i : ι} :
    i ∈ marginSet x y p ↔ y i * (inner ℝ p.1 (x i) + p.2) = 1 := by
  simp [marginSet]

/-- With `∑ i, α i * y i = 0`, the `α`-weighted sum of the constraint values
`y i * (⟪w, x i⟫ + b)` of a pair `(w, b)` is `⟪w, ∑ i, (α i * y i) • x i⟫`. -/
theorem sum_mul_constraint [Fintype ι] (x : ι → E) {y : ι → ℝ} {α : ι → ℝ}
    (hα : ∑ i, α i * y i = 0) (p : E × ℝ) :
    ∑ i, α i * (y i * (inner ℝ p.1 (x i) + p.2)) = inner ℝ p.1 (∑ i, (α i * y i) • x i) := by
  simp only [← mul_assoc]
  rw [sum_mul_inner_add, hα, mul_zero, add_zero]

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The constraint `1 - y i * (⟪w, x i⟫ + b) ≤ 0` of the hard-margin problem, as a continuous
affine map on `E × ℝ`. -/
private def hardConstraint (x : ι → E) (y : ι → ℝ) (i : ι) : E × ℝ →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (E × ℝ) 1 -
    (y i • ((innerSL ℝ (x i)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      ContinuousLinearMap.snd ℝ E ℝ)).toContinuousAffineMap

/-- The value of the constraint map at a pair. -/
private theorem hardConstraint_apply (x : ι → E) (y : ι → ℝ) (i : ι) (p : E × ℝ) :
    hardConstraint x y i p = 1 - y i * (inner ℝ p.1 (x i) + p.2) := by
  simp [hardConstraint, real_inner_comm]
  ring

/-- The derivative of the constraint map in the direction `v`. -/
private theorem fderiv_hardConstraint_apply (x : ι → E) (y : ι → ℝ) (i : ι) (p v : E × ℝ) :
    fderiv ℝ (hardConstraint x y i) p v = -(y i * (inner ℝ v.1 (x i) + v.2)) := by
  rw [ContinuousAffineMap.fderiv]
  simp [hardConstraint, real_inner_comm]
  ring

variable [Fintype ι]

/-- `α` is a multiplier vector for the pair `p`: it is nonnegative, vanishes off the margin of
`p`, satisfies `∑ i, α i * y i = 0`, and expands the weight vector as
`p.1 = ∑ i, (α i * y i) • x i`. -/
def IsMarginMultiplier (x : ι → E) (y : ι → ℝ) (p : E × ℝ) (α : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≠ 0 → i ∈ marginSet x y p) ∧ ∑ i, α i * y i = 0 ∧
    p.1 = ∑ i, (α i * y i) • x i

/-- The defining property of a multiplier vector. -/
theorem isMarginMultiplier_iff {x : ι → E} {y : ι → ℝ} {p : E × ℝ} {α : ι → ℝ} :
    IsMarginMultiplier x y p α ↔ (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≠ 0 → i ∈ marginSet x y p) ∧
      ∑ i, α i * y i = 0 ∧ p.1 = ∑ i, (α i * y i) • x i :=
  Iff.rfl

/-- The weights of a multiplier vector of `p` sum to `‖p.1‖ ^ 2`. -/
theorem IsMarginMultiplier.sum_eq_norm_sq {x : ι → E} {y : ι → ℝ} {p : E × ℝ} {α : ι → ℝ}
    (h : IsMarginMultiplier x y p α) : ∑ i, α i = ‖p.1‖ ^ 2 := by
  obtain ⟨-, hαm, hαy, hw⟩ := isMarginMultiplier_iff.1 h
  have hm (i : ι) : α i * (y i * (inner ℝ p.1 (x i) + p.2)) = α i := by
    rcases eq_or_ne (α i) 0 with h | h
    · rw [h, zero_mul]
    · rw [mem_marginSet.mp (hαm i h), mul_one]
  rw [← real_inner_self_eq_norm_sq, ← sum_congr rfl fun i _ ↦ hm i, sum_mul_constraint x hαy p,
    ← hw]

/-- A feasible pair with a multiplier vector solves the hard-margin problem. -/
theorem IsMarginMultiplier.isHardMarginSolution {x : ι → E} {y : ι → ℝ} {p : E × ℝ}
    {α : ι → ℝ} (hα : IsMarginMultiplier x y p α) (hp : p ∈ hardFeasible x y) :
    IsHardMarginSolution x y p := by
  obtain ⟨hα₀, -, hαy, hw⟩ := isMarginMultiplier_iff.1 hα
  refine ⟨hp, fun q hq ↦ ?_⟩
  -- `‖w‖² = ∑ α i` and `∑ α i ≤ ⟪w', w⟫`, from the margin of `p` and the feasibility of `q`.
  have hle : ∑ i, α i ≤ ∑ i, α i * (y i * (inner ℝ q.1 (x i) + q.2)) :=
    sum_le_sum fun i _ ↦ le_mul_of_one_le_right (hα₀ i) (hq i)
  rw [hα.sum_eq_norm_sq, sum_mul_constraint x hαy q, ← hw] at hle
  have := hle.trans (real_inner_le_norm q.1 p.1)
  rcases (norm_nonneg p.1).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  · nlinarith

/-- **The support-vector theorem.** Every solution of the hard-margin problem has a multiplier
vector: its weight vector is `∑ i, (α i * y i) • x i` for some nonnegative `α` supported on its
margin with `∑ i, α i * y i = 0`. So it is a nonnegative combination of the label-scaled points
`y i • x i` on the margin; the coefficient of `x i` itself has the sign of `y i`. -/
theorem IsHardMarginSolution.exists_isMarginMultiplier {x : ι → E} {y : ι → ℝ} {p : E × ℝ}
    (hp : IsHardMarginSolution x y p) : ∃ α, IsMarginMultiplier x y p α := by
  let g : ι → E × ℝ → ℝ := fun i ↦ hardConstraint x y i
  let h : Empty → E × ℝ → ℝ := fun j ↦ (Empty.elim j : E × ℝ →ᴬ[ℝ] ℝ)
  have hfeas : feasibleSet g h = hardFeasible x y := by
    ext q
    simp [g, hardConstraint_apply]
  have hmin : IsLocalMinOn (fun q : E × ℝ ↦ ‖q.1‖ ^ 2) (feasibleSet g h) p := by
    refine IsMinOn.isLocalMinOn fun q hq ↦ ?_
    rw [hfeas] at hq
    exact pow_le_pow_left₀ (norm_nonneg _) (hp.2 q hq) 2
  have hf : HasFDerivAt (fun q : E × ℝ ↦ ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) p :=
    (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p (hasFDerivAt_fst)
  have hA := (abadieCQ_iff_linearizedCone_subset.mp (abadieCQ_of_continuousAffineMap
    (hardConstraint x y) (fun j : Empty ↦ j.elim) (hfeas ▸ hp.1)))
  obtain ⟨⟨μ, ν⟩, hμ⟩ :=
    hmin.kktMultipliers_nonempty_of_linearizedCone_subset hf.differentiableAt hA
  rw [mem_kktMultipliers] at hμ
  have hst (v : E × ℝ) :
      2 * inner ℝ p.1 v.1 - ∑ i, μ i * (y i * (inner ℝ v.1 (x i) + v.2)) = 0 := by
    have := congrArg (· v) hμ.fderiv_add_sum_add_sum_eq_zero
    simpa [g, hf.fderiv, fderiv_hardConstraint_apply, -ContinuousAffineMap.fderiv,
      sub_eq_add_neg] using this
  refine ⟨fun i ↦ μ i / 2, fun i ↦ div_nonneg (hμ.nonneg i) zero_le_two, fun i hi ↦ ?_, ?_, ?_⟩
  · have h0 := hμ.mul_eq_zero i
    simp only [g, hardConstraint_apply] at h0
    rw [mem_marginSet]
    have : μ i ≠ 0 := fun h ↦ hi (by simp [h])
    linarith [(mul_eq_zero.mp h0).resolve_left this]
  · have h1 := hst (0, 1)
    simp only [inner_zero_left, inner_zero_right, zero_add, mul_one, mul_zero, zero_sub,
      neg_eq_zero] at h1
    have hsum : ∑ i, μ i / 2 * y i = (∑ i, μ i * y i) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hsum, h1, zero_div]
  · have hS : ∑ i, (μ i / 2 * y i) • x i = (2⁻¹ : ℝ) • ∑ i, (μ i * y i) • x i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf
    refine ext_inner_right ℝ fun v ↦ ?_
    have h2 := hst (v, 0)
    simp only [← mul_assoc] at h2
    rw [sum_mul_inner_add, zero_mul, add_zero, real_inner_comm _ v] at h2
    rw [hS, real_inner_smul_left]
    linarith

/-- **The support-vector theorem and its converse.** A feasible pair solves the hard-margin
problem exactly when it has a multiplier vector. The labels are arbitrary real numbers. -/
theorem isHardMarginSolution_iff_exists_isMarginMultiplier (x : ι → E) (y : ι → ℝ)
    {p : E × ℝ} (hp : p ∈ hardFeasible x y) :
    IsHardMarginSolution x y p ↔ ∃ α, IsMarginMultiplier x y p α :=
  ⟨fun h ↦ h.exists_isMarginMultiplier, fun ⟨_, hα⟩ ↦ hα.isHardMarginSolution hp⟩

end TauCeti
