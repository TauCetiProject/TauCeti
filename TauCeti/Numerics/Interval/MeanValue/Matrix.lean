/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Numerics.Interval.Matrix
public import TauCeti.Numerics.Interval.MeanValue.Basic

import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Interval mean value theorems for systems

Let `ι` be a finite index type and `κ` any index type, and let `f : (ι → ℝ) → κ → ℝ` have the
derivative `A y` within a convex set `K` at every point `y ∈ K`. If every entry
`A y (Pi.single j 1) i` at a point `y ∈ K` lies in the interval `J i j`, then increments of `f` on
`K` are products with matrices of `J`: for `x, x' ∈ K` there is `M ∈ matrixBox J` with
`f x = f x' + M *ᵥ (x - x')`. When `f` is differentiable at `y` and `A y` is its derivative there,
`A y (Pi.single j 1) i` is the Jacobian entry `∂ⱼ fᵢ(y)`. The box form takes `K = box X`. Each row
of `M` comes from the scalar mean value theorem of `TauCeti.Numerics.Interval.MeanValue.Basic` for
the corresponding component of `f`, so different rows may come from Jacobians at different points.

When `κ = ι` and every matrix of `J` is nonsingular, `f` is injective on `K`. Such a `J` also gives
differentiability: any map `f : (ι → ℝ) → ι → ℝ` is differentiable at every point `y` at which the
entries `fderiv ℝ f y (Pi.single j 1) i` of Lean's derivative lie in the intervals `J i j`, because
where `f` is not differentiable, Lean's derivative is zero, and for nonempty `ι` the zero matrix is
singular.

## Main results

* `TauCeti.exists_mem_matrixBox_eq_add_mulVec_of_convex`: the interval mean value theorem on a
  convex set, for maps `(ι → ℝ) → κ → ℝ` with `ι` finite.
* `TauCeti.exists_mem_matrixBox_eq_add_mulVec`: the interval mean value theorem on a box.
* `TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`: a map `(ι → ℝ) → ι → ℝ` with
  `ι` finite is differentiable at a point where its Jacobian entries lie in an interval matrix all
  of whose matrices are nonsingular.
* `Convex.injOn_of_forall_mem_matrixBox_det_ne_zero`: a map `(ι → ℝ) → ι → ℝ` with `ι` finite is
  injective on a convex set `K` if it has a derivative within `K` at every point of `K` and the
  entries of these derivatives lie in an interval matrix all of whose matrices are nonsingular.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (13.1), p. 373, and Theorem 13.1, p. 374.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalNewton.lean`,
  `ConvexAnalysis.isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt` and
  `ConvexAnalysis.IsSlopeEnclosure.injOn`, Apache-2.0. The first has the hypotheses and the
  conclusion of `TauCeti.exists_mem_matrixBox_eq_add_mulVec_of_convex`, a derivative within a
  convex set with Jacobian entries in an interval matrix, and the same proof by the mean value
  theorem in each row; it is stated for square systems, with the interval matrix given by its
  endpoint matrices and the Jacobian read through `LinearMap.toMatrix'`. The second gives
  injectivity on any set from a slope enclosure by any set of invertible matrices. Applied to the
  slope enclosure of the first, it gives the statement of
  `Convex.injOn_of_forall_mem_matrixBox_det_ne_zero`, with the interval matrix again given by its
  endpoint matrices, and the proof here is the same: the mean value theorem, then the
  nonsingularity of the matrix it provides.
-/

public section

open Matrix

namespace TauCeti

/-- **Interval mean value theorem on a convex set.** Let `ι` be finite and `κ` arbitrary, and let
`f : (ι → ℝ) → κ → ℝ` have the derivative `A y` within a convex set `K` at every `y ∈ K`, with
`A y (Pi.single j 1) i ∈ J i j` for every `y ∈ K` and all `i`, `j`. Then for `x, x' ∈ K` there is
`M ∈ matrixBox J` with `f x = f x' + M *ᵥ (x - x')`. -/
theorem exists_mem_matrixBox_eq_add_mulVec_of_convex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → κ → ℝ) {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] κ → ℝ} {K : Set (ι → ℝ)}
    (hK : Convex ℝ K) (hf : ∀ y ∈ K, HasFDerivWithinAt f (A y) K y)
    (J : κ → ι → NonemptyInterval ℝ) (hJ : ∀ y ∈ K, ∀ i j, A y (Pi.single j 1) i ∈ J i j)
    {x x' : ι → ℝ} (hx : x ∈ K) (hx' : x' ∈ K) :
    ∃ M ∈ matrixBox J, f x = f x' + M *ᵥ (x - x') := by
  have hrow (i : κ) : ∃ a : ι → ℝ, (∀ j, a j ∈ J i j) ∧
      f x i - f x' i = ∑ j, a j * (x j - x' j) := by
    refine hK.exists_forall_mem_and_sub_eq_sum_mul (fun y hy ↦ hasFDerivWithinAt_pi'.mp (hf y hy) i)
      (fun y hy j ↦ ?_) hx hx'
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    exact hJ y hy i j
  choose a ha hfa using hrow
  refine ⟨Matrix.of a, mem_matrixBox.mpr fun i j ↦ by simpa only [Matrix.of_apply] using ha i j, ?_⟩
  funext i
  rw [Pi.add_apply, ← sub_eq_iff_eq_add', hfa i, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, Pi.sub_apply]

/-- **Interval mean value theorem.** Let `ι` be finite and `κ` arbitrary, and let
`f : (ι → ℝ) → κ → ℝ` have the derivative `A y` within the box `X` at every point `y` of the box,
with `A y (Pi.single j 1) i ∈ J i j` for every such `y` and all `i`, `j`. Then for `x, x'` in the
box there is `M ∈ matrixBox J` with `f x = f x' + M *ᵥ (x - x')`. -/
theorem exists_mem_matrixBox_eq_add_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → κ → ℝ) {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] κ → ℝ} (X : ι → NonemptyInterval ℝ)
    (hf : ∀ y ∈ box X, HasFDerivWithinAt f (A y) (box X) y) (J : κ → ι → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ box X, ∀ i j, A y (Pi.single j 1) i ∈ J i j) {x x' : ι → ℝ}
    (hx : x ∈ box X) (hx' : x' ∈ box X) :
    ∃ M ∈ matrixBox J, f x = f x' + M *ᵥ (x - x') :=
  exists_mem_matrixBox_eq_add_mulVec_of_convex f (convex_box X) hf J hJ hx hx'

/-- **Differentiability from a nonsingular interval Jacobian.** Let `ι` be finite. If every
Jacobian entry `fderiv ℝ f y (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` at `y` lies in `J i j`, and
every matrix of `matrixBox J` is nonsingular, then `f` is differentiable at `y`. Here `fderiv ℝ f y`
is Lean's derivative, which is zero when `f` is not differentiable at `y`. -/
theorem differentiableAt_of_forall_mem_matrixBox_det_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ} {J : ι → ι → NonemptyInterval ℝ} {y : ι → ℝ}
    (hJ : ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) : DifferentiableAt ℝ f y := by
  refine differentiableAt_of_det_fderiv_ne_zero ?_
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact hJdet _ (mem_matrixBox.mpr fun i j ↦ by
    simpa only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe] using hJ i j)

/-- **Injectivity from a nonsingular interval Jacobian.** Let `ι` be finite, and let
`f : (ι → ℝ) → ι → ℝ` have the derivative `A y` within a convex set `K` at every `y ∈ K`, with
`A y (Pi.single j 1) i ∈ J i j` for every `y ∈ K` and all `i`, `j`. If every matrix of `matrixBox J`
is nonsingular, then `f` is injective on `K`. -/
theorem _root_.Convex.injOn_of_forall_mem_matrixBox_det_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ} {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {K : Set (ι → ℝ)}
    {J : ι → ι → NonemptyInterval ℝ} (hK : Convex ℝ K)
    (hf : ∀ y ∈ K, HasFDerivWithinAt f (A y) K y)
    (hJ : ∀ y ∈ K, ∀ i j, A y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) : Set.InjOn f K := by
  intro y hy y' hy' h
  obtain ⟨M, hM, hfM⟩ := exists_mem_matrixBox_eq_add_mulVec_of_convex f hK hf J hJ hy hy'
  rw [h, left_eq_add] at hfM
  exact sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero (hJdet M hM) hfM)

end TauCeti
