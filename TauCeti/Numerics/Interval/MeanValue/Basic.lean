/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Numerics.Interval.Box
public import TauCeti.Numerics.Interval.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.MeanValue.Coordinates

/-!
# Interval mean value theorems

For real-valued functions on a finite coordinate space, the mean value theorem writes a difference
as a sum of partial-derivative values times coordinate differences. On a box, the derivative values
form a point of the derivative-enclosure box.

Let `ι` be a finite index type and `κ` any index type, let `f : (ι → ℝ) → κ → ℝ` be differentiable
at every point of a convex set `K`, and let every Jacobian entry
`∂ⱼ fᵢ(y) = fderiv ℝ f y (Pi.single j 1) i` at `y ∈ K` lie in the interval `J i j`. Then
increments of `f` on `K` are products with matrices of `J`: for `x, x' ∈ K` there is
`M ∈ matrixBox J` with `f x = f x' + M *ᵥ (x - x')`. The box form is stated for square systems
indexed by `Fin n`.

When `κ = ι` and every matrix of `J` is nonsingular, `f` is injective on `K`. Differentiability is
then not a separate hypothesis: where `f` is not differentiable, Lean's derivative is zero, and for
nonempty `ι` the zero matrix is singular.

## Main results

* `Convex.exists_mem_sub_eq_sum_mul`: the scalar mean value theorem on a convex set.
* `TauCeti.exists_mem_box_sub_eq_sum_mul`: its specialization to a box, with the derivative values
  in the derivative-enclosure box.
* `TauCeti.exists_mem_matrixBox_eq_add_mulVec_of_convex`: the interval mean value theorem on a
  convex set, for maps `(ι → ℝ) → κ → ℝ` with `ι` finite.
* `TauCeti.exists_mem_matrixBox_eq_add_mulVec`: the interval mean value theorem on a box, for maps
  `(Fin n → ℝ) → Fin n → ℝ`.
* `TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`: a map `(ι → ℝ) → ι → ℝ` with
  `ι` finite is differentiable at a point where its Jacobian entries lie in an interval matrix all
  of whose matrices are nonsingular.
* `Convex.injOn_of_forall_mem_matrixBox_det_ne_zero`: such a map is injective on a convex set on
  which its Jacobian entries lie in an interval matrix all of whose matrices are nonsingular.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (13.1), p. 373, and Theorem 13.1, p. 374.
-/

public section

open Matrix

/-- **Mean value theorem on a convex set.** If `f` is differentiable at every point of a convex
set `K` and the partial derivatives `∂ᵢf` on `K` lie in the intervals `D i`, then for `x, y ∈ K`,
`f x - f y = ∑ aᵢ (xᵢ - yᵢ)` for some `a` with `a i ∈ D i` for every `i`. -/
theorem Convex.exists_mem_sub_eq_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {K : Set (ι → ℝ)} {D : ι → NonemptyInterval ℝ} (hK : Convex ℝ K)
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ K, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i) {x y : ι → ℝ}
    (hx : x ∈ K) (hy : y ∈ K) :
    ∃ a : ι → ℝ, (∀ i, a i ∈ D i) ∧ f x - f y = ∑ i, a i * (x i - y i) := by
  have hseg := hK.segment_subset hy hx
  obtain ⟨z, hz, h⟩ := TauCeti.exists_mem_segment_sub_eq_sum_fderiv_single
    fun z hz ↦ hf z (hseg hz)
  exact ⟨fun i ↦ fderiv ℝ f z (Pi.single i 1), hD z (hseg hz), h⟩

namespace TauCeti

/-- **Mean value theorem on a box.** If `f` is differentiable at every point of the box `X` and
the partial derivatives `∂ᵢf` on the box lie in the intervals `D i`, then for `x, y` in the box,
`f x - f y = ∑ aᵢ (xᵢ - yᵢ)` for some `a` in the box `D`. -/
theorem exists_mem_box_sub_eq_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {X D : ι → NonemptyInterval ℝ}
    (hf : ∀ x ∈ box X, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ box X, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i) {x y : ι → ℝ}
    (hx : x ∈ box X) (hy : y ∈ box X) :
    ∃ a ∈ box D, f x - f y = ∑ i, a i * (x i - y i) := by
  obtain ⟨a, ha, hfa⟩ := (convex_box X).exists_mem_sub_eq_sum_mul hf hD hx hy
  exact ⟨a, mem_box.mpr ha, hfa⟩

/-- **Interval mean value theorem on a convex set.** Let `ι` be finite and `κ` arbitrary. If
`f : (ι → ℝ) → κ → ℝ` is differentiable at every point of a convex set `K`, with every Jacobian
entry `∂ⱼ fᵢ` on `K` in `J i j`, then for `x, x' ∈ K` there is `M ∈ matrixBox J` with
`f x = f x' + M *ᵥ (x - x')`. -/
theorem exists_mem_matrixBox_eq_add_mulVec_of_convex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → κ → ℝ) {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ f y) (J : κ → ι → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ K, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j) {x x' : ι → ℝ}
    (hx : x ∈ K) (hx' : x' ∈ K) :
    ∃ M ∈ matrixBox J, f x = f x' + M *ᵥ (x - x') := by
  have hrow (i : κ) : ∃ a : ι → ℝ, (∀ j, a j ∈ J i j) ∧
      f x i - f x' i = ∑ j, a j * (x j - x' j) := by
    refine hK.exists_mem_sub_eq_sum_mul (fun y hy ↦ differentiableAt_pi.mp (hf y hy) i) ?_ hx hx'
    intro y hy j
    simpa only [fderiv_apply (hf y hy) i, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using hJ y hy i j
  choose a ha hfa using hrow
  refine ⟨Matrix.of a, mem_matrixBox.mpr fun i j ↦ by simpa only [Matrix.of_apply] using ha i j, ?_⟩
  funext i
  rw [Pi.add_apply, ← sub_eq_iff_eq_add', hfa i, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, Pi.sub_apply]

/-- **Interval mean value theorem.** Let `f` be differentiable on an open set `U` containing the
box `X`, with every Jacobian entry `∂ⱼ fᵢ` on `X` in `J i j`. For `x, x' ∈ X` there is
`M ∈ matrixBox J` with `f x = f x' + M *ᵥ (x - x')`. -/
theorem exists_mem_matrixBox_eq_add_mulVec {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (X : Fin n → NonemptyInterval ℝ) (hXU : box X ⊆ U)
    (hf : DifferentiableOn ℝ f U) (J : Fin n → Fin n → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ box X, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j) {x x' : Fin n → ℝ}
    (hx : x ∈ box X) (hx' : x' ∈ box X) :
    ∃ M ∈ matrixBox J, f x = f x' + M *ᵥ (x - x') :=
  exists_mem_matrixBox_eq_add_mulVec_of_convex f (convex_box X)
    (fun y hy ↦ (hf y (hXU hy)).differentiableAt (hU.mem_nhds (hXU hy))) J hJ hx hx'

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

/-- **Injectivity from a nonsingular interval Jacobian.** Let `ι` be finite. If every Jacobian
entry `fderiv ℝ f y (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` at every point `y` of a convex set
`K` lies in `J i j`, and every matrix of `matrixBox J` is nonsingular, then `f` is injective on `K`.
These hypotheses imply that `f` is differentiable at every point of `K`
(`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`). -/
theorem _root_.Convex.injOn_of_forall_mem_matrixBox_det_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ} {K : Set (ι → ℝ)} {J : ι → ι → NonemptyInterval ℝ}
    (hK : Convex ℝ K) (hJ : ∀ y ∈ K, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) : Set.InjOn f K := by
  intro y hy y' hy' h
  obtain ⟨M, hM, hfM⟩ := exists_mem_matrixBox_eq_add_mulVec_of_convex f hK
    (fun z hz ↦ differentiableAt_of_forall_mem_matrixBox_det_ne_zero (hJ z hz) hJdet) J hJ hy hy'
  rw [h, left_eq_add] at hfM
  exact sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero (hJdet M hM) hfM)

end TauCeti
