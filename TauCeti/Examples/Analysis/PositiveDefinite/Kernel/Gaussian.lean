/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

/-!
# Examples: the bandwidth and the dimension in the universality of the Gaussian kernel

The Gaussian kernel `exp (-‖x - y‖² / (2σ²))` with `σ ≠ 0` is universal on compact subsets of
`ℝᵈ` (Steinwart, Example 1). These examples show what happens at the edges of that statement.

* The kernel depends on `σ` only through `σ²` (`TauCeti.gaussianKernel_neg`), so the statement is
  made for `σ ≠ 0`.
* The hypothesis `σ ≠ 0` is needed. At `σ = 0` the formula gives the constant kernel `1`, since
  `-‖x - y‖² / 0 = 0` in Lean's division, and its restriction to any set with two points is not
  universal: its sections span only the constants.
* In dimension `0`, `ℝ⁰` is a point and the kernel is `1` there, so its restriction to any subset
  is universal, for every `σ`, including `σ = 0`.
* On two points at distance `t > 0`, the Gram matrix `[[1, q], [q, 1]]` with
  `q = exp (-t² / (2σ²)) < 1` has determinant `1 - q² > 0`: the two sections are linearly
  independent, as universality on a finite set requires.

## References

* I. Steinwart, *On the influence of the kernel on the consistency of support vector machines*,
  J. Mach. Learn. Res. 2 (2001), 67–93, Definition 4, p. 72, and Example 1, p. 76.
-/

public section

namespace TauCeti.Examples.GaussianKernel

variable {d : ℕ}

/-- At `σ = 0` the Gaussian kernel is the constant kernel `1`, which is not universal on any set
with two points: the bandwidth must be nonzero for universality. -/
theorem not_isUniversalKernel_gaussianKernel_zero {K : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ¬IsUniversalKernel fun a b : K ↦ gaussianKernel 0 a.val b.val := by
  simp only [gaussianKernel_zero]
  -- The distance to `x` is a continuous function on `K` separating `x` from `y`.
  refine not_isUniversalKernel_const (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
    ⟨fun p : K ↦ dist p.val x, by fun_prop⟩ ?_ 1
  simpa [eq_comm (a := (0 : ℝ))] using hxy.symm

/-- In dimension `0` the Gaussian kernel is universal on every subset, for every `σ`: there it is
the kernel `1` on a space with at most one point. -/
theorem isUniversalKernel_gaussianKernel_fin_zero (σ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 0))) :
    IsUniversalKernel fun a b : K ↦ gaussianKernel σ a.val b.val := by
  classical
  have := Fintype.ofFinite K
  -- On a space with at most one point, the matrix of the kernel `1` is the identity matrix.
  have h1 : Matrix.of (fun a b : K ↦ gaussianKernel σ a.val b.val) = 1 := by
    ext a b
    rw [Subsingleton.elim a b]
    simp
  exact isUniversalKernel_of_isUnit (h1 ▸ isUnit_one)

/-- On two points, the Gram matrix of the Gaussian kernel is `[[1, q], [q, 1]]` with
`q = gaussianKernel σ x y`, so its determinant is `1 - q²`. -/
theorem det_gaussianKernel_fin_two (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j : Fin 2 ↦ gaussianKernel σ (![x, y] i) (![x, y] j)).det =
      1 - gaussianKernel σ x y ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [gaussianKernel_comm σ y x]
  ring

/-- On two distinct points, the Gram matrix of the Gaussian kernel with `σ ≠ 0` has positive
determinant `1 - q²` (`det_gaussianKernel_fin_two`), where `q < 1` is the value of the kernel at
the pair (`TauCeti.gaussianKernel_lt_one`). It is a principal minor of the positive-definite
Gaussian kernel. -/
theorem det_gaussianKernel_fin_two_pos {σ : ℝ} (hσ : σ ≠ 0) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) :
    0 < (Matrix.of fun i j : Fin 2 ↦ gaussianKernel σ (![x, y] i) (![x, y] j)).det :=
  ((posDef_gaussianKernel hσ).submatrix (Matrix.injective_pair_iff_ne.2 hxy)).det_pos

end TauCeti.Examples.GaussianKernel
