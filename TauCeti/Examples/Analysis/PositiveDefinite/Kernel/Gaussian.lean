/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Checks for the universality of the Gaussian kernel

The Gaussian kernel `gaussianKernel σ x y = exp (-‖x - y‖² / (2σ²))` on `ℝᵈ` is universal on
every compact set for `σ ≠ 0` (Steinwart, Example 1). These checks test the edges of that
statement.

* **`σ ≠ 0` is needed.** At `σ = 0`, division by `0` makes the formula the constant kernel `1`
  (`TauCeti.gaussianKernel_zero`), whose sections span only the constants; it is not universal on
  any set with two distinct points (`not_isUniversalKernel_gaussianKernel_zero`).
* **`d = 0`.** `ℝ⁰` is one point, where every Gaussian kernel, `σ = 0` included, is `1`, and its
  section spans `C(K, ℝ)` for every `K ⊆ ℝ⁰` (`isUniversalKernel_gaussianKernel_fin_zero`).
* **Two points.** For `σ ≠ 0` and two points at positive distance, the Gram matrix
  `!![1, q; q, 1]` has `q < 1` (`TauCeti.gaussianKernel_lt_one`), so its determinant `1 - q²` is
  positive (`det_gaussianKernel_pair`, `det_gaussianKernel_pair_pos`): the two sections are
  independent, as universality on a finite set requires. Directly from strict positive
  definiteness, the Gaussian kernel with `σ ≠ 0` is universal on every finite subset of `ℝᵈ`
  (`isUniversalKernel_gaussianKernel_of_finite`).
* **Only `σ²` matters.** `gaussianKernel (-σ) = gaussianKernel σ` (`TauCeti.gaussianKernel_neg`).

## References

* I. Steinwart, *On the influence of the kernel on the consistency of support vector machines*,
  J. Mach. Learn. Res. 2 (2001), 67--93, Definition 4, p. 72, and Example 1, p. 76.
-/

public section

namespace TauCeti.Examples.GaussianKernel

open TauCeti

variable {d : ℕ}

/-- `σ ≠ 0` is needed for universality: at `σ = 0` the Gaussian kernel is the constant kernel `1`,
which is not universal on a set with two distinct points. -/
theorem not_isUniversalKernel_gaussianKernel_zero {K : Set (EuclideanSpace ℝ (Fin d))}
    {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    ¬IsUniversalKernel fun x y : K ↦ gaussianKernel 0 (x : EuclideanSpace ℝ (Fin d)) y := by
  rw [gaussianKernel_zero]
  -- The distance to `a` is a continuous function separating `a` and `b`.
  refine not_isUniversalKernel_const (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (f := ⟨fun y : K ↦ dist (y : EuclideanSpace ℝ (Fin d)) a, by fun_prop⟩) ?_ 1
  simpa [eq_comm] using hab

/-- For `d = 0` every Gaussian kernel, including the constant kernel at `σ = 0`, is universal on
every subset of the one-point space `ℝ⁰`. -/
theorem isUniversalKernel_gaussianKernel_fin_zero (σ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 0))) :
    IsUniversalKernel fun x y : K ↦ gaussianKernel σ (x : EuclideanSpace ℝ (Fin 0)) y := by
  classical
  have : Fintype K := Fintype.ofFinite K
  -- On the subsingleton `K` the kernel matrix is the identity matrix.
  have h1 : Matrix.of (fun x y : K ↦ gaussianKernel σ (x : EuclideanSpace ℝ (Fin 0)) y) = 1 := by
    ext x y
    obtain rfl := Subsingleton.elim x y
    simp
  exact isUniversalKernel_of_isUnit (h1 ▸ isUnit_one)

/-- The Gram matrix of the Gaussian kernel on two points `a`, `b` is `!![1, q; q, 1]` with
`q = gaussianKernel σ a b`, of determinant `1 - q²`. -/
theorem det_gaussianKernel_pair (σ : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j : Fin 2 ↦ gaussianKernel σ (![a, b] i) (![a, b] j)).det =
      1 - gaussianKernel σ a b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [gaussianKernel_comm σ b a, sq]

/-- For `σ ≠ 0` and two distinct points, the Gram matrix of the Gaussian kernel has positive
determinant, so the two sections are linearly independent. -/
theorem det_gaussianKernel_pair_pos {σ : ℝ} (hσ : σ ≠ 0) {a b : EuclideanSpace ℝ (Fin d)}
    (hab : a ≠ b) :
    0 < (Matrix.of fun i j : Fin 2 ↦ gaussianKernel σ (![a, b] i) (![a, b] j)).det := by
  rw [det_gaussianKernel_pair, sub_pos]
  exact pow_lt_one₀ (gaussianKernel_pos σ a b).le (gaussianKernel_lt_one hσ hab) two_ne_zero

/-- For `σ ≠ 0` the Gaussian kernel is universal on every finite subset of `ℝᵈ`, directly from
its strict positive definiteness. -/
theorem isUniversalKernel_gaussianKernel_of_finite {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K.Finite) :
    IsUniversalKernel fun x y : K ↦ gaussianKernel σ (x : EuclideanSpace ℝ (Fin d)) y := by
  have : Finite K := hK
  exact ((posDef_gaussianKernel hσ).submatrix Subtype.val_injective).isUniversalKernel

end TauCeti.Examples.GaussianKernel
