/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Unitary matrix entries in algebraic GNS

If the columns of a matrix over a complex star algebra are orthonormal, left multiplication
by any entry acts contractively on the seminormed GNS space of a positive functional.
When these entries span the algebra, every element acts boundedly on the GNS space, giving
a representation by bounded operators.
-/

public section

namespace TauCeti.StarPositiveFunctional

variable {A ι : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Fintype ι] [DecidableEq ι]

/-- Left multiplication by an entry of a matrix with orthonormal columns is contractive in
algebraic GNS. Only the equation `star U * U = 1` is required. -/
theorem norm_leftMul_matrix_apply_le (φ : StarPositiveFunctional A) {U : Matrix ι ι A}
    (hU : star U * U = 1) (i j : ι) (x : φ.GNS) :
    ‖φ.leftMul (U i j) x‖ ≤ ‖x‖ := by
  obtain ⟨b, rfl⟩ := φ.classMap_surjective x
  have hcol : ∑ k, star (U k j) * U k j = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply] using congrArg (fun M : Matrix ι ι A => M j j) hU
  have hsum : ∑ k, ‖φ.classMap (U k j * b)‖ ^ 2 = ‖φ.classMap b‖ ^ 2 := by
    simp only [φ.norm_classMap_sq, star_mul, ← Complex.re_sum, ← map_sum, mul_assoc,
      ← Finset.mul_sum]
    simp_rw [← mul_assoc (star (U _ j))]
    rw [← Finset.sum_mul, hcol, one_mul]
  rw [φ.leftMul_classMap, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hsum]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖φ.classMap (U k j * b)‖)
    (Finset.mem_univ i)

end TauCeti.StarPositiveFunctional
