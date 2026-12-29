/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Smoothness of the Vandermonde determinant

The Vandermonde determinant is the product of the differences of its nodes, so it is a smooth
function of the nodes. The nodes may lie in any normed commutative algebra over the field of
scalars; for instance, the determinant is smooth over `ℝ` for complex nodes.

Continuity needs no norm: it follows from `Continuous.matrix_vandermonde` and
`Continuous.matrix_det`, and `fun_prop` proves it.

## Main results

* `Matrix.contDiff_det_vandermonde`: the Vandermonde determinant is a smooth function of the nodes.
* `Matrix.differentiable_det_vandermonde`: it is differentiable.
-/

public section

open scoped ContDiff

namespace Matrix

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R] {n : ℕ}

/-- The Vandermonde determinant is a smooth function of its nodes. -/
@[fun_prop]
theorem contDiff_det_vandermonde {r : ℕ∞ω} :
    ContDiff 𝕜 r fun v : Fin n → R ↦ (vandermonde v).det := by
  simp only [det_vandermonde]
  fun_prop

/-- The Vandermonde determinant is a differentiable function of its nodes. -/
@[fun_prop]
theorem differentiable_det_vandermonde :
    Differentiable 𝕜 fun v : Fin n → R ↦ (vandermonde v).det :=
  (contDiff_det_vandermonde (r := 1)).differentiable one_ne_zero

end Matrix
