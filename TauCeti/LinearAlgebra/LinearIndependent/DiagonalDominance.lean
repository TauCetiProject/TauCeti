/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Linear independence from diagonal dominance

Let `v` be a finite family of vectors and `φ` a family of linear functionals with the same index
type, over a normed field. If the matrix `φ q (v p)` has a strictly dominant diagonal, then it is
invertible by Gershgorin's circle theorem, and `v` is linearly independent. In particular this holds
if each `v p` is close, as measured by the functionals, to a vector `v' p` on which all of them
but `φ p` vanish.

## Main results

* `TauCeti.linearIndependent_of_sum_row_lt_diag`: independence from a dominant diagonal.
* `TauCeti.linearIndependent_of_norm_sub_le`: independence of vectors close to vectors with a
  diagonal matrix.
-/

public section

namespace TauCeti

variable {J 𝕜 V : Type*} [Fintype J] [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  (φ : J → V →ₗ[𝕜] 𝕜) {v v' : J → V}

/-- Vectors `v p` are linearly independent if the matrix `φ q (v p)` of their values under some
linear functionals `φ q` has a strictly dominant diagonal. -/
theorem linearIndependent_of_sum_row_lt_diag [DecidableEq J]
    (h : ∀ p, ∑ q ∈ Finset.univ.erase p, ‖φ q (v p)‖ < ‖φ p (v p)‖) : LinearIndependent 𝕜 v :=
  (Matrix.linearIndependent_rows_of_det_ne_zero
    (A := Matrix.of fun p q ↦ φ q (v p)) (det_ne_zero_of_sum_row_lt_diag h)).of_comp
      (LinearMap.pi φ)

/-- Vectors `v p` are linearly independent if they are close to vectors `v' p` on which the
functionals `φ q` with `q ≠ p` vanish: it is enough that the errors `‖φ q (v' p) - φ q (v p)‖` are
bounded by numbers `r p q` whose sum over `q` is less than `‖φ p (v' p)‖`. -/
theorem linearIndependent_of_norm_sub_le {r : J → J → ℝ}
    (h : ∀ p q, ‖φ q (v' p) - φ q (v p)‖ ≤ r p q) (h0 : ∀ p q, q ≠ p → φ q (v' p) = 0)
    (hlt : ∀ p, ∑ q, r p q < ‖φ p (v' p)‖) : LinearIndependent 𝕜 v := by
  classical
  refine linearIndependent_of_sum_row_lt_diag φ fun p ↦ ?_
  have h1 : ∑ q ∈ Finset.univ.erase p, ‖φ q (v p)‖ ≤ ∑ q ∈ Finset.univ.erase p, r p q :=
    Finset.sum_le_sum fun q hq ↦ by
      simpa [h0 p q (Finset.ne_of_mem_erase hq)] using h p q
  have h2 := Finset.sum_erase_add _ (r p) (Finset.mem_univ p)
  linarith [h p p, hlt p, norm_sub_norm_le (φ p (v' p)) (φ p (v p))]

end TauCeti
