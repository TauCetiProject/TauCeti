/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Trace congruence for determinant-one perturbations of the identity

`Matrix.trace_eq_two_sub_sq_mul_det_of_det_one_add_smul` uses `Matrix.det_one_add_fin_two`
to give the trace of a determinant-one matrix of the form `1 + p • A` in size two.
Over the integers, this identity gives the trace congruence modulo `p ^ 2`.
-/

public section

namespace Matrix

/-- If `1 + p • A` has determinant `1` for a `2 × 2` matrix `A`, its trace is
`2 - p ^ 2 * A.det`. -/
theorem trace_eq_two_sub_sq_mul_det_of_det_one_add_smul {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} {p : R} (h : (1 + p • A).det = 1) :
    (1 + p • A).trace = 2 - p ^ 2 * A.det := by
  have hdet : 1 + (p • A).trace + p ^ 2 * A.det = 1 := by
    simpa only [det_one_add_fin_two, det_smul, Fintype.card_fin] using h
  rw [trace_add, trace_one, Fintype.card_fin]
  linear_combination hdet

end Matrix
