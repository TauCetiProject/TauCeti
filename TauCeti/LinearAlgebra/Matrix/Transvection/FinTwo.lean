/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Transvection
/-!
# Scalar matrices and the two standard transvections

`Matrix.mem_range_scalar_of_commute_transvection_and_transpose_fin_two` identifies scalar
matrices among those commuting with the standard upper transvection and its transpose, using
Mathlib’s `Matrix.mem_range_scalar_of_commute_single`.
`Matrix.eq_zero_of_trace_eq_zero_of_commute_transvection_and_transpose_fin_two` gives the
trace-zero vanishing when multiplication by `2` is injective.

A matrix fixed by conjugation by either transvection commutes with it; thus a trace-zero matrix
fixed by the adjoint action of SL₂ satisfies both commutation hypotheses. For the invariant
vanishing over `𝔽₅`, see the proof of Lemma 3.3 in CaptainSude,
*Every elliptic curve over a CM number field is modular* (v1.0.0, 2026).
-/

public section

namespace Matrix

/-- A `2 × 2` matrix commuting with the standard upper transvection and its transpose is scalar. -/
theorem mem_range_scalar_of_commute_transvection_and_transpose_fin_two
    {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (hu : Commute M (transvection 0 1 1))
    (hl : Commute M (transvection (0 : Fin 2) 1 (1 : R))ᵀ) :
    M ∈ Set.range (scalar (Fin 2)) := by
  have huSingle : Commute (single 0 1 (1 : R)) M := by
    simpa only [transvection, add_sub_cancel_left] using hu.symm.sub_left (Commute.one_left M)
  have hlSingle : Commute (single 1 0 (1 : R)) M := by
    simpa only [transvection, transpose_add, transpose_one, transpose_single, add_sub_cancel_left]
      using hl.symm.sub_left (Commute.one_left M)
  apply mem_range_scalar_of_commute_single
  simp only [Pairwise, Fin.forall_fin_two, ne_eq, not_true_eq_false, false_implies, true_and,
    and_true]
  exact ⟨fun _ => huSingle, fun _ => hlSingle⟩

/-- A trace-zero `2 × 2` matrix commuting with the standard upper transvection and its transpose
is zero if multiplication by `2` is injective on the coefficient ring. -/
theorem eq_zero_of_trace_eq_zero_of_commute_transvection_and_transpose_fin_two
    {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (h₂ : IsLeftRegular (2 : R)) (htrace : M.trace = 0)
    (hu : Commute M (transvection 0 1 1))
    (hl : Commute M (transvection (0 : Fin 2) 1 (1 : R))ᵀ) : M = 0 := by
  obtain ⟨c, rfl⟩ := M.mem_range_scalar_of_commute_transvection_and_transpose_fin_two hu hl
  have hc : c = 0 := h₂ (by
    simpa only [trace_fin_two, scalar_apply, diagonal_apply_eq, two_mul, mul_zero] using htrace)
  rw [hc, map_zero]

end Matrix
