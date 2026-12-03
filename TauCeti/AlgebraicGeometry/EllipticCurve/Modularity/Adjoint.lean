/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# Trace-zero invariants of the two standard unipotents

`Matrix.traceZero_eq_zero_of_commute_unitriangular2_and_transpose` is the matrix calculation
for vanishing of the trace-zero adjoint invariants of SL₂. It uses
`TauCeti.commute_fin_two_iff_entries` to read off the entries of a matrix commuting with
the upper transvection and its transpose. For the invariant vanishing over `𝔽₅`, see the
proof of Lemma 3.3 in CaptainSude, *Every elliptic curve over a CM number field is modular*
(v1.0.0, 2026).
-/

public section

namespace Matrix

/-- A trace-zero `2 × 2` matrix commuting with the standard upper unitriangular matrix and its
transpose is zero if multiplication by `2` is injective on the coefficient ring. -/
theorem traceZero_eq_zero_of_commute_unitriangular2_and_transpose
    {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}
    (h₂ : IsLeftRegular (2 : R)) (htrace : M.trace = 0)
    (hu : Commute M (transvection 0 1 1))
    (hl : Commute M (transvection (0 : Fin 2) 1 (1 : R))ᵀ) : M = 0 := by
  have huEntries := TauCeti.commute_fin_two_iff_entries.mp hu
  have hlEntries := TauCeti.commute_fin_two_iff_entries.mp hl
  have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one'
  simp only [transpose_apply, transvection, Matrix.add_apply, one_apply_eq, one_apply_ne hne,
    one_apply_ne hne.symm, single_apply, hne, hne.symm, and_true, and_false, ite_true, ite_false,
    zero_add, add_zero, sub_self, mul_zero, zero_mul, one_mul, mul_one] at huEntries hlEntries
  have hdiag : M 0 0 = M 1 1 := sub_eq_zero.mp huEntries.2.symm
  have hsum : M 0 0 + M 0 0 = 0 := by
    simpa only [trace_fin_two, ← hdiag] using htrace
  have h00 : M 0 0 = 0 := h₂ (by simpa only [two_mul, mul_zero] using hsum)
  obtain ⟨c, hc⟩ := TauCeti.mem_range_scalar_fin_two_iff.mpr
    ⟨hlEntries.1, huEntries.1.symm, hdiag⟩
  have hc0 : c = 0 := by
    simpa only [scalar_apply, diagonal_apply_eq, h00] using congrArg (fun A => A 0 0) hc
  rw [← hc, hc0, map_zero]

end Matrix
