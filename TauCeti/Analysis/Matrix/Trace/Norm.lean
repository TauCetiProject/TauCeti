/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Lidskii
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Contraction of the trace norm under positive maps

The trace norm of a Hermitian matrix `X` over `𝕜 = ℝ, ℂ` is `‖X‖₁ = Tr |X|`, written
`RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace`. This file proves that positive trace-nonincreasing
additive maps, in particular positive trace-preserving linear maps, do not increase it.

The proof splits `X = X₊ - X₋` into its positive and negative parts, so that
`‖X‖₁ = Tr X₊ + Tr X₋`, and `Φ X = Φ X₊ - Φ X₋` is a difference of positive semidefinite matrices.
Lidskii's inequality bounds the trace norm of this difference by the sum of absolute differences
of oppositely ordered eigenvalues. Since the eigenvalues are nonnegative, this sum is at most
the sum of the two traces.

The map need not be completely positive: the transpose is positive and trace-preserving.

## Main results

* `Matrix.IsHermitian.re_trace_cfc_abs_sub_le`: `‖A - B‖₁ ≤ ‖A‖₁ + ‖B‖₁` for Hermitian matrices.
* `Matrix.PosSemidef.re_trace_cfc_abs_sub_le`: `‖A - B‖₁ ≤ Tr A + Tr B` for positive
  semidefinite `A` and `B`.
* `TauCeti.re_trace_cfc_abs_map_le`: `‖Φ X‖₁ ≤ ‖X‖₁` for Hermitian `X` and every additive map
  `Φ` that maps positive semidefinite matrices to positive semidefinite matrices without
  increasing their trace.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Corollary 3.40 and the remark after it (p. 168).
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The trace-norm triangle inequality for the difference of two Hermitian matrices. -/
theorem IsHermitian.re_trace_cfc_abs_sub_le {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) (A - B)).trace ≤
      RCLike.re (cfc (fun x : ℝ ↦ |x|) A).trace + RCLike.re (cfc (fun x : ℝ ↦ |x|) B).trace := by
  refine (hA.re_trace_cfc_abs_sub_le_sum_abs_eigenvalues₀_sub_rev hB).trans ?_
  calc
    _ ≤ ∑ i, (|hA.eigenvalues₀ i| + |hB.eigenvalues₀ (Fin.revPerm i)|) :=
      Finset.sum_le_sum fun i _ ↦ abs_sub _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp Fin.revPerm (fun i ↦ |hB.eigenvalues₀ i|),
        hA.re_trace_cfc_abs, hB.re_trace_cfc_abs]

/-- The trace norm of a difference of positive semidefinite matrices is at most the sum of their
traces: `Tr |A - B| ≤ Tr A + Tr B`. -/
theorem PosSemidef.re_trace_cfc_abs_sub_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) (A - B)).trace ≤ RCLike.re A.trace + RCLike.re B.trace := by
  simpa only [hA.isHermitian.re_trace_cfc_abs, hB.isHermitian.re_trace_cfc_abs,
    abs_of_nonneg (hA.eigenvalues₀_nonneg _), abs_of_nonneg (hB.eigenvalues₀_nonneg _),
    hA.isHermitian.sum_eigenvalues₀_eq_re_trace, hB.isHermitian.sum_eigenvalues₀_eq_re_trace]
    using hA.isHermitian.re_trace_cfc_abs_sub_le hB.isHermitian

end Matrix

namespace TauCeti

open Matrix

variable {𝕜 ι κ F : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [FunLike F (Matrix ι ι 𝕜) (Matrix κ κ 𝕜)] [AddMonoidHomClass F (Matrix ι ι 𝕜) (Matrix κ κ 𝕜)]

/-- **Contraction of the trace norm.** An additive map `Φ` that maps positive semidefinite
matrices to positive semidefinite matrices without increasing their trace, for instance a positive
trace-preserving linear map, does not increase the trace norm `‖X‖₁ = Tr |X|` of a Hermitian
matrix `X`. -/
theorem re_trace_cfc_abs_map_le (Φ : F) (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    (htr : ∀ X, X.PosSemidef → RCLike.re (Φ X).trace ≤ RCLike.re X.trace) {X : Matrix ι ι 𝕜}
    (hX : X.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) (Φ X)).trace ≤
      RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace := by
  have hPN := CFC.posPart_sub_negPart X hX.isSelfAdjoint
  have habs : cfc (fun x : ℝ ↦ |x|) X = X⁺ + X⁻ := by
    rw [CFC.posPart_add_negPart X hX.isSelfAdjoint, CFC.abs_eq_cfc_norm X hX.isSelfAdjoint]
    simp only [Real.norm_eq_abs]
  have hPpos := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hNpos := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  calc RCLike.re (cfc (fun x : ℝ ↦ |x|) (Φ X)).trace
      = RCLike.re (cfc (fun x : ℝ ↦ |x|) (Φ X⁺ - Φ X⁻)).trace := by rw [← map_sub, hPN]
    _ ≤ RCLike.re (Φ X⁺).trace + RCLike.re (Φ X⁻).trace :=
        (hΦ X⁺ hPpos).re_trace_cfc_abs_sub_le (hΦ X⁻ hNpos)
    _ ≤ RCLike.re X⁺.trace + RCLike.re X⁻.trace := add_le_add (htr X⁺ hPpos) (htr X⁻ hNpos)
    _ = RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace := by rw [habs, trace_add, map_add]

end TauCeti
