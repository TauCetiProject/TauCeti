/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.Matrix.OperatorMonotone.BendatSherman

/-!
# Operator monotone, operator concave and operator convex powers `t ↦ t ^ r`

On Hermitian matrices with spectrum in `[0, ∞)`, that is on positive semidefinite matrices, the
functional calculus of `t ↦ t ^ r` is the real power `A ^ r`. Mathlib proves that `a ↦ a ^ r` is
monotone (`CFC.monotone_rpow`) and concave (`CFC.concaveOn_rpow`) on the nonnegative elements of a
unital C⋆-algebra for `r ∈ [0, 1]`; on complex matrices these are operator monotonicity and
operator concavity of `t ↦ t ^ r` on `[0, ∞)`.

## Main results

* `TauCeti.isOperatorMonotoneOn_rpow`: for `r ∈ [0, 1]`, `t ↦ t ^ r` is operator monotone on
  `[0, ∞)`.
* `TauCeti.isOperatorConcaveOn_rpow`: for `r ∈ [0, 1]`, `t ↦ t ^ r` is operator concave on
  `[0, ∞)`.
* `TauCeti.isOperatorConvexOn_rpow`: for `r ∈ [1, 2]`, `t ↦ t ^ r` is operator convex on `[0, ∞)`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.1.9, p. 115, and Theorem V.2.5, p. 120.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

/-- **The powers `t ↦ t ^ r` with `0 ≤ r ≤ 1` are operator monotone** on `[0, ∞)`: for positive
semidefinite matrices `A ≤ B`, `A ^ r ≤ B ^ r`. -/
theorem isOperatorMonotoneOn_rpow {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn (fun x : ℝ ↦ x ^ r) (Ici 0) :=
    isOperatorMonotoneOn_iff.2 fun n ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI hBI hAB ↦ by
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hB0 : 0 ≤ B := (StarOrderedRing.nonneg_iff_spectrum_nonneg B hB.isSelfAdjoint).2 hBI
  open scoped Matrix.Norms.L2Operator in
  -- on positive semidefinite matrices the functional calculus of `t ↦ t ^ r` is the real power
  rw [← CFC.rpow_eq_cfc_real hA0, ← CFC.rpow_eq_cfc_real hB0]
  exact CFC.rpow_le_rpow hr hAB

/-- **The powers `t ↦ t ^ r` with `0 ≤ r ≤ 1` are operator concave** on `[0, ∞)`: for
positive semidefinite matrices `A`, `B` and `t ∈ [0, 1]`,
`(1 - t) • A ^ r + t • B ^ r ≤ ((1 - t) • A + t • B) ^ r`. -/
theorem isOperatorConcaveOn_rpow {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsOperatorConcaveOn (fun x : ℝ ↦ x ^ r) (Ici 0) :=
    isOperatorConcaveOn_iff_forall_le_cfc.2 fun n A B hA hB hAI hBI t ht ↦ by
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hB0 : 0 ≤ B := (StarOrderedRing.nonneg_iff_spectrum_nonneg B hB.isSelfAdjoint).2 hBI
  open scoped Matrix.Norms.L2Operator in
  have hconc := CFC.concaveOn_rpow (A := Matrix (Fin n) (Fin n) ℂ) hr
  have hC0 : 0 ≤ (1 - t) • A + t • B :=
    hconc.1 hA0 hB0 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  -- on positive semidefinite matrices the functional calculus of `t ↦ t ^ r` is the real power
  rw [← CFC.rpow_eq_cfc_real hA0, ← CFC.rpow_eq_cfc_real hB0, ← CFC.rpow_eq_cfc_real hC0]
  exact hconc.2 hA0 hB0 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- **The powers `t ↦ t ^ r` with `1 ≤ r ≤ 2` are operator convex** on `[0, ∞)`. -/
theorem isOperatorConvexOn_rpow {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    IsOperatorConvexOn (fun x : ℝ ↦ x ^ r) (Ici 0) :=
  ((isOperatorConvexOn_Ici_iff
    (Real.continuous_rpow_const (zero_le_one.trans hr.1)).continuousOn).2
    (((isOperatorMonotoneOn_rpow ⟨sub_nonneg.2 hr.1, by linarith [hr.2]⟩).mono
      Ioi_subset_Ici_self).congr fun _ hx ↦ Real.rpow_sub_one (ne_of_gt hx) r)).1

end TauCeti
