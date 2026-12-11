/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The powers `t ↦ t ^ r` with `0 ≤ r ≤ 1` are operator concave

On Hermitian matrices with spectrum in `[0, ∞)`, that is on positive semidefinite matrices, the
functional calculus of `t ↦ t ^ r` is the real power `A ^ r`. Mathlib proves that `a ↦ a ^ r` is
concave on the nonnegative elements of a unital C⋆-algebra for `r ∈ [0, 1]`
(`CFC.concaveOn_rpow`); on complex matrices this is operator concavity of `t ↦ t ^ r` on
`[0, ∞)`.

## Main results

* `TauCeti.isOperatorConcaveOn_rpow`: for `r ∈ [0, 1]`, `t ↦ t ^ r` is operator concave on
  `[0, ∞)`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.1.9, p. 115, and Theorem V.2.5, p. 120.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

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

end TauCeti
