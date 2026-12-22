/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder

/-!
# The inverse is operator monotone decreasing and operator convex

On Hermitian matrices with spectrum in `(0, ∞)`, that is on positive definite matrices, the
functional calculus of `t ↦ t⁻¹` is the matrix inverse. Two classical facts about it follow from
Mathlib's order theory of the inverse in a C⋆-algebra:

* `0 < A ≤ B` implies `B⁻¹ ≤ A⁻¹`, so `t ↦ -t⁻¹` is operator monotone on `(0, ∞)`;
* `((1 - t) A + t B)⁻¹ ≤ (1 - t) A⁻¹ + t B⁻¹` for positive definite `A`, `B` and `t ∈ [0, 1]`,
  so `t ↦ t⁻¹` is operator convex on `(0, ∞)`.

The function `t ↦ t⁻¹` itself is antitone on `(0, ∞)`, so it is not operator monotone there.

## Main results

* `TauCeti.isOperatorMonotoneOn_neg_inv_Ioi`: `t ↦ -t⁻¹` is operator monotone on `(0, ∞)`.
* `TauCeti.isOperatorConvexOn_inv_Ioi`: `t ↦ t⁻¹` is operator convex on `(0, ∞)`.
* `TauCeti.isOperatorMonotoneOn_neg_inv`: both together.
* `TauCeti.IsMatrixMonotoneOn.inv_comp_inv`, `TauCeti.IsOperatorMonotoneOn.inv_comp_inv`: if `f`
  is positive and matrix monotone of order `n` (operator monotone) on a set `I` of positive
  numbers, then so is `t ↦ (f t⁻¹)⁻¹` on `I⁻¹`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Proposition V.1.6, p. 114.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Springer (2019), Proposition 2.2,
  p. 12.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder Pointwise

namespace TauCeti

/-- **The negative inverse is operator monotone** on `(0, ∞)`: for Hermitian matrices `A ≤ B`
with spectra in `(0, ∞)`, `-A⁻¹ ≤ -B⁻¹` (Bhatia, Proposition V.1.6). -/
theorem isOperatorMonotoneOn_neg_inv_Ioi :
    IsOperatorMonotoneOn (fun x ↦ -x⁻¹) (Ioi 0) :=
    isOperatorMonotoneOn_iff.2 fun _ ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI hBI hAB ↦ by
  have hApos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).2 hAI
  have hBpos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB.isSelfAdjoint).2 hBI
  -- on strictly positive matrices the functional calculus of `t ↦ t⁻¹` is the inverse
  rw [cfc_neg, cfc_neg, cfc_ringInverse_id A hApos.isUnit hA.isSelfAdjoint,
    cfc_ringInverse_id B hBpos.isUnit hB.isSelfAdjoint, neg_le_neg_iff]
  open scoped Matrix.Norms.L2Operator in
  exact CStarAlgebra.ringInverse_le_ringInverse hAB hApos

/-- **The inverse is operator convex** on `(0, ∞)`: for Hermitian matrices `A`, `B` with spectra
in `(0, ∞)` and `t ∈ [0, 1]`, `((1 - t) A + t B)⁻¹ ≤ (1 - t) A⁻¹ + t B⁻¹` (Bhatia,
Proposition V.1.6). -/
theorem isOperatorConvexOn_inv_Ioi :
    IsOperatorConvexOn (fun x ↦ x⁻¹) (Ioi 0) :=
    isOperatorConvexOn_iff.2 fun n ↦ isMatrixConvexOn_iff.2 fun A B hA hB hAI hBI t ht ↦ by
  have hApos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).2 hAI
  have hBpos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB.isSelfAdjoint).2 hBI
  have hC : ((1 - t) • A + t • B).IsHermitian := (hA.smul (.all (1 - t))).add (hB.smul (.all t))
  open scoped Matrix.Norms.L2Operator in
  have hconv := CStarAlgebra.convexOn_ringInverse (A := Matrix (Fin n) (Fin n) ℂ)
  -- on strictly positive matrices the functional calculus of `t ↦ t⁻¹` is the inverse
  rw [cfc_ringInverse_id A hApos.isUnit hA.isSelfAdjoint,
    cfc_ringInverse_id B hBpos.isUnit hB.isSelfAdjoint,
    cfc_ringInverse_id _ (hconv.1 hApos hBpos (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)).isUnit
      hC.isSelfAdjoint]
  exact hconv.2 hApos hBpos (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- `t ↦ -t⁻¹` is operator monotone and `t ↦ t⁻¹` is operator convex on `(0, ∞)` (Bhatia,
Proposition V.1.6; Simon, Proposition 2.2). -/
theorem isOperatorMonotoneOn_neg_inv :
    IsOperatorMonotoneOn (fun x ↦ -x⁻¹) (Ioi 0) ∧ IsOperatorConvexOn (fun x ↦ x⁻¹) (Ioi 0) :=
  ⟨isOperatorMonotoneOn_neg_inv_Ioi, isOperatorConvexOn_inv_Ioi⟩

/-- **Conjugation by the inverse.** If `f` is matrix monotone of order `n` and positive on a set
`I` of positive numbers, then `x ↦ (f x⁻¹)⁻¹` is matrix monotone of order `n` on `I⁻¹`. -/
theorem IsMatrixMonotoneOn.inv_comp_inv {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsMatrixMonotoneOn n f I) (hI : I ⊆ Ioi 0) (hpos : ∀ x ∈ I, 0 < f x) :
    IsMatrixMonotoneOn n (fun x ↦ (f x⁻¹)⁻¹) I⁻¹ := by
  have hinv := isOperatorMonotoneOn_neg_inv_Ioi.isMatrixMonotoneOn n
  -- Both inversions are monotone up to sign: `(f x⁻¹)⁻¹ = h (-f (-(-x⁻¹)))` with
  -- `h y = -(-(-y)⁻¹)`.
  have h := hinv.neg_comp_neg.comp
    (hf.neg_comp_neg.comp (hinv.mono (J := I⁻¹) fun x hx ↦ inv_pos.1 (hI hx))
      fun x hx ↦ by simpa using hx)
    fun x hx ↦ by simpa using hpos _ hx
  exact h.congr fun x _ ↦ by simp

/-- **Conjugation by the inverse.** If `f` is operator monotone and positive on a set `I` of
positive numbers, then `x ↦ (f x⁻¹)⁻¹` is operator monotone on `I⁻¹`. -/
theorem IsOperatorMonotoneOn.inv_comp_inv {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorMonotoneOn f I)
    (hI : I ⊆ Ioi 0) (hpos : ∀ x ∈ I, 0 < f x) :
    IsOperatorMonotoneOn (fun x ↦ (f x⁻¹)⁻¹) I⁻¹ :=
  isOperatorMonotoneOn_iff.2 fun n ↦ (hf.isMatrixMonotoneOn n).inv_comp_inv hI hpos

end TauCeti
