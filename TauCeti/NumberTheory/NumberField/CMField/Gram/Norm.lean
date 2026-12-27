/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Basic
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# The squared norm of a one-column matrix over a CM field

For a CM field `E` and a matrix `ξ` over `E` with one column, the only entry of `ξ* ξ` is fixed by
complex conjugation, so it lies in the maximal real subfield `E⁺`. This is the squared norm `ξ* ξ`
of the column `ξ` (`Matrix.colNormSq`), and `ξ* ξ = α • 1` exactly when it is `α`.

## Main definitions

* `Matrix.colNormSq`: the squared norm `ξ* ξ ∈ E⁺` of an `n′ × 1` matrix `ξ`.

## Main results

* `Matrix.conjTranspose_mul_self_eq_smul_one_iff`: `ξ* ξ = α • 1` exactly when the squared norm
  of `ξ` is `α`.

## Attribution

Adapted from the vector norms of `classSum_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open NumberField

namespace Matrix

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {n' p : Type*}
  [Fintype n'] [Unique p]

/-- The **squared norm `ξ* ξ` of an `n′ × 1` matrix** over a CM field, as an element of `E⁺`. -/
def colNormSq (ξ : Matrix n' p E) : maximalRealSubfield E :=
  ⟨(ξᴴ * ξ) default default, (IsCMField.complexConj_eq_self_iff (K := E) _).1 (by
    rw [← IsCMField.star_eq_complexConj]
    exact (isHermitian_conjTranspose_mul_self ξ).apply default default)⟩

/-- The squared norm of an `n′ × 1` matrix `ξ` is the entry of `ξ* ξ`. -/
theorem coe_colNormSq (ξ : Matrix n' p E) : (ξ.colNormSq : E) = (ξᴴ * ξ) default default :=
  (rfl)

/-- `ξ* ξ` is the scalar `α` exactly when the squared norm of `ξ` is `α`. -/
theorem conjTranspose_mul_self_eq_smul_one_iff [DecidableEq p] (ξ : Matrix n' p E)
    (α : maximalRealSubfield E) :
    ξᴴ * ξ = (α : E) • (1 : Matrix p p E) ↔ ξ.colNormSq = α := by
  rw [← Subtype.coe_inj, coe_colNormSq, ← uniqueEquiv.injective.eq_iff]
  simp

end Matrix
