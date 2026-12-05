/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of the unitary Lie algebra of a Hermitian form

Let `J` be a complex matrix, the Gram matrix of a Hermitian form, and let `𝔲(J)` be its unitary
Lie algebra `Matrix.unitaryLieAlgebraOf J`. The matrix exponential maps `𝔲(J)` into the unitary
group `Matrix.unitaryGroupOf J`.

## Main definitions

* `TauCeti.expU`: the matrix exponential of an element of `𝔲(J)`, as an element of
  `Matrix.unitaryGroupOf J`.

## Main results

* `TauCeti.hasDerivAt_const_mul_expU_smul_const`: the derivative of the curve
  `s ↦ g * expU (s • Y)`.

## Provenance

Adapted from `New.expU` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), for the group
`Matrix.unitaryGroupOf J` of a general Gram matrix `J` in place of the source's sign-matrix
group `U (signMatrix ε)`.
-/

public section

open Matrix
open scoped Matrix.Norms.Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The exponential of an element of `𝔲(J)`, as an element of the unitary group
`U(J) = Matrix.unitaryGroupOf J`: the unit `TauCeti.expUnit X` of the matrix algebra. -/
noncomputable def expU (X : unitaryLieAlgebraOf J) : Matrix.unitaryGroupOf J :=
  ⟨expUnit (X : Matrix n n ℂ), by
    have h : SemiconjBy J (X : Matrix n n ℂ) (-(X : Matrix n n ℂ)ᴴ) := by
      -- `SemiconjBy` unfolds to this commutation relation.
      change J * (X : Matrix n n ℂ) = -(X : Matrix n n ℂ)ᴴ * J
      rw [neg_mul, conjTranspose_coe_unitaryLieAlgebraOf, neg_neg]
    have key := h.exp_neg_mul_mul_exp_eq_self
    rw [neg_neg] at key
    -- Restate `key` with the exponential of `Xᴴ`, so `Matrix.exp_conjTranspose` applies.
    have key2 : NormedSpace.exp ((X : Matrix n n ℂ)ᴴ) * J
        * NormedSpace.exp (X : Matrix n n ℂ) = J := key
    rw [Matrix.exp_conjTranspose] at key2
    rw [Matrix.mem_unitaryGroupOf_iff, expUnit_coe, star_eq_conjTranspose]
    exact key2⟩

/-- The matrix underlying `expU X` is the matrix exponential of `X`. -/
@[simp]
theorem coe_expU (X : unitaryLieAlgebraOf J) :
    (expU X).val.val = NormedSpace.exp (X : Matrix n n ℂ) :=
  expUnit_coe _

/-- The exponential of `0 ∈ 𝔲(J)` is the identity of `U(J)`. -/
@[simp]
theorem expU_zero : expU (0 : unitaryLieAlgebraOf J) = 1 := by
  ext
  simp

/-- The derivative of the curve `s ↦ g * expU (s • Y)` in `U(J)`: at time `t` it is the
value of the curve times `Y`. -/
theorem hasDerivAt_const_mul_expU_smul_const (Y : unitaryLieAlgebraOf J)
    (g : Matrix.unitaryGroupOf J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU (s • Y)).val.val)
      ((g * expU (t • Y)).val.val * (Y : Matrix n n ℂ)) t := by
  have key : HasDerivAt (fun s : ℝ ↦ g.val.val * NormedSpace.exp (s • (Y : Matrix n n ℂ)))
      (g.val.val * (NormedSpace.exp (t • (Y : Matrix n n ℂ)) * (Y : Matrix n n ℂ))) t :=
    (hasDerivAt_exp_smul_const (Y : Matrix n n ℂ) t).const_mul _
  refine (key.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
  simp [Matrix.mul_assoc]

end TauCeti
