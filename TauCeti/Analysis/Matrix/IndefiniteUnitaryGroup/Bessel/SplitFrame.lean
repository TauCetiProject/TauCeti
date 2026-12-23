/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.InverseColumn
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# The moved Bessel frame of the split form

For an isometry `y` of the split form `splitGram ϱ T` over `𝕜 = ℝ` or `ℂ`, the moved frame
consists of the vectors `y⁻¹ f_a`, `a = 0, …, ϱ`, where `f_a = besselFrame a` are the frame
vectors `e_1, …, e_ϱ, z`. They are the frame columns of `y⁻¹`, viewed in Euclidean space: the
instance `Matrix.unitaryGroupOf.invColumn besselFrame y` of the columns of an inverse isometry.

They are linearly independent and depend continuously on `y`
(`Matrix.unitaryGroupOf.linearIndependent_invColumn`, `Matrix.unitaryGroupOf.continuous_invColumn`),
and left multiplication of `y` by an
isometry fixing the frame does not change them. Their Euclidean Gram–Schmidt residuals and the
coefficients of the frame in these residuals (`InnerProductSpace.gramSchmidtCoeffs`) are
therefore continuous and invariant under the frame-fixing subgroup.

## Main definitions

* `TauCeti.besselFrameVector`: the moved frame vector `y⁻¹ f_a`.

## Main statements

* `TauCeti.besselFrameVector_mul_of_mem_frameFixingSubgroup`: invariance under the isometries
  that fix the frame.
* `TauCeti.continuous_gramSchmidtCoeffs_besselFrameVector`: the Gram–Schmidt coefficients of the
  moved frame are continuous.

## References

* Adapted from `New.frameVector`, `New.continuous_frameVector` and
  `New.frameVector_mul_of_mem_besselFixer` in `grh-lean` (revision `72fead1`,
  `grh/src/New/Spanning/Bessel/Basic.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

local notation "G" => unitaryGroupOf (splitGram ϱ T)

/-- The moved frame vectors `y⁻¹ f_a`: the columns of `y⁻¹` at the frame indices `besselFrame a`,
viewed in Euclidean space. -/
abbrev besselFrameVector (y : G) : Fin (ϱ + 1) → EuclideanSpace 𝕜 (BesselIndex ϱ κ) :=
  unitaryGroupOf.invColumn besselFrame y

/-- Left multiplication by an isometry that fixes every frame vector does not move the frame
vectors of `y⁻¹`. -/
theorem besselFrameVector_mul_of_mem_frameFixingSubgroup {s : G}
    (hs : s ∈ frameFixingSubgroup ϱ T) (y : G) :
    besselFrameVector (s * y) = besselFrameVector y := by
  -- `s⁻¹` fixes the matrix `E` of frame columns, so `(s y)⁻¹ E = y⁻¹ (s⁻¹ E) = y⁻¹ E`
  have hE := congrArg
    (((y⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * ·)
    (mem_frameFixingSubgroup_iff_mul_frameColumns.1 (inv_mem hs))
  simp only [Matrix.mul_submatrix_one] at hE
  funext a
  ext i
  simpa [_root_.mul_inv_rev, Matrix.mul_apply] using congrFun₂ hE i a

/-- The Gram–Schmidt coefficients of the moved frame depend continuously on the isometry. -/
theorem continuous_gramSchmidtCoeffs_besselFrameVector :
    Continuous fun y : G ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (besselFrameVector y) :=
  Continuous.gramSchmidtCoeffs (continuous_pi (unitaryGroupOf.continuous_invColumn besselFrame))
    (unitaryGroupOf.linearIndependent_invColumn besselFrame_injective)

end TauCeti
