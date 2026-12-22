/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# The moved Bessel frame of the split form

For an isometry `y` of the split form `splitGram ϱ T` over `𝕜 = ℝ` or `ℂ`, the moved frame
consists of the vectors `y⁻¹ f_a`, `a = 0, …, ϱ`, where `f_a = besselFrame a` are the frame
vectors `e_1, …, e_ϱ, z`. They are the frame columns of `y⁻¹`, viewed in Euclidean space.

They are linearly independent and depend continuously on `y`, and left multiplication of `y` by an
isometry fixing the frame does not change them. Their Euclidean Gram–Schmidt residuals and the
coefficients of the frame in these residuals (`InnerProductSpace.gramSchmidtCoeffs`) are
therefore continuous and invariant under the frame-fixing subgroup.

## Main definitions

* `TauCeti.besselFrameVector`: the moved frame vector `y⁻¹ f_a`.

## Main statements

* `TauCeti.linearIndependent_besselFrameVector`, `TauCeti.continuous_besselFrameVector`.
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

/-- The moved frame vector `y⁻¹ f_a`: the column of `y⁻¹` at the frame index `besselFrame a`,
viewed in Euclidean space. -/
def besselFrameVector (y : G) (a : Fin (ϱ + 1)) : EuclideanSpace 𝕜 (BesselIndex ϱ κ) :=
  WithLp.toLp 2 fun i ↦
    ((y⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) i
      (besselFrame a)

@[simp]
theorem besselFrameVector_apply (y : G) (a : Fin (ϱ + 1)) (i : BesselIndex ϱ κ) :
    besselFrameVector y a i =
      ((y⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) i
        (besselFrame a) :=
  (rfl)

/-- The moved frame vectors are linearly independent: they are distinct columns of an invertible
matrix. -/
theorem linearIndependent_besselFrameVector (y : G) :
    LinearIndependent 𝕜 (besselFrameVector y) := by
  let A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜 := ↑(y⁻¹ : GL (BesselIndex ϱ κ) 𝕜)
  have hA : LinearIndependent 𝕜 A.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr (y⁻¹ : GL (BesselIndex ϱ κ) 𝕜).isUnit
  let e := (WithLp.linearEquiv 2 𝕜 (BesselIndex ϱ κ → 𝕜)).symm
  exact (hA.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)).comp _
    besselFrame_injective

/-- Each moved frame vector is continuous in the isometry. -/
theorem continuous_besselFrameVector (a : Fin (ϱ + 1)) :
    Continuous fun y : G ↦ besselFrameVector y a := by
  have hc := (unitaryGroupOf.continuous_val (A := splitGram ϱ T)).comp
    (continuous_inv : Continuous fun y : G ↦ y⁻¹)
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (continuous_apply _).comp ((continuous_apply i).comp hc)

/-- Left multiplication by an isometry that fixes every frame vector does not move the frame
vectors of `y⁻¹`. -/
theorem besselFrameVector_mul_of_mem_frameFixingSubgroup {s : G}
    (hs : s ∈ frameFixingSubgroup ϱ T) (y : G) :
    besselFrameVector (s * y) = besselFrameVector y := by
  have hs' := (mem_frameFixingSubgroup ϱ T).1 (inv_mem hs)
  -- the frame columns of `s⁻¹` are those of the identity
  have hcol (j : BesselIndex ϱ κ) (a : Fin (ϱ + 1)) :
      ((s⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) j
        (besselFrame a) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) j (besselFrame a) := by
    simpa only [Subgroup.coe_inv] using hs' j _ ⟨a, rfl⟩
  -- `(s y)⁻¹ = y⁻¹ s⁻¹`
  have hmat : ((((s * y : G) : GL (BesselIndex ϱ κ) 𝕜)⁻¹ : GL (BesselIndex ϱ κ) 𝕜) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) =
      ((y⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) *
        ((s⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) := by
    rw [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul]
  funext a
  ext i
  rw [besselFrameVector_apply, besselFrameVector_apply, hmat, Matrix.mul_apply,
    Finset.sum_eq_single (besselFrame a)]
  · rw [hcol, Matrix.one_apply_eq, mul_one]
  · intro j _ hj
    rw [hcol, Matrix.one_apply_ne hj, mul_zero]
  · simp

/-- The Gram–Schmidt coefficients of the moved frame depend continuously on the isometry. -/
theorem continuous_gramSchmidtCoeffs_besselFrameVector :
    Continuous fun y : G ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (besselFrameVector y) :=
  Continuous.gramSchmidtCoeffs (continuous_pi continuous_besselFrameVector)
    linearIndependent_besselFrameVector

/-- The Gram–Schmidt coefficients of the moved frame do not change under left multiplication by an
isometry fixing the frame. -/
theorem gramSchmidtCoeffs_besselFrameVector_mul_of_mem_frameFixingSubgroup {s : G}
    (hs : s ∈ frameFixingSubgroup ϱ T) (y : G) :
    gramSchmidtCoeffs (𝕜 := 𝕜) (besselFrameVector (s * y)) =
      gramSchmidtCoeffs (besselFrameVector y) := by
  rw [besselFrameVector_mul_of_mem_frameFixingSubgroup hs]

end TauCeti
