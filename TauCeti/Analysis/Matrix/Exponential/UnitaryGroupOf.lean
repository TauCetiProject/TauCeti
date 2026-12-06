/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Ring.Units

/-!
# The exponential and local logarithm of the unitary Lie algebra of a Hermitian form

Let `J` be a complex matrix, the Gram matrix of a Hermitian form, and let `𝔲(J)` be its unitary
Lie algebra `Matrix.unitaryLieAlgebraOf J`. The matrix exponential maps `𝔲(J)` into the unitary
group `Matrix.unitaryGroupOf J`. Conversely, on the open Frobenius ball `‖g - 1‖ < 1 / 2` about
the identity in `Matrix.unitaryGroupOf J`, the Banach-algebra logarithm `NormedSpace.log` lands in
`𝔲(J)` (`TauCeti.log_mem_unitaryLieAlgebraOf`), providing a local inverse `TauCeti.logU` to
`TauCeti.expU` with norm bound `‖logU g‖ ≤ -log (1 - ‖g - 1‖) ≤ 2 ‖g - 1‖`.

## Main definitions

* `TauCeti.expU`: the matrix exponential of an element of `𝔲(J)`, as an element of
  `Matrix.unitaryGroupOf J`.
* `TauCeti.logU`: the matrix logarithm of an element `g ∈ Matrix.unitaryGroupOf J` with
  Frobenius distance `‖g - 1‖ < 1 / 2` from the identity, as an element of `𝔲(J)`.

## Main results

* `TauCeti.hasDerivAt_const_mul_expU_smul_const`: the derivative of the curve
  `s ↦ g * expU (s • Y)`.
* `TauCeti.log_mem_unitaryLieAlgebraOf`: `NormedSpace.log g ∈ 𝔲(J)` when `‖g - 1‖ < 1 / 2`.
* `TauCeti.expU_logU` and `TauCeti.logU_expU`: `logU` and `expU` are mutually inverse near `1`
  and `0`.
* `TauCeti.norm_logU_le_neg_log_one_sub` and `TauCeti.norm_logU_le`: Frobenius norm bounds on
  `logU g`.
* `TauCeti.logU_inv`: `logU g⁻¹ = -logU g` when both `g` and `g⁻¹` lie in the radius-`1 / 2` ball.

## Provenance

Adapted from `New.expU` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`New.DiscreteSeries.exp_logOneAdd`, `New.DiscreteSeries.logOneAdd_mem_unitaryLie`, and
`New.DiscreteSeries.norm_logOneAdd_le` (`src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean`)
of `grh-lean` (<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from the sign-matrix group `U (signMatrix ε)` to
`Matrix.unitaryGroupOf J` for an arbitrary Gram matrix `J` and expressed via Mathlib's
`NormedSpace.log`.
-/

public section

section Operator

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

end Operator

namespace TauCeti

section FrobeniusLog

open Matrix
open scoped Matrix.Norms.Frobenius

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

private local instance : CompleteSpace (Matrix n n ℂ) :=
  FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)

/-- If `g ∈ Matrix.unitaryGroupOf J` lies within Frobenius distance `1 / 2` of the identity, then
its Banach-algebra logarithm `NormedSpace.log g` lies in the unitary Lie algebra `𝔲(J)`. -/
theorem log_mem_unitaryLieAlgebraOf (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    NormedSpace.log (g.val.val : Matrix n n ℂ) ∈ Matrix.unitaryLieAlgebraOf J := by
  set M : Matrix n n ℂ := g.val.val
  have h1 : ‖M - 1‖ < 1 := hg.trans (by norm_num)
  have hinv_lt : ‖(↑g.val⁻¹ : Matrix n n ℂ)ᴴ - 1‖ < 1 := by
    rw [← conjTranspose_one, ← conjTranspose_sub, ← star_eq_conjTranspose, norm_star]
    exact NormedRing.norm_units_inv_sub_one_lt_one g.val hg
  have hform : Mᴴ * J * M = J := by
    simpa only [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose] using g.property
  have hsemi : SemiconjBy J M (↑g.val⁻¹ : Matrix n n ℂ)ᴴ := by
    rw [SemiconjBy]
    have hinv : (↑g.val⁻¹ : Matrix n n ℂ)ᴴ * Mᴴ = 1 := by
      rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
    calc J * M = (↑g.val⁻¹ : Matrix n n ℂ)ᴴ * (Mᴴ * J * M) := by
            simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = (↑g.val⁻¹ : Matrix n n ℂ)ᴴ * J := by rw [hform]
  have hlog := NormedSpace.semiconjBy_log hsemi h1 hinv_lt
  rw [← star_eq_conjTranspose, ← NormedSpace.star_log, star_eq_conjTranspose,
    NormedSpace.log_units_inv_of_norm_sub_one_lt_half g.val hg, conjTranspose_neg] at hlog
  rw [Matrix.mem_unitaryLieAlgebraOf_iff]
  have hlog' : J * NormedSpace.log M = -(NormedSpace.log M)ᴴ * J := hlog.eq
  rw [neg_mul] at hlog'
  exact neg_eq_iff_eq_neg.mp hlog'.symm

/-- The local matrix logarithm `logU : U(J) → 𝔲(J)` on the open Frobenius ball `‖g - 1‖ < 1 / 2`
about the identity. -/
noncomputable def logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) : Matrix.unitaryLieAlgebraOf J :=
  ⟨NormedSpace.log (g.val.val : Matrix n n ℂ), log_mem_unitaryLieAlgebraOf g hg⟩

/-- The matrix underlying `logU g hg` is `NormedSpace.log g`. -/
@[simp]
theorem coe_logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) =
      NormedSpace.log (g.val.val : Matrix n n ℂ) := by
  simp [logU]

/-- The logarithm of the identity in `Matrix.unitaryGroupOf J` is `0`. -/
@[simp]
theorem logU_one (h1 : ‖((1 : Matrix.unitaryGroupOf J).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU (1 : Matrix.unitaryGroupOf J) h1 = 0 := by
  ext
  simp [NormedSpace.log_one]

/-- On the open Frobenius ball `‖g - 1‖ < 1 / 2`, `expU` inverts `logU`. -/
@[simp]
theorem expU_logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    expU (logU g hg) = g := by
  refine Subtype.ext (Units.ext ?_)
  erw [coe_expU, coe_logU]
  exact NormedSpace.exp_log_of_norm_sub_one_lt_one (hg.trans (by norm_num))

/-- For `X ∈ 𝔲(J)` with Frobenius norm `‖X‖ < log 2` and `‖exp X - 1‖ < 1 / 2`, `logU` inverts
`expU`. -/
theorem logU_expU (X : Matrix.unitaryLieAlgebraOf J) (hX : ‖(X : Matrix n n ℂ)‖ < Real.log 2)
    (hX' : ‖((expU X).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU (expU X) hX' = X := by
  refine Subtype.ext ?_
  rw [coe_logU]
  erw [coe_expU]
  exact NormedSpace.log_exp_of_norm_lt_log_two hX

/-- Sharp logarithmic bound on the Frobenius norm of `logU g`. -/
theorem norm_logU_le_neg_log_one_sub (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ‖((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ)‖ ≤
      -Real.log (1 - ‖(g.val.val : Matrix n n ℂ) - 1‖) :=
  NormedSpace.norm_log_le_neg_log_one_sub (hg.trans (by norm_num))

/-- Linear bound on the Frobenius norm of `logU g`: for `‖g - 1‖ < 1 / 2`,
`‖logU g‖ ≤ 2 ‖g - 1‖`. -/
theorem norm_logU_le (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ‖((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ)‖ ≤
      2 * ‖(g.val.val : Matrix n n ℂ) - 1‖ := by
  set r : ℝ := ‖(g.val.val : Matrix n n ℂ) - 1‖
  have hr_pos : 0 < 1 - r := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hr_pos
  refine (norm_logU_le_neg_log_one_sub g hg).trans ?_
  have hdiv : (1 - r)⁻¹ - 1 ≤ 2 * r := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hr_pos]
    nlinarith [norm_nonneg ((g.val.val : Matrix n n ℂ) - 1)]
  linarith

/-- On the radius-`1 / 2` Frobenius ball, `logU` sends inverses to negatives. -/
theorem logU_inv (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹)
    (hg' : ‖((g⁻¹).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU g⁻¹ hg' = -logU g hg := by
  refine Subtype.ext ?_
  rw [coe_logU, NegMemClass.coe_neg, coe_logU, Subgroup.coe_inv]
  exact NormedSpace.log_units_inv_of_norm_sub_one_lt_half g.val hg

end FrobeniusLog

end TauCeti
