/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Complex derivatives determined by the commutant of a Hermitian involution

Let `J` be a Hermitian involution. If `Φ` has the complex derivative `D` at `1`, and along every
`Y` of `𝔲(J)` commuting with `J` the curve `t ↦ Φ (expU (t • Y))` has the derivative `φ Y` at `0`
for a complex linear map `φ`, then `D x = φ x` for every `x` commuting with `J`.

For `J = diag ε` the matrices commuting with `J` are the block diagonal ones, and the `Y` above
span the Lie algebra of the maximal compact subgroup `K_ε`: a complex derivative at `1` is
determined by derivatives along `K_ε`.

## Provenance

Adapted from `New.fderiv_eq_on_blockDiagAlg` in
`src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), generalized
from `diag ε` to a Hermitian involution `J` and to values in a complex normed space.
-/

public section

open Matrix

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {n V : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {J : Matrix n n ℂ}

/-- For a Hermitian involution `J`, the unitary part of a matrix commuting with `J` commutes
with `J`. -/
theorem commute_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) {x : Matrix n n ℂ}
    (hx : Commute x J) : Commute (unitaryLiePart hJ hJJ x : Matrix n n ℂ) J := by
  have hxh : Commute xᴴ J := by
    simpa [Commute, SemiconjBy, conjTranspose_mul, hJ] using
      congrArg conjTranspose hx.eq.symm
  rw [coe_unitaryLiePart]
  refine (hx.sub_left ?_).smul_left _
  -- `J * xᴴ * J = xᴴ * (J * J) = xᴴ`, which commutes with `J`.
  rwa [hxh.eq.symm, Matrix.mul_assoc, hJJ, Matrix.mul_one]

/-- **A complex derivative is determined by the directions commuting with `J`.** Let `J` be a
Hermitian involution and let `Φ` have the complex derivative `D` at `1`. If for every `Y` of
`𝔲(J)` commuting with `J` the curve `t ↦ Φ (expU (t • Y))` has the derivative `φ Y` at `0`,
for a complex linear map `φ`, then `D x = φ x` for every `x` commuting with `J`. -/
theorem hasFDerivAt_apply_eq_of_commute (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {Φ : Matrix n n ℂ → V} {D : Matrix n n ℂ →L[ℂ] V} (hΦ : HasFDerivAt Φ D 1)
    (φ : Matrix n n ℂ →ₗ[ℂ] V)
    (h_deriv : ∀ Y : unitaryLieAlgebraOf J, Commute (Y : Matrix n n ℂ) J →
      HasDerivAt (fun t : ℝ ↦ Φ (expU (t • Y)).val.val) (φ Y) 0)
    {x : Matrix n n ℂ} (hx : Commute x J) : D x = φ x := by
  have h_lie (Y : unitaryLieAlgebraOf J) (hY : Commute (Y : Matrix n n ℂ) J) :
      D Y = φ Y := by
    -- the chain rule along `t ↦ expU (t • Y)`, which starts at `1` with velocity `Y`
    have h_curve := hasDerivAt_const_mul_expU_smul_const Y 1 0
    simp only [one_mul, zero_smul, expU_zero, OneMemClass.coe_one, Units.val_one] at h_curve
    exact ((hΦ.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h_curve (by simp)).unique
      (h_deriv Y hY)
  have hx' : Commute (-Complex.I • x) J := hx.smul_left _
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ x, map_add, map_add, map_smul, map_smul,
    h_lie _ (commute_unitaryLiePart hJ hJJ hx), h_lie _ (commute_unitaryLiePart hJ hJJ hx')]

end TauCeti
