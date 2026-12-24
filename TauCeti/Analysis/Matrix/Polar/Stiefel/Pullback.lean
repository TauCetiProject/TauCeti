/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Rectangular
public import TauCeti.Analysis.Matrix.SmoothOnOpBall
import TauCeti.Analysis.InnerProductSpace.Polar.Norm
import TauCeti.Analysis.Matrix.Polar.Stiefel.Remainder

/-!
# Pulling a smooth cost back through the Stiefel polar retraction

Let `X` be a real matrix with orthonormal columns, `Z` tangent at `X`
(`Xᵀ Z + Zᵀ X = 0`) and `R` the polar factor of `X + Z`. For a cost `f` satisfying
`TauCeti.SmoothOnOpBall f gradf L G` on the operator-norm unit ball `B`, both `X` and `R` lie in
`B`, and the quadratic remainder `‖R - X - Z‖ ≤ ‖Z‖² / 2` of the polar retraction gives

`f R ≤ f X + tr((gradf X)ᵀ Z) + (L / 2) ‖R - X‖² + (G / 2) ‖Z‖²`

(`TauCeti.SmoothOnOpBall.apply_polarFactor_add_le_of_tangent`). The coefficient `G / 2` of the
second-order term is that of Boumal, Absil and Cartis, Appendix B, (29)–(32), with the constant
`β = 1 / 2` of the polar retraction.

## References

* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex
  optimization on manifolds*, IMA J. Numer. Anal. 39 (2019); arXiv:1605.08101v2, Lemma 4 and
  Appendix B.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, (7.24).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The polar factor of every real matrix lies in the operator-norm unit ball. -/
theorem Matrix.polarFactor_mem_opUnitBall (A : Matrix m n ℝ) :
    A.polarFactor ∈ TauCeti.opUnitBall m n := by
  rw [TauCeti.mem_opUnitBall, Matrix.toEuclideanLin_polarFactor,
    ← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  exact LinearMap.opNorm_polarFactor_le_one _

namespace TauCeti.SmoothOnOpBall

variable {f : Matrix m n ℝ → ℝ} {gradf : Matrix m n ℝ → Matrix m n ℝ} {L G : ℝ}

/-- **Pullback through the Stiefel polar retraction.** If `Xᵀ X = 1` and `Z` is tangent at `X`,
then `f R ≤ f X + tr((gradf X)ᵀ Z) + (L / 2) ‖R - X‖² + (G / 2) ‖Z‖²` for the polar factor `R`
of `X + Z`. -/
theorem apply_polarFactor_add_le_of_tangent (hf : SmoothOnOpBall f gradf L G)
    {X Z : Matrix m n ℝ} (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    f (X + Z).polarFactor ≤ f X + Matrix.trace ((gradf X)ᵀ * Z) +
      L / 2 * ‖(X + Z).polarFactor - X‖ ^ 2 + G / 2 * ‖Z‖ ^ 2 := by
  have h := hf.le_add_trace_add_sq_norm_add_norm (mem_opUnitBall_of_transpose_mul_self_eq_one hX)
    (X + Z).polarFactor_mem_opUnitBall Z
  have hrem : G * ‖(X + Z).polarFactor - X - Z‖ ≤ G * (‖Z‖ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (X.frobenius_norm_polarFactor_add_sub_sub_le_of_tangent hX hZ)
      hf.bound_nonneg
  linarith

end TauCeti.SmoothOnOpBall
