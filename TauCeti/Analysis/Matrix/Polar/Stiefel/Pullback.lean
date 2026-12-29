/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Rectangular
public import TauCeti.Analysis.Optimization.SmoothOnOpBall
public import TauCeti.LinearAlgebra.Matrix.NewtonSchulz
import TauCeti.Analysis.Matrix.Polar.Norm
import TauCeti.Analysis.Matrix.Polar.Stiefel.Distance
import TauCeti.Analysis.Matrix.Polar.Stiefel.NewtonSchulz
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

Since the polar retraction also moves `X` by at most the step, `‖R - X‖ ≤ ‖Z‖`
(`Matrix.frobenius_norm_polarFactor_add_sub_le_of_tangent`), the distance term can be replaced
by `‖Z‖²` too, giving the pullback bound with an explicit constant,

`f R ≤ f X + tr((gradf X)ᵀ Z) + ((L + G) / 2) ‖Z‖²`

(`TauCeti.SmoothOnOpBall.apply_polarFactor_add_le_add_trace_add_mul_sq_of_tangent`). This is
the constant `L α² / 2 + G β` of Boumal, Absil and Cartis with `α = 1` and `β = 1 / 2`.

One or more Newton–Schulz steps can replace the polar factor when `‖Z‖_op ≤ √2`. The
absolute change to the cost is at most `(3 / 8) G ‖Z‖_op² ‖Z‖²` whenever `f` is
`G`-Lipschitz on the operator-norm unit ball in Frobenius distance. This includes
the endpoint, where the iterate can lose rank but still belongs to that ball.
Differentiability is used only for the descent estimate.

## References

* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex
  optimization on manifolds*, IMA J. Numer. Anal. 39 (2019); arXiv:1605.08101v2, Lemma 4 and
  Appendix B.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, (7.24).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius NNReal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

namespace TauCeti.SmoothOnOpBall

variable {f : Matrix m n ℝ → ℝ} {gradf : Matrix m n ℝ → Matrix m n ℝ} {L G : ℝ}

/-- **Pullback through the Stiefel polar retraction.** If `Xᵀ X = 1` and `Z` is tangent at `X`,
then `f R ≤ f X + tr((gradf X)ᵀ Z) + (L / 2) ‖R - X‖² + (G / 2) ‖Z‖²` for the polar factor `R`
of `X + Z`. -/
theorem apply_polarFactor_add_le_of_tangent (hf : SmoothOnOpBall f gradf L G)
    {X Z : Matrix m n ℝ} (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    f (X + Z).polarFactor ≤ f X + Matrix.trace ((gradf X)ᵀ * Z) +
      L / 2 * ‖(X + Z).polarFactor - X‖ ^ 2 + G / 2 * ‖Z‖ ^ 2 := by
  have h := hf.le_add_trace_add_add (mem_opUnitBall_of_transpose_mul_self_eq_one hX)
    (X + Z).polarFactor_mem_opUnitBall Z
  have hrem : G * ‖(X + Z).polarFactor - X - Z‖ ≤ G * (‖Z‖ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (X.frobenius_norm_polarFactor_add_sub_sub_le_of_tangent hX hZ)
      hf.bound_nonneg
  linarith

/-- **The pullback constant of the polar retraction.** If `Xᵀ X = 1` and `Z` is tangent at `X`,
then `f R ≤ f X + tr((gradf X)ᵀ Z) + ((L + G) / 2) ‖Z‖²` for the polar factor `R` of `X + Z`. -/
theorem apply_polarFactor_add_le_add_trace_add_mul_sq_of_tangent
    (hf : SmoothOnOpBall f gradf L G) {X Z : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    f (X + Z).polarFactor ≤ f X + Matrix.trace ((gradf X)ᵀ * Z) + (L + G) / 2 * ‖Z‖ ^ 2 := by
  have hα : ‖(X + Z).polarFactor - X‖ ≤ 1 * ‖Z‖ := by
    rw [one_mul]
    exact X.frobenius_norm_polarFactor_add_sub_le_of_tangent hX hZ
  have hβ : ‖(X + Z).polarFactor - X - Z‖ ≤ 1 / 2 * ‖Z‖ ^ 2 := by
    rw [one_div_mul_eq_div]
    exact X.frobenius_norm_polarFactor_add_sub_sub_le_of_tangent hX hZ
  have h := hf.le_add_trace_add_mul_sq (mem_opUnitBall_of_transpose_mul_self_eq_one hX)
    (X + Z).polarFactor_mem_opUnitBall hα hβ
  have hc : L * 1 ^ 2 / 2 + G * (1 / 2) = (L + G) / 2 := by ring
  rwa [hc] at h

/-- **Cost of replacing the polar factor by Newton–Schulz iterates.** The error is
fourth order in the tangent step for a Lipschitz cost, uniformly in the positive
iteration count. -/
theorem _root_.LipschitzOnWith.abs_sub_apply_polarFactor_le_of_newtonSchulz_iterate
    {G : ℝ≥0} (hf : LipschitzOnWith G f (opUnitBall m n))
    {X Z : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hop : ‖(Matrix.toEuclideanLin Z).toContinuousLinearMap‖ ≤ Real.sqrt 2)
    {k : ℕ} (hk : k ≠ 0) :
    |f (Matrix.newtonSchulz^[k] (X + Z)) - f (X + Z).polarFactor| ≤
      3 / 8 * (G : ℝ) * ‖(Matrix.toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 * ‖Z‖ ^ 2 := by
  have hmem : Matrix.newtonSchulz^[k] (X + Z) ∈ opUnitBall m n :=
    mem_opUnitBall.mpr <| X.opNorm_newtonSchulz_iterate_add_le_one_of_tangent hX hZ
      (hop.trans (Real.sqrt_le_sqrt (by norm_num))) hk
  have h := hf.dist_le_mul _ hmem _ (X + Z).polarFactor_mem_opUnitBall
  rw [Real.dist_eq, dist_eq_norm] at h
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_left
    (X.frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent hX hZ hop hk)
    G.coe_nonneg).trans_eq (by ring)

/-- **Newton–Schulz pullback bound.** For a tangent step of operator norm at most `√2`,
the quadratic pullback coefficient increases by at most `(3 / 8) G ‖Z‖_op²`. -/
theorem apply_newtonSchulz_iterate_add_le_of_tangent
    (hf : SmoothOnOpBall f gradf L G) {X Z : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hop : ‖(Matrix.toEuclideanLin Z).toContinuousLinearMap‖ ≤ Real.sqrt 2)
    {k : ℕ} (hk : k ≠ 0) :
    f (Matrix.newtonSchulz^[k] (X + Z)) ≤ f X + Matrix.trace ((gradf X)ᵀ * Z) +
      ((L + G) / 2 + 3 / 8 * G * ‖(Matrix.toEuclideanLin Z).toContinuousLinearMap‖ ^ 2) *
        ‖Z‖ ^ 2 := by
  rw [add_mul, ← add_assoc]
  have hlip : LipschitzOnWith ⟨G, hf.bound_nonneg⟩ f (opUnitBall m n) := by
    refine LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact hf.abs_sub_le hB hA
  have h := (abs_le.mp
    (hlip.abs_sub_apply_polarFactor_le_of_newtonSchulz_iterate hX hZ hop hk)).2
  exact (sub_le_iff_le_add'.mp h).trans
    (add_le_add (hf.apply_polarFactor_add_le_add_trace_add_mul_sq_of_tangent hX hZ) le_rfl)

end TauCeti.SmoothOnOpBall
