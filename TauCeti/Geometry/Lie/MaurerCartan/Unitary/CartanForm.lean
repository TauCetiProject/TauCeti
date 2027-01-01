/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.Subgroup.Unitary.InvariantPolynomial
import TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Trace

/-!
# The Cartan form of the trace form of a closed subgroup of `U(n)`

Let `G` be a closed subgroup of the unitary matrix group `U(n)` over `ℝ` or `ℂ`. The trace form
`f(X, Y) = Re tr(X Y)` on the Lie algebra of `G` is an invariant polynomial of degree two
(`ClosedSubgroup.reTraceInvariantPolynomial`). For a smooth map `O : M → G`, the pullback of its
Cartan form `ω_f` (`TauCeti.Lie.cartanForm`) takes on three tangent vectors the value

`Re tr(R(u) (R(v) R(w) - R(w) R(v)))`, `R(v) = dO(v) O⋆`,

(`ClosedSubgroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`), so that
`O^* ω_f = ⅓ Re tr((dO O⁻¹)³)`. This is also the transgression form of the pure gauge `-dO O⁻¹`, by
`TauCeti.Lie.gaugeTransgression_mpullback_inv_leftMaurerCartanForm`.

The version for Mathlib's `Matrix.specialUnitaryGroup n 𝕜`, with its native smooth structure, is
`Matrix.specialUnitaryGroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`.

## Main results

* `ClosedSubgroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`: the pullback of the Cartan
  form of `f(X, Y) = Re tr(X Y)` in matrix coordinates.

## References

* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the Cartan form `T_f(-θ_R)`).
-/

public section

noncomputable section

open Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- **The Cartan form of the trace form in matrix coordinates.** For a smooth map `O : M → G` to a
closed subgroup of `U(n)` and `f(X, Y) = Re tr(X Y)`,
`(O^* ω_f)(u, v, w) = Re tr(R(u) (R(v) R(w) - R(w) R(v)))` with `R(v) = dO(v) O⋆`. -/
theorem mpullback_cartanForm_reTraceInvariantPolynomial_apply
    {β : G.modelSpace →L[ℝ] G.modelSpace →L[ℝ] G.modelSpace}
    (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G, β a b = ⁅a, b⁆)
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {J : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
    {O : M → G} (hO : ContMDiff J 𝓘(ℝ, G.modelSpace) ∞ O) (x : M) (u v w : TangentSpace J x) :
    letI R (z : TangentSpace J x) : Matrix n n 𝕜 :=
      mvfderiv J (fun y ↦ ((O y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x z *
        star ((O x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)
    (SmoothForm.mpullback O hO (cartanForm (k := 1) β G.reTraceInvariantPolynomial)).val x
        ![u, v, w] = RCLike.re (R u * (R v * R w - R w * R v)).trace := by
  have hρ : ContMDiff 𝓘(ℝ, G.modelSpace) 𝓘(ℝ, Matrix n n 𝕜) 2 G.matrixInclusionHom := by
    rw [coe_matrixInclusionHom]
    exact (contMDiff_subtypeVal_subtypeVal G).of_le (by norm_cast)
  -- The inverse of a unitary matrix is its conjugate transpose.
  have hinv : G.matrixInclusionHom (O x)⁻¹ =
      star ((O x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
    rw [congrFun G.coe_matrixInclusionHom, InvMemClass.coe_inv, Matrix.UnitaryGroup.inv_val]
  have h := mpullback_cartanForm_traceInvariantPolynomial_apply hβ hρ (Matrix.reTraceCLM n 𝕜)
    Matrix.reTraceCLM_mul_comm hO x u v w
  rw [← reTraceInvariantPolynomial_def, hinv, coe_matrixInclusionHom] at h
  -- `reTraceCLM` is stated for the product topology of the matrices, which agrees with that of the
  -- operator norm.
  exact h.trans (Matrix.reTraceCLM_apply _)

end ClosedSubgroup
