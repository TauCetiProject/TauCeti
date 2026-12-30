/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
import TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Trace

/-!
# The Cartan form of the trace form of a closed subgroup of `U(n)`

Let `G` be a closed subgroup of the unitary matrix group `U(n)` over `ℝ` or `ℂ`. The trace form
`f(X, Y) = Re tr(X Y)` on the Lie algebra of `G` is an invariant polynomial of degree two
(`ClosedSubgroup.reTraceInvariantPolynomial`), minus the inner product
`ClosedSubgroup.matrixTraceForm`. For a smooth map `O : M → G`, the pullback of its Cartan form
`ω_f` (`TauCeti.Lie.cartanForm`) takes on three tangent vectors the value

`Re tr(R(u) (R(v) R(w) - R(w) R(v)))`, `R(v) = dO(v) O⋆`,

(`ClosedSubgroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`), so that
`O^* ω_f = ⅓ Re tr((dO O⁻¹)³)`. This is also the transgression form of the pure gauge `-dO O⁻¹`, by
`TauCeti.Lie.gaugeTransgression_mpullback_inv_leftMaurerCartanForm`.

## Main definitions

* `ClosedSubgroup.reTraceInvariantPolynomial`: the invariant polynomial `f(X, Y) = Re tr(X Y)`.

## Main results

* `ClosedSubgroup.reTraceInvariantPolynomial_apply_eq_neg_matrixTraceForm`: it is minus the inner
  product `ClosedSubgroup.matrixTraceForm`.
* `ClosedSubgroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`: the pullback of its Cartan
  form in matrix coordinates.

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

/-- The matrix inclusion of a closed unitary subgroup as a homomorphism of monoids. -/
private def matrixInclusionHom : G →* Matrix n n 𝕜 :=
  (SubmonoidClass.subtype (Matrix.unitaryGroup n 𝕜)).comp (SubmonoidClass.subtype G)

private theorem coe_matrixInclusionHom :
    ⇑(matrixInclusionHom G) = fun g : G ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) :=
  rfl

/-- The real part of the trace, as a continuous real-linear map. -/
private def reTrace : Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (RCLike.reLm ∘ₗ Matrix.traceLinearMap n ℝ 𝕜)

private theorem reTrace_apply (X : Matrix n n 𝕜) : reTrace X = RCLike.re X.trace :=
  rfl

private theorem reTrace_mul_comm (X Y : Matrix n n 𝕜) : reTrace (X * Y) = reTrace (Y * X) := by
  rw [reTrace_apply, reTrace_apply, Matrix.trace_mul_comm]

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` of degree two on the Lie algebra of a closed
subgroup `G` of `U(n)`. It is minus the inner product `ClosedSubgroup.matrixTraceForm`
(`ClosedSubgroup.reTraceInvariantPolynomial_apply_eq_neg_matrixTraceForm`). -/
def reTraceInvariantPolynomial : invariantPolynomials 𝓘(ℝ, G.modelSpace) G ℝ 2 :=
  traceInvariantPolynomial (I := 𝓘(ℝ, G.modelSpace)) (matrixInclusionHom G) reTrace
    reTrace_mul_comm 2

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)`, for the matrices of `X` and `Y` given by the
differential of the inclusion of `G` in the matrices. -/
theorem reTraceInvariantPolynomial_apply (X Y : G.modelSpace) :
    G.reTraceInvariantPolynomial.val ![X, Y] =
      RCLike.re (G.matrixInclusionDeriv X * G.matrixInclusionDeriv Y).trace := by
  rw [matrixInclusionDeriv_apply, matrixInclusionDeriv_apply]
  exact traceInvariantPolynomial_two_apply (matrixInclusionHom G) reTrace reTrace_mul_comm X Y

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` is minus the inner product
`ClosedSubgroup.matrixTraceForm` of the matrix Lie algebra. -/
theorem reTraceInvariantPolynomial_apply_eq_neg_matrixTraceForm (X Y : G.modelSpace) :
    G.reTraceInvariantPolynomial.val ![X, Y] =
      -G.matrixTraceForm (G.groupLieAlgebraEquivMatrixLieAlgebra X)
        (G.groupLieAlgebraEquivMatrixLieAlgebra Y) := by
  rw [reTraceInvariantPolynomial_apply, ← coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    ← coe_groupLieAlgebraEquivMatrixLieAlgebra_apply]
  -- `matrixTraceForm` is stated for the product topology of the matrices, which agrees with that of
  -- the operator norm.
  have h := G.matrixTraceForm_apply (G.groupLieAlgebraEquivMatrixLieAlgebra X)
    (G.groupLieAlgebraEquivMatrixLieAlgebra Y)
  exact ((congrArg Neg.neg h).trans (neg_neg _)).symm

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
  have hρ : ContMDiff 𝓘(ℝ, G.modelSpace) 𝓘(ℝ, Matrix n n 𝕜) 2 (matrixInclusionHom G) :=
    (contMDiff_subtypeVal_subtypeVal G).of_le (by norm_cast)
  exact mpullback_cartanForm_traceInvariantPolynomial_apply hβ hρ reTrace reTrace_mul_comm hO x
    u v w

end ClosedSubgroup
