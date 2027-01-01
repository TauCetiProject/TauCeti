/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special.InvariantPolynomial
import TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Trace

/-!
# The Cartan form of the trace form of `SU(n)`

For `𝕜 = ℝ` or `ℂ`, let `f(X, Y) = Re tr(X Y)` be the trace form of `Matrix.specialUnitaryGroup n 𝕜`
(`Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`). For a smooth map `O : M → SU(n)`, the
pullback of its Cartan form `ω_f` (`TauCeti.Lie.cartanForm`) takes on three tangent vectors the
value

`Re tr(R(u) (R(v) R(w) - R(w) R(v)))`, `R(v) = dO(v) O⋆`,

(`Matrix.specialUnitaryGroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`), so that
`O^* ω_f = ⅓ Re tr((dO O⁻¹)³)`. As for the smooth structure of `SU(n)`, matrices carry the `ℓ²`
operator norm. The version for the closed subgroups of `U(n)` is
`ClosedSubgroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`.

## Main results

* `Matrix.specialUnitaryGroup.mpullback_cartanForm_reTraceInvariantPolynomial_apply`: the pullback
  of the Cartan form of `f(X, Y) = Re tr(X Y)` in matrix coordinates.

## References

* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the Cartan form `T_f(-θ_R)`).
-/

public section

open Manifold TauCeti
open scoped ContDiff Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The Cartan form of the trace form of `SU(n)` in matrix coordinates.** For a smooth map
`O : M → SU(n)` and `f(X, Y) = Re tr(X Y)`,
`(O^* ω_f)(u, v, w) = Re tr(R(u) (R(v) R(w) - R(w) R(v)))` with `R(v) = dO(v) O⋆`. -/
theorem mpullback_cartanForm_reTraceInvariantPolynomial_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {J : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
    {O : M → specialUnitaryGroup n 𝕜} (hO : ContMDiff J (model n 𝕜) ∞ O) (x : M)
    (u v w : TangentSpace J x) :
    letI R (z : TangentSpace J x) : Matrix n n 𝕜 :=
      mvfderiv J (fun y ↦ (O y : Matrix n n 𝕜)) x z * star (O x : Matrix n n 𝕜)
    (SmoothForm.mpullback O hO (Lie.cartanForm (k := 1)
        (GroupLieAlgebra.bracketCLM (model n 𝕜) (specialUnitaryGroup n 𝕜))
        (reTraceInvariantPolynomial n 𝕜))).val x ![u, v, w] =
      RCLike.re (R u * (R v * R w - R w * R v)).trace := by
  have h := Lie.mpullback_cartanForm_traceInvariantPolynomial_apply
    (GroupLieAlgebra.bracketCLM_apply (model n 𝕜) (specialUnitaryGroup n 𝕜))
    (ρ := (specialUnitaryGroup n 𝕜).subtype) (contMDiff_val.of_le (by norm_cast))
    (reTraceCLM n 𝕜) reTraceCLM_mul_comm hO x u v w
  -- The inverse of a special unitary matrix is its conjugate transpose.
  have hinv : (specialUnitaryGroup n 𝕜).subtype (O x)⁻¹ = star (O x : Matrix n n 𝕜) := by
    rw [Submonoid.coe_subtype, ← star_eq_inv, coe_star]
  rw [← reTraceInvariantPolynomial_def, hinv, Submonoid.coe_subtype] at h
  -- `reTraceCLM` is stated for the product topology of the matrices, which agrees with that of the
  -- operator norm.
  exact h.trans (reTraceCLM_apply _)

end Matrix.specialUnitaryGroup
