/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Topology.Algebra.Quaternion.Unitary
import TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Quaternion

/-!
# The integral of the Cartan form over `SU(2)`

The unit sphere `S³` of `ℝ⁴` is identified with `SU(2)` by the matrices of unit quaternions,

`Φ(x₁, x₂, x₃, x₄) = !![x₁ + i x₂, x₃ + i x₄; -x₃ + i x₄, x₁ - i x₂]`

(`Matrix.specialUnitaryGroup.ofSphere`, `Matrix.specialUnitaryGroup.coe_ofSphere_eq`). Let `ω_f` be
the Cartan form (`TauCeti.Lie.cartanForm`) of the invariant polynomial `f(X, Y) = Re tr(X Y)` on the
Lie algebra of `SU(2)` (`Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`). This file proves
that `Φ^* ω_f = -4 vol(x, ·, ·, ·)`, minus four times the volume form of the round sphere, and that

`∫_{S³} Φ^* ω_f = -8π²`

for the outward-normal orientation of `S³` in `ℝ⁴` with its standard orientation. Both are the case
`τ(j p) = Re tr(j p) = 2 Re p` of the computation for the unit quaternions in
`TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Quaternion`.

As for the smooth structure of `SU(2)`, matrices carry the `ℓ²` operator norm.

## Main definitions

* `Matrix.specialUnitaryGroup.ofSphere`: the homeomorphism `Φ : S³ ≃ₜ SU(2)`.
* `Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`: the invariant polynomial
  `f(X, Y) = Re tr(X Y)` of `SU(n)`.

## Main results

* `Matrix.specialUnitaryGroup.contMDiff_ofSphere`: `Φ` is smooth.
* `Matrix.specialUnitaryGroup.mpullback_ofSphere_cartanForm`: `Φ^* ω_f = -4 vol(x, ·, ·, ·)`.
* `Matrix.specialUnitaryGroup.integralTopForm_mpullback_ofSphere_cartanForm`:
  `∫_{S³} Φ^* ω_f = -8π²`.

## References

* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the Cartan form `T_f(-θ_R)`).
-/

public section

noncomputable section

open Manifold Metric Module Quaternion TauCeti
open scoped ContDiff Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField finrank_euclideanSpace_fin_succ_fact

section Trace

variable (n 𝕜 : Type*) [Fintype n] [RCLike 𝕜]

/-- The real part of the trace, as a real-linear map continuous for the `ℓ²` operator norm. -/
private def reTrace : Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (RCLike.reLm ∘ₗ Matrix.traceLinearMap n ℝ 𝕜)

private theorem reTrace_apply (X : Matrix n n 𝕜) : reTrace n 𝕜 X = RCLike.re X.trace :=
  rfl

private theorem reTrace_mul_comm (X Y : Matrix n n 𝕜) :
    reTrace n 𝕜 (X * Y) = reTrace n 𝕜 (Y * X) := by
  rw [reTrace_apply, reTrace_apply, Matrix.trace_mul_comm]

variable [DecidableEq n]

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` of degree two on the Lie algebra of `SU(n)`. -/
def reTraceInvariantPolynomial :
    Lie.invariantPolynomials (model n 𝕜) (specialUnitaryGroup n 𝕜) ℝ 2 :=
  Lie.traceInvariantPolynomial (I := model n 𝕜) (specialUnitaryGroup n 𝕜).subtype (reTrace n 𝕜)
    (reTrace_mul_comm n 𝕜) 2

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)`, for the matrices of `X` and `Y` given by the
differential of the inclusion of `SU(n)` in the matrices. -/
theorem reTraceInvariantPolynomial_apply
    (X Y : GroupLieAlgebra (model n 𝕜) (specialUnitaryGroup n 𝕜)) :
    (reTraceInvariantPolynomial n 𝕜).val ![X, Y] =
      RCLike.re (mvfderiv (model n 𝕜) (Subtype.val : specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) 1 X *
        mvfderiv (model n 𝕜) (Subtype.val : specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) 1 Y).trace :=
  Lie.traceInvariantPolynomial_two_apply (I := model n 𝕜) (specialUnitaryGroup n 𝕜).subtype
    (reTrace n 𝕜) (reTrace_mul_comm n 𝕜) X Y

end Trace

/-- The identification `Φ : S³ ≃ₜ SU(2)` of the unit sphere of `ℝ⁴` with the special unitary group
of degree two, which sends `x` to the matrix of the unit quaternion with coordinates `x`. -/
def ofSphere : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ specialUnitaryGroup (Fin 2) ℂ :=
  unitaryHomeomorphEuclideanSphere.symm.trans
    unitaryContinuousMulEquivSpecialUnitaryGroup.toHomeomorph

/-- The matrix of `Matrix.specialUnitaryGroup.ofSphere x` is that of the quaternion with
coordinates `x`. -/
@[simp]
theorem coe_ofSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (ofSphere x : Matrix (Fin 2) (Fin 2) ℂ) =
      toComplexMatrix (linearIsometryEquivTuple.symm x) := by
  rw [ofSphere, Homeomorph.trans_apply, ContinuousMulEquiv.toHomeomorph_eq_ofClass,
    Homeomorph.coe_ofClass, unitaryContinuousMulEquivSpecialUnitaryGroup_apply,
    coe_unitaryEquivSpecialUnitaryGroup_apply,
    coe_unitaryHomeomorphEuclideanSphere_symm_apply]

/-- The entries of the matrix of `Matrix.specialUnitaryGroup.ofSphere x`. -/
theorem coe_ofSphere_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (ofSphere x : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(x.val 0 : ℂ) + x.val 1 * Complex.I, (x.val 2 : ℂ) + x.val 3 * Complex.I;
        -(x.val 2 : ℂ) + x.val 3 * Complex.I, (x.val 0 : ℂ) - x.val 1 * Complex.I] := by
  rw [coe_ofSphere, toComplexMatrix_apply, linearIsometryEquivTuple_symm_apply]

/-- The identification of `S³` with `SU(2)` is smooth. -/
theorem contMDiff_ofSphere : ContMDiff (𝓡 3) (model (Fin 2) ℂ) ∞ ofSphere := by
  rw [contMDiff_iff]
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap (toComplexMatrix.toAlgHom.toLinearMap ∘ₗ
      linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap)
  have hT : (fun x ↦ (ofSphere x : Matrix (Fin 2) (Fin 2) ℂ)) = T ∘ Subtype.val :=
    funext coe_ofSphere
  rw [hT]
  exact T.contMDiff.comp (contMDiff_coe_sphere (n := 3))

private theorem reTrace_toComplexMatrix (p : ℍ[ℝ]) :
    reTrace (Fin 2) ℂ (toComplexMatrix.toAlgHom p) = 2 * p.re := by
  refine (congrArg Complex.re (trace_toComplexMatrix p)).trans ?_
  rw [Complex.ofReal_re]

/-- **The Cartan form of `SU(2)` on the three-sphere**: the pullback to `S³` of the Cartan form of
`f(X, Y) = Re tr(X Y)` is `-4 vol(x, ·, ·, ·)`, minus four times the volume form of the unit sphere
of `ℝ⁴` with its standard orientation. -/
theorem mpullback_ofSphere_cartanForm :
    SmoothForm.mpullback ofSphere contMDiff_ofSphere
        (Lie.cartanForm (k := 1)
          (GroupLieAlgebra.bracketCLM (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
          (reTraceInvariantPolynomial (Fin 2) ℂ)) =
      (-4 : ℝ) • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereVolumeForm := by
  have h := Lie.mpullback_cartanForm_eq_smul_sphereVolumeForm
    (GroupLieAlgebra.bracketCLM_apply (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
    (ρ := (specialUnitaryGroup (Fin 2) ℂ).subtype) (contMDiff_val.of_le (by norm_cast))
    (reTrace_mul_comm (Fin 2) ℂ) reTrace_toComplexMatrix contMDiff_ofSphere coe_ofSphere
  rw [show (-4 : ℝ) = -(2 * 2) by norm_num]
  exact h

/-- **The integral of the Cartan form over `SU(2)`** is `-8π²`: for the Cartan form `ω_f` of
`f(X, Y) = Re tr(X Y)` and the identification `Φ : S³ → SU(2)`, `∫_{S³} Φ^* ω_f = -8π²`, where
`S³` carries the outward-normal orientation of the standard orientation of `ℝ⁴`. -/
theorem integralTopForm_mpullback_ofSphere_cartanForm :
    integralTopForm (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
        (SmoothForm.mpullback ofSphere contMDiff_ofSphere
          (Lie.cartanForm (k := 1)
            (GroupLieAlgebra.bracketCLM (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
            (reTraceInvariantPolynomial (Fin 2) ℂ))).val = -(8 * Real.pi ^ 2) := by
  have h := Lie.integralTopForm_mpullback_cartanForm_sphere
    (GroupLieAlgebra.bracketCLM_apply (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
    (ρ := (specialUnitaryGroup (Fin 2) ℂ).subtype) (contMDiff_val.of_le (by norm_cast))
    (reTrace_mul_comm (Fin 2) ℂ) reTrace_toComplexMatrix contMDiff_ofSphere coe_ofSphere
  rw [show (8 : ℝ) = 4 * 2 by norm_num]
  exact h

end Matrix.specialUnitaryGroup
