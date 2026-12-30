/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special.InvariantPolynomial
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special.Sphere
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Quaternion
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume.Form

/-!
# The integral of the Cartan form over `SU(2)`

The unit sphere `S³` of `ℝ⁴` is identified with `SU(2)` by the matrices of unit quaternions,

`Φ(x₁, x₂, x₃, x₄) = !![x₁ + i x₂, x₃ + i x₄; -x₃ + i x₄, x₁ - i x₂]`,

the inverse of `Matrix.specialUnitaryGroup.homeomorphSphere`
(`Matrix.specialUnitaryGroup.coe_homeomorphSphere_symm_eq`). Let `ω_f` be the Cartan form
(`TauCeti.Lie.cartanForm`) of the invariant polynomial `f(X, Y) = Re tr(X Y)` on the Lie algebra of
`SU(2)` (`Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`). This file proves that
`Φ^* ω_f = -4 vol(x, ·, ·, ·)`, minus four times the volume form of the round sphere, and that

`∫_{S³} Φ^* ω_f = -8π²`

for the outward-normal orientation of `S³` in `ℝ⁴` with its standard orientation. The first is the
case `τ(j p) = Re tr(j p) = 2 Re p` of the computation for the unit quaternions in
`TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Quaternion`, and the second follows from it, as `S³`
has volume `2π²`.

As for the smooth structure of `SU(2)`, matrices carry the `ℓ²` operator norm.

## Main results

* `Matrix.specialUnitaryGroup.mpullback_homeomorphSphere_symm_cartanForm`:
  `Φ^* ω_f = -4 vol(x, ·, ·, ·)`.
* `Matrix.specialUnitaryGroup.integralTopForm_mpullback_homeomorphSphere_symm_cartanForm`:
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

private theorem reTraceCLM_toComplexMatrix (p : ℍ[ℝ]) :
    reTraceCLM (Fin 2) ℂ (toComplexMatrix.toAlgHom p) = 2 * p.re := by
  rw [reTraceCLM_apply, StarAlgHom.coe_toAlgHom, trace_toComplexMatrix, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- **The Cartan form of `SU(2)` on the three-sphere**: the pullback to `S³` of the Cartan form of
`f(X, Y) = Re tr(X Y)` is `-4 vol(x, ·, ·, ·)`, minus four times the volume form of the unit sphere
of `ℝ⁴` with its standard orientation. -/
theorem mpullback_homeomorphSphere_symm_cartanForm :
    SmoothForm.mpullback homeomorphSphere.symm contMDiff_homeomorphSphere_symm
        (Lie.cartanForm (k := 1)
          (GroupLieAlgebra.bracketCLM (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
          (reTraceInvariantPolynomial (Fin 2) ℂ)) =
      (-4 : ℝ) • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereVolumeForm := by
  rw [reTraceInvariantPolynomial_def, Lie.mpullback_cartanForm_eq_smul_sphereVolumeForm
    (GroupLieAlgebra.bracketCLM_apply (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
    (ρ := (specialUnitaryGroup (Fin 2) ℂ).subtype) (contMDiff_val.of_le (by norm_cast))
    reTraceCLM_mul_comm reTraceCLM_toComplexMatrix contMDiff_homeomorphSphere_symm
    coe_homeomorphSphere_symm_apply]
  norm_num

/-- **The integral of the Cartan form over `SU(2)`** is `-8π²`: for the Cartan form `ω_f` of
`f(X, Y) = Re tr(X Y)` and the identification `Φ : S³ → SU(2)`, the inverse of
`Matrix.specialUnitaryGroup.homeomorphSphere`, `∫_{S³} Φ^* ω_f = -8π²`, where `S³` carries the
outward-normal orientation of the standard orientation of `ℝ⁴`. -/
theorem integralTopForm_mpullback_homeomorphSphere_symm_cartanForm :
    integralTopForm (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
        (SmoothForm.mpullback homeomorphSphere.symm contMDiff_homeomorphSphere_symm
          (Lie.cartanForm (k := 1)
            (GroupLieAlgebra.bracketCLM (model (Fin 2) ℂ) (specialUnitaryGroup (Fin 2) ℂ))
            (reTraceInvariantPolynomial (Fin 2) ℂ))).val = -(8 * Real.pi ^ 2) := by
  rw [mpullback_homeomorphSphere_symm_cartanForm, Submodule.coe_smul, integralTopForm_smul,
    Orientation.integralTopForm_sphereOrientation_sphereVolumeForm, roundSphereVolume_three]
  ring

end Matrix.specialUnitaryGroup
