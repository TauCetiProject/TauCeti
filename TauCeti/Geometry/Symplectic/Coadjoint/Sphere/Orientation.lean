/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.DoubleCover
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# The Kirillov–Kostant–Souriau orientation of the coadjoint spheres

The Kirillov–Kostant–Souriau form `ω_ν` of a coadjoint orbit is symplectic
(`Module.Dual.isSymplectic_coadjointOrbitForm`), so the orbit carries its own orientation, the
symplectic orientation of `ω_ν` (`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`), in which
KKS areas are measured. This file computes this orientation and the KKS area for the coadjoint
orbits of `SO(3)` and `SU(2)`, the spheres, where the area turns out to be `4π |r|` for the orbit
of radius `|r|`.

On the unit sphere `S² ⊂ ℝ³` with area form `σ_x(v, w) = x ⬝ (v × w)` (`TauCeti.sphereAreaForm`),
a smooth map onto `S²` pulling `r σ` back to a nondegenerate form `τ` preserves or reverses
orientation, from the symplectic orientation of `τ` to the outward-normal orientation, according to
the sign of `r`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation_sphereOrientation`,
`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationReversingAt_orientation_sphereOrientation`);
when it is a diffeomorphism, `τ` has area `4π |r|` for its own orientation
(`integralTopForm_orientation_of_mpullback_smul_sphereAreaForm`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). This file applies these facts to the coadjoint orbits.

For `SO(3)`, identify the dual of its Lie algebra with `ℝ³`, the vector `m` giving `ν_m`
(`TauCeti.specialOrthogonalThreeDualEquiv`). For `r ≠ 0` and a unit vector `x₀`, the map
`[g] ↦ g x₀` is a symplectomorphism from the coadjoint orbit of `ν_(r x₀)` onto `(S², r σ)`
(`TauCeti.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm`). Hence:

* it carries the KKS orientation to the outward-normal orientation when `r > 0`, and to the
  opposite orientation when `r < 0`
  (`TauCeti.isOrientationPreservingAt_orientation_coadjointOrbitSphereDiffeomorph`,
  `TauCeti.isOrientationReversingAt_orientation_coadjointOrbitSphereDiffeomorph`): a negative
  label `ν_(r x₀)`, `r < 0`, is the point `ν_(|r| (-x₀))` of the sphere of radius `|r|`;
* the KKS area of the orbit, for the KKS orientation, is `4π |r|`, never a negative number
  (`integralTopForm_orientation_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`);
* if the invariant inner product `B` of the Lie algebra is `c > 0` times the dot product of the
  rotation axes, the covector `B(r Z, ·)` of `r` times the generator `Z` of the rotations about
  `x₀` is `ν_(c r x₀)`, of radius `c |r|`, and its orbit has KKS area `4π c |r|`
  (`TauCeti.integralTopForm_orientation_coadjointOrbitForm_of_apply_eq_mul_dotProduct`).

The coadjoint orbits of `SU(2)` through `ν_(r x₀) ∘ dφ`, for the double cover
`φ : SU(2) → SO(3)`, are the same spheres (`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), with the
same orientations and the same KKS area `4π |r|`
(`integralTopForm_orientation_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3`, in the namespace
`TauCeti.SU2`).

## Main results

* `integralTopForm_orientation_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`, in the
  namespace `TauCeti`: the KKS area of a coadjoint orbit of `SO(3)` for its KKS orientation is
  `4π |r|`.
* `integralTopForm_orientation_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3`, in the namespace
  `TauCeti.SU2`: the same for `SU(2)`.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Springer,
  1999, Sections 14.2 and 14.6 (the coadjoint orbits of `SO(3)` and their KKS form).
-/

public section

noncomputable section

open Function Metric Module Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The outward-normal orientation of the unit sphere of `ℝ³`, for the standard orientation. -/
local notation "o_S²" =>
  Orientation.sphereOrientation
    (Module.Basis.orientation (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)))

/-! ### The coadjoint orbits of `SO(3)` -/

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The coadjoint stabilizers in `SO(3)`. -/
local notation "Stab" => Representation.stabilizer (coadjointRepresentation ℝ I₃ SO₃)

section SpecialOrthogonal

variable {r : ℝ} (hr : r ≠ 0) (x₀ : S²)

/-- **The KKS orientation of a coadjoint sphere of `SO(3)` for `r > 0`.** The diffeomorphism
`[g] ↦ g x₀` from the coadjoint orbit of `ν_(r x₀)` onto `S²` carries the KKS orientation to the
outward-normal orientation. -/
theorem isOrientationPreservingAt_orientation_coadjointOrbitSphereDiffeomorph (hr₀ : 0 < r)
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₃
      (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) = 2)
    (y : SO₃ ⧸ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).isSymplectic_coadjointOrbitForm
        |>.isNondegenerate.orientation h2) o_S² (coadjointOrbitSphereDiffeomorph hr₀.ne' x₀) y :=
  SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation_sphereOrientation _ h2 _ hr₀
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr₀.ne' x₀) y

/-- **The KKS orientation of a coadjoint sphere of `SO(3)` for `r < 0`.** The diffeomorphism
`[g] ↦ g x₀` from the coadjoint orbit of `ν_(r x₀)` onto `S²` reverses orientation from the KKS
orientation to the outward-normal orientation. -/
theorem isOrientationReversingAt_orientation_coadjointOrbitSphereDiffeomorph (hr₀ : r < 0)
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₃
      (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) = 2)
    (y : SO₃ ⧸ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))) :
    Manifold.Orientation.IsOrientationReversingAt
      ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).isSymplectic_coadjointOrbitForm
        |>.isNondegenerate.orientation h2) o_S² (coadjointOrbitSphereDiffeomorph hr₀.ne x₀) y :=
  SmoothTwoForm.IsNondegenerate.isOrientationReversingAt_orientation_sphereOrientation _ h2 _ hr₀
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr₀.ne x₀) y

include hr in
/-- **The KKS area of a coadjoint sphere of `SO(3)` is `4π |r|`.** For `r ≠ 0`, the KKS form of
`ν_(r x₀)` integrates to `4π |r|` over its coadjoint orbit, oriented by the KKS form itself. For
`r < 0` this orbit is the sphere of radius `|r|` through `ν_(|r| (-x₀))`, and its area is
positive, unlike the signed integral `4π r` for the orientation pulled back from `S²`
(`TauCeti.integralTopForm_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`). -/
theorem integralTopForm_orientation_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₃
      (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) = 2) :
    integralTopForm
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).isSymplectic_coadjointOrbitForm
          |>.isNondegenerate.orientation h2)
        (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).coadjointOrbitForm.val =
      4 * Real.pi * |r| :=
  SmoothTwoForm.IsNondegenerate.integralTopForm_orientation_of_mpullback_smul_sphereAreaForm _ h2
    (coadjointOrbitSphereDiffeomorph hr x₀)
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀)

include hr in
/-- **The KKS area for a rescaled invariant inner product.** Let the invariant inner product `B` of
the Lie algebra of `SO(3)` be `c > 0` times the dot product of the rotation axes,
`B(ξ, η) = c (u ⬝ v)` when `ξ` and `η` generate the rotations `u ⨯₃ ·` and `v ⨯₃ ·`, and let
`ν = B(r Z, ·)` be the covector of `r` times the generator `Z` of the rotations about `x₀`. Then
`ν = ν_(c r x₀)` has radius `c |r|`, and for `r ≠ 0` its KKS form integrates to `4π c |r|` over its
coadjoint orbit, oriented by the KKS form. -/
theorem integralTopForm_orientation_coadjointOrbitForm_of_apply_eq_mul_dotProduct {c : ℝ}
    (hc : 0 < c) {ν : Dual ℝ (GroupLieAlgebra I₃ SO₃)}
    (hν : ∀ ξ, ν ξ = c * ((r • ofLp (x₀ : ℝ³)) ⬝ᵥ
      (soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ)))
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₃ (Stab ν)) = 2) :
    integralTopForm (ν.isSymplectic_coadjointOrbitForm.isNondegenerate.orientation h2)
        ν.coadjointOrbitForm.val =
      4 * Real.pi * c * |r| := by
  obtain rfl : ν = specialOrthogonalThreeDualEquiv ((c * r) • ofLp (x₀ : ℝ³)) :=
    LinearMap.ext fun ξ ↦ by
      rw [hν, specialOrthogonalThreeDualEquiv_apply]
      simp only [smul_dotProduct, smul_eq_mul, mul_assoc]
  rw [integralTopForm_orientation_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul
      (mul_ne_zero hc.ne' hr) x₀ h2, abs_mul, abs_of_pos hc]
  ring

end SpecialOrthogonal

/-! ### The coadjoint orbits of `SU(2)` -/

namespace SU2

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The coadjoint stabilizers in `SU(2)`. -/
local notation "Stab₂" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂ SU2)

variable {r : ℝ} (hr : r ≠ 0) (x₀ : S²)

/-- **The KKS orientation of a coadjoint sphere of `SU(2)` for `r > 0`.** The diffeomorphism
`[g] ↦ φ(g) x₀` from the coadjoint orbit of `ν_(r x₀) ∘ dφ` onto `S²` carries the KKS orientation
to the outward-normal orientation. -/
theorem isOrientationPreservingAt_orientation_coadjointOrbitSphereDiffeomorph (hr₀ : 0 < r)
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₂
      (Stab₂ ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) = 2)
    (y : SU2 ⧸ Stab₂ ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((Module.Dual.isSymplectic_coadjointOrbitForm
          ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)).isNondegenerate
        |>.orientation h2)
      o_S² (coadjointOrbitSphereDiffeomorph hr₀.ne' x₀) y :=
  SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation_sphereOrientation _ h2 _ hr₀
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr₀.ne' x₀) y

/-- **The KKS orientation of a coadjoint sphere of `SU(2)` for `r < 0`.** The diffeomorphism
`[g] ↦ φ(g) x₀` from the coadjoint orbit of `ν_(r x₀) ∘ dφ` onto `S²` reverses orientation from
the KKS orientation to the outward-normal orientation. -/
theorem isOrientationReversingAt_orientation_coadjointOrbitSphereDiffeomorph (hr₀ : r < 0)
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₂
      (Stab₂ ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) = 2)
    (y : SU2 ⧸ Stab₂ ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    Manifold.Orientation.IsOrientationReversingAt
      ((Module.Dual.isSymplectic_coadjointOrbitForm
          ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)).isNondegenerate
        |>.orientation h2)
      o_S² (coadjointOrbitSphereDiffeomorph hr₀.ne x₀) y :=
  SmoothTwoForm.IsNondegenerate.isOrientationReversingAt_orientation_sphereOrientation _ h2 _ hr₀
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr₀.ne x₀) y

include hr in
/-- **The KKS area of a coadjoint sphere of `SU(2)` is `4π |r|`.** For `r ≠ 0`, the KKS form of
`ν_(r x₀) ∘ dφ` integrates to `4π |r|` over its coadjoint orbit in `SU(2)`, oriented by the KKS
form itself: this is the area of the corresponding coadjoint orbit of `SO(3)`
(`integralTopForm_orientation_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`, in the
namespace `TauCeti`). -/
theorem integralTopForm_orientation_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3
    (h2 : finrank ℝ (Subgroup.QuotientModelSpace I₂
      (Stab₂ ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) = 2) :
    integralTopForm
        ((Module.Dual.isSymplectic_coadjointOrbitForm
            ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)).isNondegenerate
          |>.orientation h2)
        (Module.Dual.coadjointOrbitForm
          ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)).val =
      4 * Real.pi * |r| :=
  SmoothTwoForm.IsNondegenerate.integralTopForm_orientation_of_mpullback_smul_sphereAreaForm _ h2
    (coadjointOrbitSphereDiffeomorph hr x₀)
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀)

end SU2

end TauCeti
