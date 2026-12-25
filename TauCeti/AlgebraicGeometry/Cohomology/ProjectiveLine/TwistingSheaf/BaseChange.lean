/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.BaseChange

/-!
# Base change for the projective-line twisting sheaves

The cohomology of each twisting sheaf on the projective line commutes with arbitrary extension
of the coefficient ring. The coordinate isomorphism transports the comparison from projective
space in every degree, using the basis given by the two coordinates.

## References

* [Stacks Project, Lemma 30.8.2](https://stacks.math.columbia.edu/tag/01XV), for compatibility
  of the computed cohomology modules with arbitrary coefficient extension.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "ℬ" => SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)

/-- The canonical cohomology comparison of a twisting sheaf on the projective line is
bijective for every homomorphism of coefficient rings. -/
theorem bijective_cohomologyBaseChange_twistingSheaf (m : ℤ) (q : ℕ) :
    Function.Bijective
      (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
        (Proj.twistingSheaf 𝒜 m) q) := by
  let e := Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))
  let : e.hom.IsOver (Spec (.of S)) :=
    ⟨Proj.symmetricAlgebraMapIso_hom_projToSpec S (TensorProduct.piScalarRight R S S (Fin 2))⟩
  refine bijective_cohomologyBaseChange_of_isIso_of_bijective R S e.hom
    (baseChangeProjection_def R S).symm
    (Proj.isPullback_symmetricAlgebra_baseChange R S (Fin 2 → R)).toCommSq
    (isPullback_baseChangeProjection R S).toCommSq _ q ?_
  exact TauCeti.SymmetricAlgebra.bijective_cohomologyBaseChange_twistingSheaf
    R S (Fin 2 → R) (Pi.basisFun R (Fin 2)) m q

/-- The canonical scalar extension isomorphism for cohomology of a twisting sheaf on the
projective line, with the pullback identified with the corresponding twist over the new ring. -/
def cohomologyBaseChangeTwistingSheafLinearEquiv (m : ℤ) (q : ℕ) :
    S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 m) q ≃ₗ[S]
      Cohomology (Proj.twistingSheaf ℬ m) q :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_twistingSheaf R S m q)).trans
    (cohomologyBaseLinearEquivOfIso S (pullbackBaseChangeProjectionTwistingSheafIso R S m) q)

/-- The underlying twist comparison first changes scalars, then transports the coefficient
sheaf along the canonical isomorphism between twists. -/
@[simp]
theorem cohomologyBaseChangeTwistingSheafLinearEquiv_toLinearMap (m : ℤ) (q : ℕ) :
    (cohomologyBaseChangeTwistingSheafLinearEquiv R S m q).toLinearMap =
      (cohomologyMapBaseLinear S (projectiveLine S)
        (pullbackBaseChangeProjectionTwistingSheafIso R S m).hom q).comp
        (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
          (Proj.twistingSheaf 𝒜 m) q) := by
  ext x : 1
  simp only [cohomologyBaseChangeTwistingSheafLinearEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, LinearMap.comp_apply,
    cohomologyBaseLinearEquivOfIso_apply]

/-- Applying the twist comparison changes scalars and then transports the coefficient sheaf. -/
@[simp]
theorem cohomologyBaseChangeTwistingSheafLinearEquiv_apply (m : ℤ) (q : ℕ)
    (z : S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    cohomologyBaseChangeTwistingSheafLinearEquiv R S m q z =
      cohomologyMapBaseLinear S (projectiveLine S)
        (pullbackBaseChangeProjectionTwistingSheafIso R S m).hom q
        (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
          (Proj.twistingSheaf 𝒜 m) q z) := by
  rw [← LinearEquiv.coe_toLinearMap, cohomologyBaseChangeTwistingSheafLinearEquiv_toLinearMap,
    LinearMap.comp_apply]

end TauCeti.AlgebraicGeometry.projectiveLine

end
