/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.HigherDirectImage
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-!
# Base change for the projective-line twisting sheaves

The cohomology of each twisting sheaf on the projective line commutes with arbitrary extension
of the coefficient ring. The two standard affine opens give the comparison in degree one.
In degree zero the twist either has no sections or has vanishing first cohomology.
On the affine base, the comparison gives the actual higher direct image isomorphism.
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

private theorem flat_sections_of_twistingSheaf (m : ℤ) {U : (projectiveLine R).Opens}
    (hU : IsAffineOpen U) :
    Module.Flat R (((sectionsBasePresheafFunctor R).obj (Proj.twistingSheaf 𝒜 m)).obj (op U)) := by
  let F := Proj.twistingSheaf 𝒜 m
  have : Flat (projectiveLine R ↘ Spec (.of R)) :=
    inferInstanceAs (Flat (Proj 𝒜 ↘ Spec (.of R)))
  exact flat_sections_of_flat_stalk R F hU fun x ↦ flat_stalk_over_base R F x

private theorem bijective_cohomologyBaseChange_of_subsingleton
    (m : ℤ) (q : ℕ) (h : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q))
    (h' : Subsingleton (Cohomology (Proj.twistingSheaf ℬ m) q)) :
    Function.Bijective
      (cohomologyBaseChange (isPullback_baseChangeProjection R S) (Proj.twistingSheaf 𝒜 m) q) := by
  let := h
  let : Subsingleton (Cohomology ((pullback (baseChangeProjection R S)).obj
      (Proj.twistingSheaf 𝒜 m)) q) :=
    (subsingleton_cohomology_congr (pullbackBaseChangeProjectionTwistingSheafIso R S m) q).mpr h'
  exact Function.bijective_of_subsingleton' _

/-- The canonical cohomology comparison of a twisting sheaf on the projective line is
bijective for every homomorphism of coefficient rings. -/
theorem bijective_cohomologyBaseChange_twistingSheaf (m : ℤ) (q : ℕ) :
    Function.Bijective
      (cohomologyBaseChange (isPullback_baseChangeProjection R S) (Proj.twistingSheaf 𝒜 m) q) := by
  have hU := isAffineOpen_basicOpen_coord R 0
  have hV := isAffineOpen_basicOpen_coord R 1
  have hInter := isAffineOpen_inf_coord R
  have hUV := basicOpen_coord_sup_eq_top R
  match q with
  | 0 =>
    by_cases hm : m < 0
    · exact bijective_cohomologyBaseChange_of_subsingleton R S m 0
        (SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm (Pi.basisFun R _))
        (SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm (Pi.basisFun S _))
    · let := subsingleton_cohomology_one_twistingSheaf_of_neg_one_le R (by omega : -1 ≤ m)
      let := flat_sections_of_twistingSheaf R m hInter
      exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
        (isPullback_baseChangeProjection R S) (Proj.twistingSheaf 𝒜 m) hU hV hInter hUV
  | 1 =>
    exact bijective_cohomologyBaseChange_one_of_isAffineOpen_of_sup_eq_top
      (isPullback_baseChangeProjection R S) (Proj.twistingSheaf 𝒜 m) hU hV hInter hUV
  | q + 2 =>
    exact bijective_cohomologyBaseChange_of_subsingleton R S m (q + 2)
      (subsingleton_cohomology_succ_succ_twistingSheaf R m q)
      (subsingleton_cohomology_succ_succ_twistingSheaf S m q)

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
        (cohomologyBaseChange (isPullback_baseChangeProjection R S)
          (Proj.twistingSheaf 𝒜 m) q) := by
  ext x : 1
  simp only [cohomologyBaseChangeTwistingSheafLinearEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, LinearMap.comp_apply,
    cohomologyBaseLinearEquivOfIso_apply]

/-- On a pure tensor, the twist comparison is scalar multiplication of the pullback class
transported through the canonical identification of the twisting sheaves. -/
@[simp]
theorem cohomologyBaseChangeTwistingSheafLinearEquiv_tmul (m : ℤ) (q : ℕ) (s : S)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) q) :
    cohomologyBaseChangeTwistingSheafLinearEquiv R S m q (s ⊗ₜ x) =
      s • cohomologyMapBaseLinear S (projectiveLine S)
        (pullbackBaseChangeProjectionTwistingSheafIso R S m).hom q
        ((baseChangeProjection R S).cohomologyPullback _ q x) := by
  rw [← LinearEquiv.coe_toLinearMap, cohomologyBaseChangeTwistingSheafLinearEquiv_toLinearMap,
    LinearMap.comp_apply, cohomologyBaseChange_tmul]
  exact (cohomologyMapBaseLinear S (projectiveLine S)
    (pullbackBaseChangeProjectionTwistingSheafIso R S m).hom q).map_smul s _

/-- The canonical higher direct image comparison of a twist on the projective line
is an isomorphism along every affine base change, including a residue-field fibre. -/
theorem isIso_higherDirectImageBaseChange_twistingSheaf (m : ℤ) (q : ℕ) :
    IsIso ((higherDirectImageBaseChange (isPullback_baseChangeProjection R S).w q).app
      (Proj.twistingSheaf 𝒜 m)) :=
  let H := isPullback_baseChangeProjection R S
  H.isIso_higherDirectImageBaseChange_app_of_bijective_cohomologyBaseChange
    _ q (bijective_cohomologyBaseChange_twistingSheaf R S m q)

end TauCeti.AlgebraicGeometry.projectiveLine

end
