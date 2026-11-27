/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Singular.Transfer.Sign
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Deck
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Character
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
import TauCeti.CategoryTheory.Groupoid.ConnectedFunctor

/-!
# Top homology of even-dimensional real projective space with twisted coefficients

Real projective space `ℝPᴺ` is the quotient of the unit sphere `Sᴺ` by the antipode `x ↦ -x`, and
the quotient map is a double cover (`TauCeti.RealProjectiveSpace.isCoveringMap_coverHom`). The
sign local system of the antipode (the deck transformation `TauCeti.RealProjectiveSpace.antipode`)
over it (`IsCoveringMap.signLocalSystem`) has as fibre over `[x]`
the functions on `{x, -x}` with values in `R` changing sign under the antipode; these are the
twisted coefficients of `ℝPᴺ`, written `sign` below.

For even `N > 0` the untwisted top homology vanishes, `H_N(ℝPᴺ; R) = 0` as soon as `2` is not
a right zero divisor in `R` (`TauCeti.RealProjectiveSpace.isZero_singularHomology_of_even`), and
so does `H_{N+1}(ℝPᴺ; R)`. The coefficient long exact sequence of `0 ⟶ sign ⟶ R[p⁻¹ b] ⟶ R ⟶ 0` then
identifies `H_N(ℝPᴺ; sign)` with the homology `H_N(Sᴺ; R)` of the cover
(`IsCoveringMap.bijective_signHomologyToCover_of_isZero`), which is a copy of `R`. So

`H_N(ℝPᴺ; sign) ≅ R`

(`TauCeti.RealProjectiveSpace.twistedHomologyTopLinearEquivOfEven`): the even-dimensional real
projective spaces have no integral fundamental class, while their top homology with twisted
integer coefficients is infinite cyclic, read on the cover by the fundamental class of `Sᴺ`. For
`N = 2` this is `H₂(ℝP²; ℤ) = 0` and `H₂(ℝP²; sign) ≅ ℤ`.

For even `N > 0` these twisted integer coefficients are the orientation local system of `ℝPᴺ`.
On the manifold `ℙ ℝ (Fin (N + 1) → ℝ)`, homeomorphic to `ℝPᴺ`
(`TauCeti.RealProjectiveSpace.homeomorphProjectivization`), the orientation local system is the
local homology system `x ↦ H_N(ℝPᴺ, ℝPᴺ ∖ {x}; ℤ)` (`TauCeti.localHomologySystem`), on which a loop
acts by its orientation character. Pulled back along the homeomorphism, a loop acts on the sign
local system by its sign character for the antipodal cover. Both characters are `-1` exactly on
the nontrivial loop class
(`TauCeti.RealProjectiveSpace.signCharacter_map_homeomorphProjectivization_symm`), and both
systems have fibres `ℤ`, so they are isomorphic
(`TauCeti.RealProjectiveSpace.signLocalSystemIsoLocalHomologySystem`). Hence the top homology of
`ℝPᴺ` with coefficients in its orientation local system is infinite cyclic
(`TauCeti.RealProjectiveSpace.twistedHomologyLocalHomologySystemTopLinearEquivOfEven`):

`H_N(ℝPᴺ; o) ≅ ℤ`.

## Main definitions

* `TauCeti.RealProjectiveSpace.twistedHomologyTopLinearEquivOfEven`: `H_N(ℝPᴺ; sign) ≅ R` for even
  `N > 0`.
* `TauCeti.RealProjectiveSpace.signLocalSystemIsoLocalHomologySystem`: for even `N > 0`, the sign
  local system of the antipodal cover is the orientation local system of `ℝPᴺ`.
* `TauCeti.RealProjectiveSpace.twistedHomologyLocalHomologySystemTopLinearEquivOfEven`:
  `H_N(ℝPᴺ; o) ≅ ℤ` for even `N > 0`.

## Main results

* `TauCeti.RealProjectiveSpace.signCharacter_map_homeomorphProjectivization_symm`: for even
  `N > 0`, the sign character of the antipodal cover is the orientation character of `ℝPᴺ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for homology with local coefficients, the local system of a covering space and the
  twisted integer coefficients of a nonorientable manifold, Section 3.3 for the orientation local
  system and orientation characters, and Example 2.42 for the homology of real projective
  space.
-/

public section

noncomputable section

open CategoryTheory Metric TauCeti.LocalCoefficientSystem
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RealProjectiveSpace

variable (R : Type) [Ring R] {N : ℕ}

/-- **Top homology of even-dimensional real projective space with sign coefficients.** For even
`N > 0` and a ring `R` in which `2` is not a right zero divisor, `H_N(ℝPᴺ; sign) ≅ R`. Reading a
twisted class on the antipodal cover identifies it with a class of `H_N(Sᴺ; R) ≅ R`, which is
possible because the untwisted groups `H_N(ℝPᴺ; R)` and `H_{N+1}(ℝPᴺ; R)` vanish. -/
def twistedHomologyTopLinearEquivOfEven (h2 : IsRightRegular (2 : R)) (hN : Even N)
    (hN0 : N ≠ 0) :
    twistedHomology
      ((isCoveringMap_coverHom N).signLocalSystem R ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)) N ≃ₗ[R]
        R :=
  have hσ (x : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
      (antipode N).val x = (-1 : ℤˣ) • x :=
    (antipode_apply N x).trans (Sphere.neg_one_smul x).symm
  (LinearEquiv.ofBijective
      ((isCoveringMap_coverHom N).signHomologyToCover R (coverHom_comp_antipode N)
        (finite_preimage_coverHom N) N).hom
      ((isCoveringMap_coverHom N).bijective_signHomologyToCover_of_isZero R
        (coverHom_comp_antipode N)
        (involutive_of_forall_eq_neg_one_smul hσ)
        (finite_preimage_coverHom N)
        (antipode_apply_ne N) (eq_or_eq_antipode_of_coverHom_eq N)
        (fun b ↦ (mk_surjective N b).imp fun x hx ↦ (coverHom_apply N x).trans hx)
        N (isZero_singularHomology_of_even R h2 hN hN0)
        (isZero_singularHomology_of_lt R N.lt_succ_self))).trans
    ((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of R R)
      finrank_euclideanSpace_fin (Nat.one_le_iff_ne_zero.2 hN0)).toLinearEquiv

/-- The equivalence `twistedHomologyTopLinearEquivOfEven` reads a twisted class on the antipodal
cover (`IsCoveringMap.signHomologyToCover`) and identifies the top homology of the sphere with
`R`. -/
@[simp]
theorem twistedHomologyTopLinearEquivOfEven_apply (h2 : IsRightRegular (2 : R)) (hN : Even N)
    (hN0 : N ≠ 0) (g : twistedHomology
      ((isCoveringMap_coverHom N).signLocalSystem R ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)) N) :
    twistedHomologyTopLinearEquivOfEven R h2 hN hN0 g =
      ((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of R R)
        finrank_euclideanSpace_fin (Nat.one_le_iff_ne_zero.2 hN0)).hom.hom
        ((isCoveringMap_coverHom N).signHomologyToCover R (coverHom_comp_antipode N)
          (finite_preimage_coverHom N) N |>.hom g) :=
  (rfl)

/-! ### The sign local system is the orientation local system -/

section Orientation

/-- At `x`, a sign function `f` goes to `f e • z`, for a point `e` over `x` and a local
orientation `z` at `x`. -/
private def fiberEquiv {x : ℙ ℝ (Fin (N + 1) → ℝ)}
    (e : coverHom N ⁻¹' {(homeomorphProjectivization N).symm x})
    (z : LocalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) x N) :
    ((isCoveringMap_coverHom N).signLocalSystem ℤ ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)).obj
          (FundamentalGroupoid.mk ((homeomorphProjectivization N).symm x)) ≃ₗ[ℤ]
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({x} : Set (ℙ ℝ (Fin (N + 1) → ℝ))) N :=
  (isCoveringMap_coverHom N).signLocalSystemObjEquiv _ _ _ ≪≫ₗ
    signFiberEquiv (antipode_apply_ne N) (eq_or_eq_antipode_of_coverHom_eq N) e ≪≫ₗ
    LocalOrientation.linearEquiv (Module.finrank_fin_fun ℝ) z

private theorem fiberEquiv_apply {x : ℙ ℝ (Fin (N + 1) → ℝ)}
    (e : coverHom N ⁻¹' {(homeomorphProjectivization N).symm x})
    (z : LocalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) x N)
    (f : ((isCoveringMap_coverHom N).signLocalSystem ℤ ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)).obj
          (FundamentalGroupoid.mk ((homeomorphProjectivization N).symm x))) :
    fiberEquiv e z f =
      ((isCoveringMap_coverHom N).signLocalSystemObjEquiv ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)
          (FundamentalGroupoid.mk ((homeomorphProjectivization N).symm x)) f :
          coverHom N ⁻¹' {(homeomorphProjectivization N).symm x} → ℤ) e • z.val :=
  (LocalOrientation.linearEquiv_apply (Module.finrank_fin_fun ℝ) z _).trans
    (congrArg (· • z.val) (signFiberEquiv_apply _ _ e _))

/-- **The sign local system of `ℝPᴺ` is its orientation local system**, for even `N > 0`. On the
manifold `ℙ ℝ (Fin (N + 1) → ℝ)`, the sign local system of the antipodal cover, pulled back along
the homeomorphism with `ℝPᴺ = Sᴺ/±1`, is isomorphic to the local homology system
`x ↦ H_N(ℙ ℝ (Fin (N + 1) → ℝ), ℙ ℝ (Fin (N + 1) → ℝ) ∖ {x}; ℤ)`, the orientation local system
of the manifold. Both are rank one, and a loop acts on both by the same sign
(`TauCeti.RealProjectiveSpace.signCharacter_map_homeomorphProjectivization_symm`). The
isomorphism depends on a base point `x`, a point `e` of the sphere over `x` and a local
orientation `z` at `x`: at `x` it sends a sign function `f` to `f e • z`
(`TauCeti.RealProjectiveSpace.signLocalSystemIsoLocalHomologySystem_hom_app_mk_apply`). -/
def signLocalSystemIsoLocalHomologySystem (hN : Even N) (hN0 : N ≠ 0)
    (x : ℙ ℝ (Fin (N + 1) → ℝ)) (e : coverHom N ⁻¹' {(homeomorphProjectivization N).symm x})
    (z : LocalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) x N) :
    (pullback (R := ℤ) (X := TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))
        (Y := TopCat.of (RealProjectiveSpace N))
        ((homeomorphProjectivization N).symm : C(_, _))).obj
      ((isCoveringMap_coverHom N).signLocalSystem ℤ ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)) ≅
      localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ) N :=
  haveI := (homeomorphProjectivization N).symm.pathConnectedSpace
  Groupoid.natIsoOfEnd (FundamentalGroupoid.nonempty_hom (FundamentalGroupoid.mk x))
    (fiberEquiv e z).toModuleIso fun g ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      -- Transport along `g` multiplies a sign function by the sign character of the image loop
      -- in `ℝPᴺ`, and a local orientation by the orientation character of `g`.
      have hf := (isCoveringMap_coverHom N).signLocalSystemObjEquiv_map_asHom_apply (R := ℤ)
        (σ := ((antipode N).val : C(_, _))) (hσ := coverHom_comp_antipode N)
        (antipode_apply_ne N) (eq_or_eq_antipode_of_coverHom_eq N)
        (Set.finite_coe_iff.1 (finite_preimage_coverHom N _))
        (FundamentalGroup.map (X := ℙ ℝ (Fin (N + 1) → ℝ)) (Y := RealProjectiveSpace N)
          ((homeomorphProjectivization N).symm : C(_, _)) x (FundamentalGroup.fromArrow g)) f e
      have hz := coe_localOrientationTransport_eq_zsmul (Module.finrank_fin_fun ℝ)
        (FundamentalGroup.fromArrow g) z
      rw [coe_localOrientationTransport] at hz
      -- The components at `x` are `fiberEquiv e z` up to `ModuleCat.ofHom`; `change` removes it,
      -- since the fibres of the two systems are `ModuleCat.of` objects only up to unfolding.
      change fiberEquiv e z _ = ModuleCat.Hom.hom _ (fiberEquiv e z f)
      refine (fiberEquiv_apply e z _).trans
        (Eq.trans ?_ (congrArg _ (fiberEquiv_apply e z f)).symm)
      rw [map_zsmul]
      refine (congrArg (· • z.val) hf).trans ?_
      -- `hz` is stated with `ConcreteCategory.hom`; `show` restates it with `ModuleCat.Hom.hom`.
      rw [localHomologySystem_map, show ModuleCat.Hom.hom (localHomologyTransport
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (Fin N → ℝ) N g) z.val = _ from hz,
        signCharacter_map_homeomorphProjectivization_symm hN hN0, smul_smul]
      exact congrArg (· • z.val) (mul_comm _ _)

/-- At the base point `x`, the isomorphism `signLocalSystemIsoLocalHomologySystem` sends a sign
function `f` to `f e • z`. -/
theorem signLocalSystemIsoLocalHomologySystem_hom_app_mk_apply (hN : Even N) (hN0 : N ≠ 0)
    (x : ℙ ℝ (Fin (N + 1) → ℝ)) (e : coverHom N ⁻¹' {(homeomorphProjectivization N).symm x})
    (z : LocalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) x N)
    (f : ((isCoveringMap_coverHom N).signLocalSystem ℤ ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)).obj
          (FundamentalGroupoid.mk ((homeomorphProjectivization N).symm x))) :
    ((signLocalSystemIsoLocalHomologySystem hN hN0 x e z).hom.app (FundamentalGroupoid.mk x)).hom
        f =
      ((isCoveringMap_coverHom N).signLocalSystemObjEquiv ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)
          (FundamentalGroupoid.mk ((homeomorphProjectivization N).symm x)) f :
          coverHom N ⁻¹' {(homeomorphProjectivization N).symm x} → ℤ) e • z.val := by
  rw [signLocalSystemIsoLocalHomologySystem, ← Iso.app_hom]
  -- The component at `x` is `fiberEquiv e z` as an isomorphism of `ModuleCat.of` objects, which
  -- are the fibres of the two systems only up to unfolding.
  erw [Groupoid.natIsoOfEnd_app_self]
  exact fiberEquiv_apply e z f

/-- **Top homology of even-dimensional real projective space with orientation coefficients.**
For even `N > 0`, the top homology of the manifold `ℙ ℝ (Fin (N + 1) → ℝ)` with coefficients in
its orientation local system, the local homology system in degree `N`, is infinite cyclic:
`H_N(ℝPᴺ; o) ≅ ℤ`, while its untwisted integral top homology vanishes
(`TauCeti.RealProjectiveSpace.nontrivial_singularHomology_projectivization_top_iff`). The
equivalence carries the orientation local system to the sign local system of the antipodal cover
through `TauCeti.RealProjectiveSpace.signLocalSystemIsoLocalHomologySystem`, whose base point `x`,
point `e` over it and local orientation `z` it takes as data, and then applies
`TauCeti.RealProjectiveSpace.twistedHomologyTopLinearEquivOfEven`
(`TauCeti.RealProjectiveSpace.twistedHomologyLocalHomologySystemTopLinearEquivOfEven_apply`). -/
def twistedHomologyLocalHomologySystemTopLinearEquivOfEven (hN : Even N) (hN0 : N ≠ 0)
    (x : ℙ ℝ (Fin (N + 1) → ℝ)) (e : coverHom N ⁻¹' {(homeomorphProjectivization N).symm x})
    (z : LocalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) x N) :
    twistedHomology (X := TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ) N) N ≃ₗ[ℤ] ℤ :=
  ((HomologicalComplex.homologyFunctor _ _ N).mapIso (twistedChainComplexCoefficientIso
      (signLocalSystemIsoLocalHomologySystem hN hN0 x e z).symm) ≪≫
    (homeomorphProjectivization N).symm.toHomotopyEquiv.twistedHomologyIso _ N).toLinearEquiv ≪≫ₗ
  twistedHomologyTopLinearEquivOfEven ℤ (IsRegular.of_ne_zero two_ne_zero).right hN hN0

/-- The equivalence `twistedHomologyLocalHomologySystemTopLinearEquivOfEven` changes coefficients
to the pulled-back sign local system, pushes forward to `ℝPᴺ = Sᴺ/±1` along the homeomorphism and
applies `twistedHomologyTopLinearEquivOfEven`. -/
theorem twistedHomologyLocalHomologySystemTopLinearEquivOfEven_apply (hN : Even N) (hN0 : N ≠ 0)
    (x : ℙ ℝ (Fin (N + 1) → ℝ)) (e : coverHom N ⁻¹' {(homeomorphProjectivization N).symm x})
    (z : LocalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) x N)
    (c : twistedHomology (X := TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ) N) N) :
    twistedHomologyLocalHomologySystemTopLinearEquivOfEven hN hN0 x e z c =
      twistedHomologyTopLinearEquivOfEven ℤ (IsRegular.of_ne_zero two_ne_zero).right hN hN0
        (((homeomorphProjectivization N).symm.toHomotopyEquiv.twistedHomologyIso _ N).hom.hom
          ((twistedHomologyCoefficientMap
            (signLocalSystemIsoLocalHomologySystem hN hN0 x e z).inv N).hom c)) :=
by
  simp only [twistedHomologyLocalHomologySystemTopLinearEquivOfEven, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, HomologicalComplex.homologyFunctor_map]
  -- `rw` does not find the coefficient isomorphism as it was elaborated inside the definition;
  -- it agrees with the one in the statement up to instances.
  erw [twistedChainComplexCoefficientIso_hom]
  rfl

end Orientation

end TauCeti.RealProjectiveSpace
