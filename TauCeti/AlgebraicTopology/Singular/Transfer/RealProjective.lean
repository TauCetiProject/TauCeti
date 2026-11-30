/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Singular.Transfer.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Transfer.Sign
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Deck
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Character
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
import TauCeti.CategoryTheory.Groupoid.ConnectedFunctor
import TauCeti.Geometry.Sphere.Connected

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
(`RealProjectiveSpace.signCharacter_map_homeomorphProjectivization_symm_eq_orientationCharacter`),
and both systems have fibres `ℤ`, so they are isomorphic
(`TauCeti.RealProjectiveSpace.signLocalSystemIsoLocalHomologySystem`). Hence the top homology of
`ℝPᴺ` with coefficients in its orientation local system is infinite cyclic
(`TauCeti.RealProjectiveSpace.twistedHomologyLocalHomologySystemTopLinearEquivOfEven`):

`H_N(ℝPᴺ; o) ≅ ℤ`.

Its generators, the twisted fundamental classes `[ℝPᴺ]_or`, live over the fundamental class at
every point `x`: the localization `H_N(ℝPᴺ; o) → H_N(ℝPᴺ, ℝPᴺ ∖ {x}; o)` sends every nonzero class
to a nonzero class
(`TauCeti.RealProjectiveSpace.livesOverFundamentalClass_localHomologySystem_of_ne_zero`), in the
sense of `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`. With sign coefficients this
is read on the cover
(`IsCoveringMap.livesOverFundamentalClass_signLocalSystem_of_singularHomologyπ_ne_zero`): a nonzero
sign class is a nonzero class of `H_N(Sᴺ)`, and the local homology of the sphere at a point over
`x` detects it (`TauCeti.RealProjectiveSpace.livesOverFundamentalClass_of_ne_zero`).

## Main definitions

* `TauCeti.RealProjectiveSpace.twistedHomologyTopLinearEquivOfEven`: `H_N(ℝPᴺ; sign) ≅ R` for even
  `N > 0`.
* `TauCeti.RealProjectiveSpace.signLocalSystemIsoLocalHomologySystem`: for even `N > 0`, the sign
  local system of the antipodal cover is the orientation local system of `ℝPᴺ`.
* `TauCeti.RealProjectiveSpace.twistedHomologyLocalHomologySystemTopLinearEquivOfEven`:
  `H_N(ℝPᴺ; o) ≅ ℤ` for even `N > 0`.

## Main results

* `TauCeti.RealProjectiveSpace.livesOverFundamentalClass_of_ne_zero`: for even `N > 0`, every
  nonzero class of `H_N(ℝPᴺ; sign)` lives over the fundamental class at every point.
* `TauCeti.RealProjectiveSpace.livesOverFundamentalClass_localHomologySystem_of_ne_zero`: for even
  `N > 0`, every nonzero class of `H_N(ℝPᴺ; o)` lives over the fundamental class at every point.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for homology with local coefficients, the local system of a covering space and the
  twisted integer coefficients of a nonorientable manifold, Section 3.3 for the orientation local
  system and orientation characters, and Example 2.42 for the homology of real projective
  space.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3).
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
(`signCharacter_map_homeomorphProjectivization_symm_eq_orientationCharacter`). The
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
        signCharacter_map_homeomorphProjectivization_symm_eq_orientationCharacter hN hN0, smul_smul]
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
  (twistedHomologyCoefficientIso (signLocalSystemIsoLocalHomologySystem hN hN0 x e z).symm N ≪≫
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
          -- Elaborated without an expected type, so that the target of the coefficient map is the
          -- target of the isomorphism, which `twistedHomologyCoefficientIso_hom` matches.
          ((twistedHomologyCoefficientMap (X := TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))
            (signLocalSystemIsoLocalHomologySystem hN hN0 x e z).inv N :).hom c)) := by
  rw [← Iso.symm_hom, ← twistedHomologyCoefficientIso_hom]
  -- Both sides are now the definition applied to `c`. `Iso.trans_hom` cannot split the composite
  -- by rewriting: the target of the coefficient isomorphism spells the pullback along the
  -- homeomorphism as a coercion, while `twistedHomologyIso` spells it through `TopCat.ofHom`, and
  -- the two agree only after unfolding `Homeomorph.toHomotopyEquiv` and `TopCat.ofHom`.
  rfl

end Orientation

/-! ### Twisted top classes live over the fundamental class -/

section LivesOver

/-- **A nonzero sign class of `ℝPᴺ` lives over the fundamental class at every point**, for even
`N > 0` and a ring `R` in which `2` is not a right zero divisor: the localization
`H_N(ℝPᴺ; sign) → H_N(ℝPᴺ, ℝPᴺ ∖ {b}; sign)` sends every nonzero class to a nonzero class. On the
cover the class is a nonzero class of `H_N(Sᴺ; R)`, and its image in the local homology of `Sᴺ` at
a point over `b` is nonzero, since `Sᴺ` is a compact connected manifold. -/
theorem livesOverFundamentalClass_of_ne_zero (h2 : IsRightRegular (2 : R)) (hN : Even N)
    (hN0 : N ≠ 0)
    {α : twistedHomology
      ((isCoveringMap_coverHom N).signLocalSystem R ((antipode N).val : C(_, _))
        (coverHom_comp_antipode N)) N}
    (hα : α ≠ 0) (b : RealProjectiveSpace N) :
    ((isCoveringMap_coverHom N).signLocalSystem R ((antipode N).val : C(_, _))
      (coverHom_comp_antipode N)).LivesOverFundamentalClass id b α := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : NeZero N := ⟨hN0⟩
  have := connectedSpace_sphere (E := EuclideanSpace ℝ (Fin (N + 1))) N
  -- The reading of `α` on the cover is nonzero, since the equivalence with `R` factors through it.
  have hγ : ((isCoveringMap_coverHom N).signHomologyToCover R (coverHom_comp_antipode N)
      (finite_preimage_coverHom N) N).hom α ≠ 0 := by
    intro h
    apply hα
    apply (twistedHomologyTopLinearEquivOfEven R h2 hN hN0).injective
    rw [twistedHomologyTopLinearEquivOfEven_apply, h, LinearEquiv.map_zero]
    exact map_zero _
  obtain ⟨e, rfl⟩ := mk_surjective N b
  refine IsCoveringMap.livesOverFundamentalClass_signLocalSystem_of_singularHomologyπ_ne_zero
    (isCoveringMap_coverHom N) R id _ _ (finite_preimage_coverHom N) fun h ↦ hγ ?_
  -- Restricting further to the complement of the point `e` over `b` gives the local homology of
  -- `Sᴺ` at `e`, which detects the top homology of the sphere.
  have he : Set.MapsTo (𝟙 (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)))
      (coverHom N ⁻¹' (id ⁻¹' {mk N e})ᶜ) {e}ᶜ := fun x hx hxe ↦ hx <| by
    have hxe : x = e := hxe
    subst hxe
    exact Set.mem_singleton_iff.2 (coverHom_apply N x)
  refine singularHomologyToLocalHomology_injective (ModuleCat.of R R)
    (E := EuclideanSpace ℝ (Fin N)) finrank_euclideanSpace_fin e ?_
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ, map_zero]
  exact (congrArg (fun φ ↦ ModuleCat.Hom.hom φ
    (((isCoveringMap_coverHom N).signHomologyToCover R (coverHom_comp_antipode N)
      (finite_preimage_coverHom N) N).hom α))
    (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id (ModuleCat.of R R) he
      N)).symm.trans
      ((congrArg (ModuleCat.Hom.hom (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ he)
        (ModuleCat.of R R) N)) h).trans (map_zero _))

/-- **A nonzero class of `ℝPᴺ` with orientation coefficients lives over the fundamental class at
every point**, for even `N > 0`. On the manifold `ℙ ℝ (Fin (N + 1) → ℝ)`, with coefficients in its
orientation local system `o`, the local homology system in degree `N`, the localization
`H_N(ℝPᴺ; o) → H_N(ℝPᴺ, ℝPᴺ ∖ {x}; o)` sends every nonzero class to a nonzero class. Since
`H_N(ℝPᴺ; o) ≅ ℤ`
(`TauCeti.RealProjectiveSpace.twistedHomologyLocalHomologySystemTopLinearEquivOfEven`), this
applies to both generators, the twisted fundamental classes `[ℝPᴺ]_or`, while the untwisted
integral top homology vanishes. -/
theorem livesOverFundamentalClass_localHomologySystem_of_ne_zero (hN : Even N) (hN0 : N ≠ 0)
    {c : twistedHomology (X := TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ) N) N}
    (hc : c ≠ 0) (x : ℙ ℝ (Fin (N + 1) → ℝ)) :
    LocalCoefficientSystem.LivesOverFundamentalClass (E := TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ) N) id x c := by
  -- Identify the orientation local system with the pulled-back sign local system, using a point
  -- over `x` and a local orientation at `x`.
  obtain ⟨e, he⟩ := mk_surjective N ((homeomorphProjectivization N).symm x)
  obtain ⟨z⟩ := LocalOrientation.nonempty (M := ℙ ℝ (Fin (N + 1) → ℝ)) (E := Fin N → ℝ)
    (Module.finrank_fin_fun ℝ) x
  let I := signLocalSystemIsoLocalHomologySystem hN hN0 x ⟨e, (coverHom_apply N e).trans he⟩ z
  refine (livesOverFundamentalClass_twistedHomologyCoefficientMap_iff I.symm c).1 ?_
  -- Push forward along the homeomorphism to `ℝPᴺ = Sᴺ/±1`, where the class is a nonzero sign
  -- class.
  refine LivesOverFundamentalClass.of_twistedHomologyMap
    (TopCat.ofHom (X := ℙ ℝ (Fin (N + 1) → ℝ)) (Y := RealProjectiveSpace N)
      (homeomorphProjectivization N).symm)
    (p := id) (p' := homeomorphProjectivization N)
    (funext fun y ↦ (homeomorphProjectivization N).apply_symm_apply y) ?_
  have hpre : (homeomorphProjectivization N : RealProjectiveSpace N → _) ⁻¹' {x} =
      id ⁻¹' {(homeomorphProjectivization N).symm x} := by
    ext y
    simp [(homeomorphProjectivization N).eq_symm_apply]
  refine (LocalCoefficientSystem.livesOverFundamentalClass_congr _ hpre _).2
    (livesOverFundamentalClass_of_ne_zero ℤ (IsRegular.of_ne_zero two_ne_zero).right hN hN0
      (fun h ↦ hc ?_) _)
  apply (twistedHomologyLocalHomologySystemTopLinearEquivOfEven hN hN0 x
    ⟨e, (coverHom_apply N e).trans he⟩ z).injective
  rw [twistedHomologyLocalHomologySystemTopLinearEquivOfEven_apply,
    ContinuousMap.HomotopyEquiv.twistedHomologyIso_hom, map_zero]
  exact (congrArg _ h).trans (map_zero _)

end LivesOver

end TauCeti.RealProjectiveSpace
