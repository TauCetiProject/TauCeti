/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient

import TauCeti.CategoryTheory.Thin

/-!
# Eigensheaves on the quotient of a ringed space by an automorphism

Let `φ` be an automorphism of a ringed space `X`, let `q : X ⟶ Z` be the quotient by `φ`, a
coequalizer of `𝟙 X` and `φ`, and let `c` be an invertible global function on `Z`. The functions `f`
on the opens `q⁻¹ U` with

```text
φ f = c * f
```

form a sheaf of `𝒪_Z`-modules, an eigensheaf in the sense of
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic` for the endomorphism of `q_* 𝒪_X` given by
`φ`. It is the descent to `Z` of the free module of rank one on `X` with the semilinear automorphism
`c⁻¹ φ`.

The general theory applies because the functions on `Z` are the `φ`-invariant functions on `X`, and
because, when every point of `X` lies in a wandering open, there are local eigenunits: on the image
of a wandering open `V` there is an invertible function `u` with `φ u = c * u`, equal to `c⁻ᵏ` on
`φ⁻ᵏ V`. So the eigensheaf is invertible, and over the image of `V` its sections are the functions
on `V`, by restriction.

As in `TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient`, the colimit property of `q` is
a hypothesis, so the results apply to every construction of the quotient.

## Main definitions

* `TauCeti.SheafOfModules.pushforwardSheafι`: the morphism `𝒪_Z ⟶ q_* 𝒪_X`.
* `TauCeti.SheafOfModules.pushforwardSheafEnd`: the endomorphism of `q_* 𝒪_X` given by `φ`.
* `TauCeti.SheafOfModules.pushforwardSheafRestrict`: the restriction of functions from `q⁻¹ U` to
  an open `V ⊆ q⁻¹ U`.
* `TauCeti.SheafOfModules.eigensheafRestrict`: the restriction of eigensections over `U` to an open
  `V ⊆ q⁻¹ U`.

## Main results

* `TauCeti.SheafOfModules.isFixedSubsheaf_pushforwardSheafι`: `𝒪_Z` is the subsheaf of
  `φ`-invariant sections of `q_* 𝒪_X`.
* `TauCeti.SheafOfModules.hasLocalEigenunits_pushforwardSheafι`: there are local eigenunits for
  every invertible global function on `Z`, when `φ` has no non-wandering points.
* `TauCeti.SheafOfModules.bijective_eigensheafRestrict`: restriction to a wandering open `V` is
  bijective on the eigensections over an open contained in the image of `V`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where the line bundles `𝒪(n)` on the
  Fargues–Fontaine curve are obtained in this way.
* `TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Twist`, for the `p`-typical Fargues–Fontaine
  curve, is the original formalization of the arguments of this file.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace TauCeti

universe v

noncomputable section

namespace SheafOfModules

variable {X Z : SheafedSpace.{_, _, v} CommRingCat.{v}} {φ : X ⟶ X} {q : X ⟶ Z}

/-! ### The direct image of the structure sheaf -/

variable (q) in
/-- The direct image `q_* 𝒪_X` of the structure sheaf, a sheaf of commutative rings on `Z`. -/
abbrev pushforwardSheaf : TopCat.Sheaf CommRingCat.{v} Z :=
  (TopCat.Sheaf.pushforward _ q.hom.base).obj X.sheaf

variable (q) in
/-- The morphism `𝒪_Z ⟶ q_* 𝒪_X` given by the pullback of functions along `q : X ⟶ Z`. -/
def pushforwardSheafι : Z.sheaf ⟶ pushforwardSheaf q :=
  ⟨q.hom.c⟩

/-- On sections, `pushforwardSheafι` is the pullback of functions. -/
theorem pushforwardSheafι_hom_app_apply {U : (Opens Z)ᵒᵖ} (r : Z.sheaf.obj.obj U) :
    (pushforwardSheafι q).hom.app U r = q.hom.c.app U r :=
  (rfl)

variable (q) in
/-- The restriction of functions from `q⁻¹ U` to an open `V ⊆ q⁻¹ U`, as a ring homomorphism on the
sections of `q_* 𝒪_X` over `U`. -/
def pushforwardSheafRestrict {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) :
    (pushforwardSheaf q).obj.obj (op U) →+* X.presheaf.obj (op V) :=
  (X.presheaf.map (homOfLE hVU).op).hom

theorem pushforwardSheafRestrict_apply {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (s : (pushforwardSheaf q).obj.obj (op U)) :
    pushforwardSheafRestrict q hVU s = X.presheaf.map (homOfLE hVU).op s :=
  (rfl)

/-- The restriction to `V` of a function pulled back from `U` is its pullback to `V`. -/
theorem pushforwardSheafRestrict_pushforwardSheafι {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (r : Z.sheaf.obj.obj (op U)) :
    pushforwardSheafRestrict q hVU ((pushforwardSheafι q).hom.app (op U) r) =
      q.hom.appLE U V hVU r := by
  rw [PresheafedSpace.Hom.appLE_def]
  -- the composite is evaluated on sections one morphism at a time, by definition
  rfl

/-- Restricting a function on `q⁻¹ U` to `V` and then to `V' ⊆ V` is restricting it to `q⁻¹ U'` and
then to `V'`, for `U' ⊆ U` with `V' ⊆ q⁻¹ U'`. -/
theorem map_pushforwardSheafRestrict {U U' : Opens Z} {V V' : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (hVU' : V' ≤ (Opens.map q.hom.base).obj U')
    (i : U' ⟶ U) (j : V' ⟶ V) (s : (pushforwardSheaf q).obj.obj (op U)) :
    X.presheaf.map j.op (pushforwardSheafRestrict q hVU s) =
      pushforwardSheafRestrict q hVU' ((pushforwardSheaf q).obj.map i.op s) :=
  X.presheaf.map_map_apply_eq_map_map_apply (homOfLE hVU).op j.op
    ((Opens.map q.hom.base).map i).op (homOfLE hVU').op s

variable (w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom)

/-- The endomorphism of `q_* 𝒪_X` given by an endomorphism `φ` of `X` over `Z`: on the sections over
`U` it is the pullback of functions along `φ`, which preserves `q⁻¹ U`. -/
def pushforwardSheafEnd : pushforwardSheaf q ⟶ pushforwardSheaf q :=
  ⟨{  app U := φ.hom.appLE _ _ (PresheafedSpace.map_base_obj_le_of_comp_eq w U.unop)
      naturality _ _ _ :=
        (PresheafedSpace.Hom.map_appLE ..).trans (PresheafedSpace.Hom.appLE_map ..).symm }⟩

/-- On sections, `pushforwardSheafEnd` is the pullback of functions along `φ`. -/
theorem pushforwardSheafEnd_hom_app_apply {U : (Opens Z)ᵒᵖ} (s : (pushforwardSheaf q).obj.obj U) :
    (pushforwardSheafEnd w).hom.app U s =
      φ.hom.appLE _ _ (PresheafedSpace.map_base_obj_le_of_comp_eq w U.unop) s :=
  (rfl)

variable {w} (hq : IsColimit (Cofork.ofπ q.hom w))
include hq

/-! ### Functions on the quotient -/

/-- **The functions on the quotient are the invariant functions**: `𝒪_Z` is the fixed subsheaf of
`φ` on `q_* 𝒪_X`. -/
theorem isFixedSubsheaf_pushforwardSheafι :
    IsFixedSubsheaf (pushforwardSheafι q) (pushforwardSheafEnd w) := by
  have h (U : (Opens Z)ᵒᵖ) (s : (pushforwardSheaf q).obj.obj U)
      (hs : s = (pushforwardSheafEnd w).hom.app U s) :
      ∃! r, (pushforwardSheafι q).hom.app U r = s :=
    -- the forgetful functor to types sends a ring homomorphism to its underlying function
    Types.unique_of_type_equalizer _ _ (isLimitForkMapOfIsLimit (forget CommRingCat.{v}) _
      (PresheafedSpace.isLimitInvariantSectionsFork hq U.unop)) s hs
  have hinv (U : (Opens Z)ᵒᵖ) (r : Z.sheaf.obj.obj U) :
      (pushforwardSheafEnd w).hom.app U ((pushforwardSheafι q).hom.app U r) =
        (pushforwardSheafι q).hom.app U r :=
    congr($(PresheafedSpace.c_app_comp_appLE_of_comp_eq w U.unop) r)
  exact ⟨fun U r r' hr ↦ (h U _ (hinv U r').symm).unique hr rfl, fun U ↦ Set.ext fun s ↦
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ hinv U r, fun hs ↦ (h U s hs.symm).exists⟩⟩

/-! ### Local eigenunits -/

/-- **Eigenunits over the image of a wandering open**, where `φ` need only be a homeomorphism on
points. If `V` is a wandering open of `X` and `U` is
an open of `Z` contained in its image, then for every invertible global function `c` on `Z` there is
an invertible function `u` on `q⁻¹ U` with `φ u = c * u` that restricts to `1` on `V`. -/
theorem exists_isUnit_isEigensection_of_isWanderingOpen [IsIso φ.hom.base] {V : Opens X}
    (hV : IsWanderingOpen φ.hom.base V) {U : Opens Z} (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : (U : Set Z) ⊆ q.hom.base '' V) {c : Z.sheaf.obj.obj (op ⊤)} (hc : IsUnit c) :
    ∃ u : (pushforwardSheaf q).obj.obj (op U), IsUnit u ∧
      IsEigensection (pushforwardSheafι q) (pushforwardSheafEnd w) isTerminalTop c u ∧
        pushforwardSheafRestrict q hVU u = 1 := by
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  obtain ⟨u, hu, hφ, hu1⟩ := PresheafedSpace.exists_isUnit_appLE_eq_mul_of_isWanderingOpen hq
    X.IsSheaf (e := e) rfl hV hVU hU
      (hc.map (Z.presheaf.map (isTerminalTop.from U).op).hom)
  rw [PresheafedSpace.Hom.appLE_eq_app] at hφ
  exact ⟨u, hu, isEigensection_iff.mpr hφ, hu1⟩

/-- **Local eigenunits.** If every point of `X` lies in a wandering open, then for every invertible
global function `c` on the quotient `Z` there are, locally on `Z`, invertible functions `u` on `X`
with `φ u = c * u`. -/
theorem hasLocalEigenunits_pushforwardSheafι [IsIso φ.hom.base]
    (hφ : nonwanderingSet φ.hom.base = ∅) {c : Z.sheaf.obj.obj (op ⊤)} (hc : IsUnit c) :
    HasLocalEigenunits (pushforwardSheafι q) (pushforwardSheafEnd w) isTerminalTop c := by
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  have hopen : IsOpenQuotientMap q.hom.base :=
    PresheafedSpace.isOpenQuotientMap_base_of_isColimit_cyclicQuotient hq (e := e) rfl
  -- the images of the wandering opens cover `Z`
  choose V hV hx using fun x : X ↦ notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  let U (x : X) : Opens Z := ⟨q.hom.base '' V x, hopen.isOpenMap _ (hV x).isOpen⟩
  have hU : (Opens.grothendieckTopology Z).CoversTop U := by
    refine (Opens.coversTop_iff _ U).mpr (top_unique fun z _ ↦ ?_)
    obtain ⟨x, rfl⟩ := hopen.surjective z
    exact Opens.mem_iSup.mpr ⟨x, x, hx x, rfl⟩
  refine .of_coversTop hU fun x ↦ ?_
  obtain ⟨u, hu, hφ, -⟩ := exists_isUnit_isEigensection_of_isWanderingOpen hq
    (V := ⟨V x, (hV x).isOpen⟩) (hV x) (U := U x) (fun y hy ↦ ⟨y, hy, rfl⟩) subset_rfl hc
  exact ⟨u, hu, hφ⟩

/-! ### Restriction to opens of the covering space -/

/-- **Restriction of eigensections to an open `V` of `X`** lying over an open `U` of `Z`: an
eigensection over `U` is a function on `q⁻¹ U ⊇ V`. It is semilinear over the pullback of functions
`𝒪_Z(U) → 𝒪_X(V)`. -/
def eigensheafRestrict (c : Z.sheaf.obj.obj (op ⊤)) {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) :
    (eigensheaf.{v} (pushforwardSheafι q) (pushforwardSheafEnd w)
      (isFixedSubsheaf_pushforwardSheafι hq).comp_eq isTerminalTop c).val.obj (op U)
      →ₛₗ[(q.hom.appLE U V hVU).hom] X.presheaf.obj (op V) where
  toFun s := pushforwardSheafRestrict q hVU (eigensheaf.coe.{v} s)
  map_add' s t := by rw [eigensheaf.coe_add.{v}, map_add]
  map_smul' r s := by
    rw [eigensheaf.coe_smul.{v}, map_mul, pushforwardSheafRestrict_pushforwardSheafι, smul_eq_mul]

variable {c : Z.sheaf.obj.obj (op ⊤)} {U : Opens Z} {V : Opens X}

@[simp]
theorem eigensheafRestrict_apply (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (s : (eigensheaf.{v} (pushforwardSheafι q) (pushforwardSheafEnd w)
      (isFixedSubsheaf_pushforwardSheafι hq).comp_eq isTerminalTop c).val.obj (op U)) :
    eigensheafRestrict hq c hVU s = pushforwardSheafRestrict q hVU (eigensheaf.coe.{v} s) :=
  (rfl)

/-- Restriction of eigensections to opens of `X` is compatible with shrinking both opens. -/
theorem map_eigensheafRestrict {U' : Opens Z} {V' : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (hVU' : V' ≤ (Opens.map q.hom.base).obj U')
    (i : U' ⟶ U) (j : V' ⟶ V)
    (s : (eigensheaf.{v} (pushforwardSheafι q) (pushforwardSheafEnd w)
      (isFixedSubsheaf_pushforwardSheafι hq).comp_eq isTerminalTop c).val.obj (op U)) :
    X.presheaf.map j.op (eigensheafRestrict hq c hVU s) =
      eigensheafRestrict hq c hVU' ((eigensheaf.{v} (pushforwardSheafι q) (pushforwardSheafEnd w)
        (isFixedSubsheaf_pushforwardSheafι hq).comp_eq isTerminalTop c).val.map i.op s) := by
  rw [eigensheafRestrict_apply, map_pushforwardSheafRestrict hVU hVU' i j]
  -- `rw` cannot be used on the right, where the restriction maps of the eigensheaf take values in a
  -- restriction of scalars of the module of sections
  exact ((eigensheafRestrict_apply hq hVU' _).trans <|
    congrArg (pushforwardSheafRestrict q hVU') (eigensheaf.coe_map.{v} _ s)).symm

/-- **Eigensheaves are trivial on wandering opens**: if `V` is a wandering open of `X` whose image
contains `U`, restriction from the eigensections over `U` to the functions on `V` is bijective, for
every invertible eigenvalue `c`. -/
theorem bijective_eigensheafRestrict [IsIso φ] (hV : IsWanderingOpen φ.hom.base V)
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (hU : (U : Set Z) ⊆ q.hom.base '' V)
    (hc : IsUnit c) : Function.Bijective (eigensheafRestrict hq c hVU) := by
  -- the eigensections over `U` are the multiples of `u`, and `u` restricts to `1`
  obtain ⟨u, hu, hφ, hu1⟩ := exists_isUnit_isEigensection_of_isWanderingOpen hq hV hVU hU hc
  refine (Function.Bijective.of_comp_iff _ (bijective_smul_eigensheaf_mk.{v}
    (hφ := (isFixedSubsheaf_pushforwardSheafι hq).comp_eq)
    (isFixedSubsheaf_pushforwardSheafι hq) hu hφ)).mp ?_
  have hcomp : ⇑(eigensheafRestrict hq c hVU) ∘ (fun r ↦ r • eigensheaf.mk.{v} u hφ) =
      q.hom.appLE U V hVU := funext fun r ↦ by
    rw [Function.comp_apply, map_smulₛₗ, eigensheafRestrict_apply, eigensheaf.coe_mk.{v}, hu1,
      smul_eq_mul, mul_one]
  refine (congrArg Function.Bijective hcomp).mpr ?_
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  have := PresheafedSpace.isIso_appLE_of_isWanderingOpen hq X.IsSheaf (e := e) rfl hV hVU hU
  exact ConcreteCategory.bijective_of_isIso (q.hom.appLE U V hVU)

end SheafOfModules

end

end TauCeti
