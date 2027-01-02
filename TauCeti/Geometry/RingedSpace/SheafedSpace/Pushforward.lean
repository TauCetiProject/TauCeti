/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import TauCeti.Algebra.Category.Ring.Presheaf.Coefficients
public import TauCeti.Geometry.RingedSpace.BasicOpen
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
public import TauCeti.Topology.Sheaves.Pushforward.End

import TauCeti.CategoryTheory.Thin

/-!
# The direct image of the structure sheaf of a sheafed space

For a morphism `q : X ⟶ Z` of sheafed spaces, the sections of the direct image `q_* 𝒪_X` over an
open `U` of `Z` are the functions on `q⁻¹ U`. This file packages it as a sheaf on `Z` together with
the maps that come with it:

* the pullback of functions `𝒪_Z ⟶ q_* 𝒪_X`;
* the endomorphism of `q_* 𝒪_X` given by an endomorphism `φ` of `X` over `Z`, which preserves
  `q⁻¹ U`, and which fixes the functions pulled back from `Z`;
* for ringed spaces, the restriction of functions from `q⁻¹ U` to an open `V ⊆ q⁻¹ U`.

## Main definitions

* `AlgebraicGeometry.SheafedSpace.pushforwardSheaf`: the sheaf `q_* 𝒪_X`.
* `AlgebraicGeometry.SheafedSpace.sheafMap`: the morphism `𝒪_Z ⟶ q_* 𝒪_X`.
* `AlgebraicGeometry.SheafedSpace.pushforwardSheafEnd`: the endomorphism of `q_* 𝒪_X` given by `φ`.
* `AlgebraicGeometry.SheafedSpace.pushforwardSheafRestrict`: the restriction of functions from
  `q⁻¹ U` to an open `V ⊆ q⁻¹ U`.
* `AlgebraicGeometry.SheafedSpace.pushforwardRingedSpace`: the space `Z` with the sheaf of rings
  `q_* 𝒪_X`, for ringed spaces. The basic open on it of a section `s` over `U` is the largest open
  `V ⊆ U` such that the function `s` is invertible on `q⁻¹ V`.

## Main results

* `AlgebraicGeometry.SheafedSpace.sheafMap_comp_pushforwardSheafEnd`: functions pulled back
  from `Z` are invariant under `φ`; for ringed spaces,
  `AlgebraicGeometry.SheafedSpace.pushforwardSheafEnd_hom_app_sheafMap` says so on sections.
* `AlgebraicGeometry.SheafedSpace.pushforwardSheafRestrict_coefficientHom`: restriction to `V`
  commutes with the action of coefficients given by global functions on `X`.
* `AlgebraicGeometry.SheafedSpace.le_basicOpen_pushforwardRingedSpace_iff`: the characterization of
  the basic opens of `q_* 𝒪_X` in terms of those of `X`.
* `AlgebraicGeometry.SheafedSpace.inf_preimage_basicOpen_eq_basicOpen_pushforwardSheafEnd`: if `φ`
  is local on stalks, then on `q⁻¹ U` the preimage under `φ` of the basic open of a function is the
  basic open of its image under the endomorphism given by `φ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.SheafedSpace

universe w v u

noncomputable section

section General

variable {C : Type u} [Category.{v} C] {X Z : SheafedSpace.{u, v, w} C} {φ : X ⟶ X} (q : X ⟶ Z)

/-- The direct image `q_* 𝒪_X` of the structure sheaf, a sheaf on `Z`. -/
-- Exposed, so that its sections over `U` are by definition those of `𝒪_X` over `q⁻¹ U`. It is not
-- an abbreviation, as `simp` would then rewrite the types of its sections in the lemmas below.
@[expose]
def pushforwardSheaf : TopCat.Sheaf C (Z : TopCat) :=
  (TopCat.Sheaf.pushforward _ q.hom.base).obj X.sheaf

/-- The restriction maps of `q_* 𝒪_X` are those of `𝒪_X` between the preimages under `q`. -/
theorem pushforwardSheaf_obj_map {U V : (Opens Z)ᵒᵖ} (i : U ⟶ V) :
    (pushforwardSheaf q).obj.map i = X.presheaf.map ((Opens.map q.hom.base).map i.unop).op :=
  (rfl)

/-- The morphism `𝒪_Z ⟶ q_* 𝒪_X` given by the pullback of functions along `q : X ⟶ Z`. For schemes
this is `AlgebraicGeometry.Scheme.Hom.sheafMap`. -/
def sheafMap : Z.sheaf ⟶ pushforwardSheaf q :=
  ⟨q.hom.c⟩

/-- On sections, `sheafMap` is the pullback of functions. -/
theorem sheafMap_hom_app (U : (Opens Z)ᵒᵖ) :
    (sheafMap q).hom.app U = q.hom.c.app U :=
  (rfl)

variable {q} (w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom)

/-- The endomorphism of `q_* 𝒪_X` given by an endomorphism `φ` of `X` over `Z`: on the sections over
`U` it is the pullback of functions along `φ`, which preserves `q⁻¹ U`. -/
def pushforwardSheafEnd : pushforwardSheaf q ⟶ pushforwardSheaf q :=
  TopCat.Sheaf.pushforwardEnd (F := X.sheaf) (congrArg PresheafedSpace.Hom.base w) ⟨φ.hom.c⟩

/-- `pushforwardSheafEnd` is the endomorphism `TopCat.Sheaf.pushforwardEnd` of the direct image of
the structure sheaf given by `φ`. -/
theorem pushforwardSheafEnd_def :
    pushforwardSheafEnd w =
      TopCat.Sheaf.pushforwardEnd (F := X.sheaf) (congrArg PresheafedSpace.Hom.base w) ⟨φ.hom.c⟩ :=
  (rfl)

/-- On sections, `pushforwardSheafEnd` is the pullback of functions along `φ`. -/
theorem pushforwardSheafEnd_hom_app (U : (Opens Z)ᵒᵖ) :
    (pushforwardSheafEnd w).hom.app U =
      φ.hom.appLE _ _
        (Opens.map_obj_le_of_comp_eq (congrArg PresheafedSpace.Hom.base w) U.unop) :=
  (TopCat.Sheaf.pushforwardEnd_hom_app _ _ U).trans (PresheafedSpace.Hom.appLE_def ..).symm

/-- The functions pulled back from `Z` are `φ`-invariant. -/
@[reassoc (attr := simp)]
theorem sheafMap_comp_pushforwardSheafEnd :
    sheafMap q ≫ pushforwardSheafEnd w = sheafMap q := by
  ext U : 3
  -- composites of morphisms of sheaves are evaluated on sections one at a time, by definition
  exact congr($(sheafMap_hom_app q U) ≫ $(pushforwardSheafEnd_hom_app w U)).trans
    ((PresheafedSpace.c_app_comp_appLE_of_comp_eq w U.unop).trans (sheafMap_hom_app q U).symm)

end General

section Ring

variable {X Z : SheafedSpace.{v + 1, v, w} CommRingCat.{v}} (q : X ⟶ Z)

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

variable {q}

/-- The restriction to `q⁻¹ U` of a section `s` of `q_* 𝒪_X` over `U` is `s`, regarded as a function
on `q⁻¹ U`. This is not a `simp` lemma: `pushforwardSheafRestrict q le_rfl s` is the form in which
statements about functions on `X`, such as those on basic opens below, refer to `s`. -/
theorem pushforwardSheafRestrict_le_rfl {U : Opens Z} (s : (pushforwardSheaf q).obj.obj (op U)) :
    pushforwardSheafRestrict q le_rfl s = s :=
  -- this is the restriction map of `𝒪_X` along the identity of `q⁻¹ U`
  (pushforwardSheafRestrict_apply q le_rfl s).trans
    (ConcreteCategory.congr_hom (X.presheaf.map_id (op ((Opens.map q.hom.base).obj U))) s)

/-- The functions pulled back from `Z` are `φ`-invariant. This is
`sheafMap_comp_pushforwardSheafEnd` on sections. -/
@[simp]
theorem pushforwardSheafEnd_hom_app_sheafMap {φ : X ⟶ X}
    (w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom) {U : (Opens Z)ᵒᵖ} (r : Z.sheaf.obj.obj U) :
    (pushforwardSheafEnd w).hom.app U ((sheafMap q).hom.app U r) = (sheafMap q).hom.app U r := by
  rw [← ConcreteCategory.comp_apply, sheafMap_hom_app, pushforwardSheafEnd_hom_app]
  exact ConcreteCategory.congr_hom (PresheafedSpace.c_app_comp_appLE_of_comp_eq w U.unop) r

/-- The restriction to `V` of a function pulled back from `U` is its pullback to `V`. -/
@[simp]
theorem pushforwardSheafRestrict_sheafMap {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (r : Z.sheaf.obj.obj (op U)) :
    pushforwardSheafRestrict q hVU ((sheafMap q).hom.app (op U) r) =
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
      pushforwardSheafRestrict q hVU' ((pushforwardSheaf q).obj.map i.op s) := by
  rw [pushforwardSheafRestrict_apply, pushforwardSheafRestrict_apply, pushforwardSheaf_obj_map]
  exact _root_.CategoryTheory.Functor.map_map_apply_eq_map_map_apply X.presheaf (homOfLE hVU).op
    j.op ((Opens.map q.hom.base).map i).op (homOfLE hVU').op s

/-- Let `c` be a ring homomorphism to the global sections of `q_* 𝒪_X`, which are by definition the
global functions on `X`. The coefficients over an open `U` of `Z`, for the sheaf `q_* 𝒪_X`, restrict
to the coefficients over `V ⊆ q⁻¹ U`, for the sheaf `𝒪_X`. -/
@[simp]
theorem pushforwardSheafRestrict_coefficientHom {L : Type*} [Semiring L]
    (c : L →+* (pushforwardSheaf q).obj.obj (op ⊤)) {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (a : L) :
    pushforwardSheafRestrict q hVU
        ((pushforwardSheaf q).obj.coefficientHom isTerminalTop c (op U) a) =
      X.presheaf.coefficientHom isTerminalTop c (op V) a := by
  rw [pushforwardSheafRestrict_apply, Functor.coefficientHom_apply, pushforwardSheaf_obj_map]
  exact (_root_.CategoryTheory.Functor.map_map_apply X.presheaf _ _ _ _).trans
    (Functor.coefficientHom_apply (P := X.presheaf) isTerminalTop c (op V) a).symm

end Ring

section BasicOpen

/-- The space `Z` with the sheaf of rings `q_* 𝒪_X`, for a morphism `q : X ⟶ Z` of ringed spaces. -/
abbrev pushforwardRingedSpace {X Z : RingedSpace.{v, w}} (q : X ⟶ Z) : RingedSpace.{v, w} where
  carrier := Z.carrier
  presheaf := (pushforwardSheaf q).obj
  IsSheaf := (pushforwardSheaf q).property

-- Mathlib defines `RingedSpace.basicOpen` only for spaces and rings in the same universe
variable {X Z : RingedSpace.{v, v}} (q : X ⟶ Z) {U V : Opens Z}

/-- **The basic opens of `q_* 𝒪_X`**: an open `V ⊆ U` lies in the basic open of a section `s` of
`q_* 𝒪_X` over `U` exactly when `q⁻¹ V` lies in the basic open of `s` as a function on `q⁻¹ U`. -/
theorem le_basicOpen_pushforwardRingedSpace_iff (hVU : V ≤ U)
    (s : (pushforwardSheaf q).obj.obj (op U)) :
    V ≤ (pushforwardRingedSpace q).basicOpen s ↔
      (Opens.map q.hom.base).obj V ≤ X.basicOpen (pushforwardSheafRestrict q le_rfl s) := by
  rw [X.le_basicOpen_iff ((Opens.map q.hom.base).map (homOfLE hVU)).le,
    map_pushforwardSheafRestrict le_rfl le_rfl (homOfLE hVU),
    (pushforwardRingedSpace q).le_basicOpen_iff hVU s, pushforwardSheafRestrict_le_rfl]
  -- the presheaf of `pushforwardRingedSpace q` is that of `pushforwardSheaf q` by definition
  exact Iff.rfl

/-- The function `s` on `q⁻¹ U` is invertible on the preimage of the basic open of `s` as a section
of `q_* 𝒪_X`. -/
theorem preimage_basicOpen_pushforwardRingedSpace_le (s : (pushforwardSheaf q).obj.obj (op U)) :
    (Opens.map q.hom.base).obj ((pushforwardRingedSpace q).basicOpen s) ≤
      X.basicOpen (pushforwardSheafRestrict q le_rfl s) :=
  (le_basicOpen_pushforwardRingedSpace_iff q ((pushforwardRingedSpace q).basicOpen_le s) s).mp
    le_rfl

variable {q}

/-- If `φ` is local on stalks, then on `q⁻¹ U` the preimage under `φ` of the locus where the
function `s` is invertible is the locus where its image under `pushforwardSheafEnd` is
invertible. -/
theorem inf_preimage_basicOpen_eq_basicOpen_pushforwardSheafEnd {φ : X ⟶ X}
    [∀ x, IsLocalHom (φ.hom.stalkMap x).hom]
    (w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom)
    (s : (pushforwardSheaf q).obj.obj (op U)) :
    (Opens.map q.hom.base).obj U ⊓
        (Opens.map φ.hom.base).obj (X.basicOpen (pushforwardSheafRestrict q le_rfl s)) =
      X.basicOpen
        (pushforwardSheafRestrict q le_rfl ((pushforwardSheafEnd w).hom.app (op U) s)) := by
  rw [pushforwardSheafRestrict_le_rfl, pushforwardSheafRestrict_le_rfl,
    pushforwardSheafEnd_hom_app]
  exact RingedSpace.inf_preimage_basicOpen_eq_basicOpen_appLE φ
    (Opens.map_obj_le_of_comp_eq (congrArg PresheafedSpace.Hom.base w) U) s

end BasicOpen

end

end AlgebraicGeometry.SheafedSpace
