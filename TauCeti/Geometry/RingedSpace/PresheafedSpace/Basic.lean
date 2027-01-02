/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Geometry.RingedSpace.PresheafedSpace
import Mathlib.Topology.Category.TopCat.EpiMono
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Category.TopCat.Opens

/-!
# Morphisms of presheafed spaces determined by sections

Two morphisms `α β : X ⟶ Y` of presheafed spaces with the same underlying continuous map agree
once their maps on sections `Γ(Y, U) ⟶ Γ(X, α⁻¹ U)` and `Γ(Y, U) ⟶ Γ(X, β⁻¹ U)` agree up to the
identification `α⁻¹ U = β⁻¹ U`. This is the presheafed-space form of Mathlib's
`AlgebraicGeometry.Scheme.Hom.ext`, and is convenient when a morphism of presheafed spaces is
built by hand before its locality on stalks is known, so that it is not yet a morphism of
locally ringed spaces or of schemes.

For an open `V ≤ f⁻¹ U`, `AlgebraicGeometry.PresheafedSpace.Hom.appLE` packages the restricted
section map `Γ(Y, U) ⟶ Γ(X, V)` obtained by composing `f.c.app (op U)` with the presheaf
restriction on `X`, avoiding `eqToHom` transports on open preimages.

A morphism `f : X ⟶ Y` of presheafed spaces which is surjective on points and whose maps on sections
`Γ(Y, U) ⟶ Γ(X, f⁻¹ U)` are all monomorphisms is an epimorphism: two morphisms out of `Y` which
agree after composing with `f` agree on points because `f` is surjective, and then on sections
because the maps on sections of `f` can be cancelled. This is the sectionwise analogue of
Mathlib's `AlgebraicGeometry.SheafedSpace.epi_of_base_surjective_of_stalk_mono`, and applies when
`𝒪_Y ⟶ f_* 𝒪_X` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.Hom.appLE`: restricted section map `Γ(Y, U) ⟶ Γ(X, V)` for
  `V ≤ f⁻¹ U`.

## Main results

* `AlgebraicGeometry.PresheafedSpace.ext_of_app`: morphisms of presheafed spaces agreeing on the
  underlying map and on sections over every open are equal.
* `AlgebraicGeometry.PresheafedSpace.epi_of_base_surjective_of_c_app_mono`: a morphism which is
  surjective on points and a monomorphism on sections over every open is an epimorphism.
* `AlgebraicGeometry.PresheafedSpace.id_c_comp_pushforwardEq_hom`,
  `AlgebraicGeometry.PresheafedSpace.comp_c_eq_comp_pushforwardComp_inv`: the coefficient
  morphisms of `𝟙 X` and of `α ≫ β` through Mathlib's identifications of direct images.
* `AlgebraicGeometry.PresheafedSpace.comp_id_base`: composition with a first map over the
  identity preserves the second base map and needs no transport on presheaves.
* `AlgebraicGeometry.PresheafedSpace.appLE_comp_appLE_of_comp_eq`,
  `AlgebraicGeometry.PresheafedSpace.appLE_comp_appLE_eq_of_comp_eq`: restricted section maps along
  commutative triangles and squares.
* `AlgebraicGeometry.PresheafedSpace.c_app_comp_appLE_eq_of_comp_eq`: if `f ≫ q = g ≫ q`, then `f`
  and `g` agree on the sections pulled back along `q`.
* `CategoryTheory.Aut.coe_base_zpow`: on points, the integer powers of an automorphism of a
  presheafed space are those of its underlying homeomorphism.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.PresheafedSpace

universe w v u

section

variable {C : Type u} [Category.{v} C] {X Y : PresheafedSpace.{_, _, w} C}

/-- Two morphisms of presheafed spaces are equal if they have the same underlying continuous map
and the same maps on sections over every open subset, up to the induced identification of
preimages. -/
theorem ext_of_app {α β : X ⟶ Y} (w : α.base = β.base)
    (h : ∀ U, α.c.app (op U) ≫ X.presheaf.map (eqToHom congr((Opens.map $w.symm).obj U)).op =
      β.c.app (op U)) : α = β :=
  PresheafedSpace.ext α β w <| by ext U; simpa using h U.unop

/-- **A morphism of presheafed spaces which is surjective on points and a monomorphism on
sections is an epimorphism.** -/
theorem epi_of_base_surjective_of_c_app_mono (f : X ⟶ Y) (h₁ : Function.Surjective f.base)
    (h₂ : ∀ U, Mono (f.c.app U)) : Epi f := by
  refine ⟨fun {Z} g g' e ↦ ?_⟩
  obtain ⟨gb, gc⟩ := g
  obtain ⟨gb', gc'⟩ := g'
  obtain rfl : gb = gb' := ((TopCat.epi_iff_surjective f.base).2 h₁).left_cancellation _ _
    congr(Hom.base $e)
  congr
  ext U
  rw [← cancel_mono (f.c.app _)]
  exact congr(NatTrans.app (Hom.c $e) U)

/-- The coefficient morphism of the identity of `X`, transported along `(𝟙 X).base = 𝟙 X`, is the
identification of `X.presheaf` with its direct image along the identity. -/
theorem id_c_comp_pushforwardEq_hom (X : PresheafedSpace.{_, _, w} C) :
    (𝟙 X : X ⟶ X).c ≫ (TopCat.Presheaf.pushforwardEq (id_base X) X.presheaf).hom =
      (TopCat.Presheaf.Pushforward.id X.presheaf).inv := by
  ext U
  rw [NatTrans.comp_app, id_c_app, TopCat.Presheaf.pushforwardEq_hom_app,
    TopCat.Presheaf.Pushforward.id_inv_app]
  -- morphisms of opens are unique, so the two restrictions compose to the identity
  exact (Functor.map_comp_map_eq _ _ _ (𝟙 U)).trans (CategoryTheory.Functor.map_id _ _)

/-- The coefficient morphism of a composite `α ≫ β` is that of `β`, followed by the direct image
along `β` of that of `α` and the identification `β_* α_* = (α ≫ β)_*`. -/
theorem comp_c_eq_comp_pushforwardComp_inv {Z : PresheafedSpace.{_, _, w} C} (α : X ⟶ Y)
    (β : Y ⟶ Z) :
    (α ≫ β).c = β.c ≫ (TopCat.Presheaf.pushforward C β.base).map α.c ≫
      (TopCat.Presheaf.Pushforward.comp α.base β.base X.presheaf).inv := by
  ext U
  simp

/-- Composition over the identity leaves the second base map unchanged by definition,
so its pushforward needs no transport in the presheaf component. -/
theorem comp_id_base {T : TopCat.{w}} {F G : T.Presheaf C}
    {Z : PresheafedSpace.{_, _, w} C} (φ : G ⟶ F)
    (g : PresheafedSpace.Hom ⟨T, G⟩ Z) :
    PresheafedSpace.comp (X := ⟨T, F⟩) ⟨𝟙 T, φ⟩ g =
      ⟨g.base, g.c ≫ (TopCat.Presheaf.pushforward _ g.base).map φ⟩ := rfl

end

namespace Hom

variable {C : Type u} [Category.{v} C]

/-- Given a morphism of presheafed spaces `f : X ⟶ Y` and open sets `U : Opens Y`, `V : Opens X`
with `V ≤ f⁻¹ U`, this is the induced restriction map `Γ(Y, U) ⟶ Γ(X, V)` on sections. -/
def appLE {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) (U : Opens Y) (V : Opens X)
    (e : V ≤ (Opens.map f.base).obj U) :
    Y.presheaf.obj (op U) ⟶ X.presheaf.obj (op V) :=
  f.c.app (op U) ≫ X.presheaf.map (homOfLE e).op

/-- Unfolding rule for `PresheafedSpace.Hom.appLE`. -/
theorem appLE_def {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) (U : Opens Y) (V : Opens X)
    (e : V ≤ (Opens.map f.base).obj U) :
    f.appLE U V e = f.c.app (op U) ≫ X.presheaf.map (homOfLE e).op := (rfl)

@[reassoc (attr := simp)]
theorem appLE_map {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) {U : Opens Y} {V V' : Opens X}
    (e : V ≤ (Opens.map f.base).obj U) (i : op V ⟶ op V') :
    f.appLE U V e ≫ X.presheaf.map i = f.appLE U V' (i.unop.le.trans e) :=
  (Category.assoc _ _ _).trans <|
    congrArg (f.c.app (op U) ≫ ·) (Functor.map_comp_map_eq X.presheaf _ i _)

@[reassoc (attr := simp)]
theorem map_appLE {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) {U U' : Opens Y} {V : Opens X}
    (e : V ≤ (Opens.map f.base).obj U) (i : op U' ⟶ op U) :
    Y.presheaf.map i ≫ f.appLE U V e =
      f.appLE U' V (e.trans ((Opens.map f.base).map i.unop).le) := by
  rw [appLE, ← Category.assoc, f.c.naturality i, Category.assoc]
  exact congrArg (f.c.app (op U') ≫ ·) (Functor.map_comp_map_eq X.presheaf _ _ _)

theorem app_eq_appLE {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) (U : Opens Y) :
    (f.c.app (op U) : Y.presheaf.obj (op U) ⟶ X.presheaf.obj (op ((Opens.map f.base).obj U))) =
      f.appLE U ((Opens.map f.base).obj U) le_rfl := by
  simp [appLE]

@[simp]
theorem appLE_eq_app {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) (U : Opens Y) :
    f.appLE U ((Opens.map f.base).obj U) le_rfl = f.c.app (op U) :=
  (app_eq_appLE f U).symm

@[simp]
theorem id_appLE (X : PresheafedSpace.{v, u, w} C) {U V : Opens X}
    (e : V ≤ (Opens.map (𝟙 X : X ⟶ X).base).obj U) :
    (𝟙 X : X ⟶ X).appLE U V e = X.presheaf.map (homOfLE e).op := by
  rw [appLE, id_c_app]
  exact Functor.map_comp_map_eq X.presheaf _ _ _

@[reassoc]
theorem appLE_comp_appLE {X Y Z : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Opens Z) (V : Opens Y) (W : Opens X)
    (e₁ : V ≤ (Opens.map g.base).obj U) (e₂ : W ≤ (Opens.map f.base).obj V) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ =
      (f ≫ g).appLE U W
        ((e₂.trans ((Opens.map f.base).map (homOfLE e₁)).le).trans
          (eqToHom (by rw [comp_base, Opens.map_comp_obj])).le) := by
  rw [appLE, appLE, appLE, comp_c_app, Category.assoc]
  refine (congrArg (g.c.app (op U) ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  rw [← Category.assoc, f.c.naturality]
  exact (Category.assoc _ _ _).trans <|
    congrArg (f.c.app _ ≫ ·) (Functor.map_comp_map_eq X.presheaf _ _ _)

@[simp, reassoc]
theorem comp_appLE {X Y Z : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Opens Z) (W : Opens X) (e : W ≤ (Opens.map (f ≫ g).base).obj U) :
    (f ≫ g).appLE U W e =
      g.c.app (op U) ≫ f.appLE ((Opens.map g.base).obj U) W
        (e.trans (eqToHom (by rw [comp_base, Opens.map_comp_obj])).le) := by
  rw [appLE, appLE, comp_c_app]
  refine (Category.assoc _ _ _).trans (congrArg (g.c.app (op U) ≫ ·) ?_)
  exact congrArg (f.c.app _ ≫ X.presheaf.map ·) (Subsingleton.elim _ _)

theorem appLE_congr {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) {U U' : Opens Y}
    {V V' : Opens X} (e : V ≤ (Opens.map f.base).obj U) (hU : U = U') (hV : V = V')
    (P : ∀ {R S : C} (_ : R ⟶ S), Prop) :
    P (f.appLE U V e) ↔ P (f.appLE U' V' (hU ▸ hV ▸ e)) := by
  subst hU; subst hV; rfl

theorem congr_appLE {X Y : PresheafedSpace.{v, u, w} C} {k₁ k₂ : X ⟶ Y} (hk : k₁ = k₂)
    {U : Opens Y} {V : Opens X}
    (h₁ : V ≤ (Opens.map k₁.base).obj U) (h₂ : V ≤ (Opens.map k₂.base).obj U) :
    k₁.appLE U V h₁ = k₂.appLE U V h₂ := by
  subst hk; rfl

end Hom

/-! ### Morphisms with equal composites -/

section CompEq

variable {C : Type u} [Category.{v} C] {X Y Z : PresheafedSpace.{v, u, w} C}

/-- In a commutative triangle `f ≫ g = k`, the restricted section maps of `g` and `f` compose to
that of `k`. For `f ≫ g = g`, this says that the sections pulled back along `g` are invariant under
`f`. -/
@[reassoc]
theorem appLE_comp_appLE_of_comp_eq {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k)
    {U : Opens Z} {V : Opens Y} {W : Opens X} (e₁ : V ≤ (Opens.map g.base).obj U)
    (e₂ : W ≤ (Opens.map f.base).obj V) (e₃ : W ≤ (Opens.map k.base).obj U) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ = k.appLE U W e₃ :=
  (Hom.appLE_comp_appLE ..).trans (Hom.congr_appLE h _ _)

/-- The two ways around a commutative square `f ≫ g = f' ≫ g'` agree on sections. -/
@[reassoc]
theorem appLE_comp_appLE_eq_of_comp_eq {Y' : PresheafedSpace.{v, u, w} C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') {U : Opens Z} {V : Opens Y} {V' : Opens Y'}
    {W : Opens X} (e₁ : V ≤ (Opens.map g.base).obj U) (e₂ : W ≤ (Opens.map f.base).obj V)
    (e₃ : V' ≤ (Opens.map g'.base).obj U) (e₄ : W ≤ (Opens.map f'.base).obj V') :
    g.appLE U V e₁ ≫ f.appLE V W e₂ = g'.appLE U V' e₃ ≫ f'.appLE V' W e₄ :=
  (appLE_comp_appLE_of_comp_eq h ..).trans (Hom.appLE_comp_appLE ..).symm

section

variable {f g : X ⟶ Y} {q : Y ⟶ Z}

/-- If `f ≫ q = g ≫ q`, the preimage of an open under `f ≫ q` is contained in its preimage under
`g ≫ q`. -/
theorem map_base_obj_le_map_base_obj_of_comp_eq (h : f ≫ q = g ≫ q) (U : Opens Z) :
    (Opens.map f.base).obj ((Opens.map q.base).obj U) ≤
      (Opens.map g.base).obj ((Opens.map q.base).obj U) :=
  -- the map of spaces of a composite is the composite of the maps of spaces, by definition
  (TopologicalSpace.Opens.map_obj_map_obj_eq_of_comp_eq (congrArg Hom.base h) U).le

/-- If `f ≫ q = g ≫ q`, then `f` and `g` agree on the sections pulled back along `q`. -/
theorem c_app_comp_appLE_eq_of_comp_eq (h : f ≫ q = g ≫ q) (U : Opens Z) :
    q.c.app (op U) ≫ f.appLE _ _ le_rfl =
      q.c.app (op U) ≫ g.appLE _ _ (map_base_obj_le_map_base_obj_of_comp_eq h U) := by
  rw [Hom.app_eq_appLE]
  exact appLE_comp_appLE_eq_of_comp_eq h ..

end

variable {φ : X ⟶ X} {q : X ⟶ Z}

/-- The preimage in `X` of an open under a `φ`-invariant morphism `X ⟶ Z` is stable under `φ`. -/
theorem map_base_obj_le_of_comp_eq (h : 𝟙 X ≫ q = φ ≫ q) (U : Opens Z) :
    (Opens.map q.base).obj U ≤ (Opens.map φ.base).obj ((Opens.map q.base).obj U) :=
  -- the preimage under the identity is the open itself by definition
  map_base_obj_le_map_base_obj_of_comp_eq h U

/-- The sections of a presheafed space `Z` pulled back along a `φ`-invariant morphism `X ⟶ Z` are
`φ`-invariant. -/
@[reassoc]
theorem c_app_comp_appLE_of_comp_eq (h : 𝟙 X ≫ q = φ ≫ q) (U : Opens Z) :
    q.c.app (op U) ≫ φ.appLE _ _ (map_base_obj_le_of_comp_eq h U) = q.c.app (op U) := by
  refine (c_app_comp_appLE_eq_of_comp_eq h U).symm.trans ?_
  rw [Hom.id_appLE]
  exact (congrArg (_ ≫ ·) (X.presheaf.map_id _)).trans (Category.comp_id _)

end CompEq

end AlgebraicGeometry.PresheafedSpace

namespace CategoryTheory.Aut

open AlgebraicGeometry

universe w v u

variable {C : Type u} [Category.{v} C] {X : PresheafedSpace.{_, _, w} C}

/-- On points, the integer powers of an automorphism of a presheafed space are those of its
underlying homeomorphism. -/
theorem coe_base_zpow (γ : Aut X) {e : X ≃ₜ X} (he : ⇑γ.asIso.hom.base = e) (n : ℤ) :
    ⇑(γ ^ n).asIso.hom.base = ⇑(e ^ n) := by
  let F : Aut X →* (X ≃ₜ X) :=
    { toFun f := TopCat.homeoOfIso ((PresheafedSpace.forget C).mapIso f.asIso)
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hF : F γ = e := Homeomorph.ext (congrFun he)
  rw [← hF, ← map_zpow]
  -- both sides are the map underlying the morphism `γ ^ n`
  rfl

end CategoryTheory.Aut
