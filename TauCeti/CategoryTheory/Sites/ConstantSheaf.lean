/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Limits.Final

/-!
# Constant sheaves: restriction, vanishing, pullback and change of coefficients

On any site, the constant sheaf with value `A` is the sheafification of the constant presheaf,
whose restriction maps are identities; so restricting the image of `A` in the sections over `U`
gives its image over `V`.

Let `u : C ⥤ D` be a continuous functor from a site `(C, J)` to a site `(D, K)`, whose sheaf
pushforward `u_* : Sheaf K A ⥤ Sheaf J A` has the left adjoint `u^* = u.sheafPullback A J K`.
For every `X : A` there is a canonical comparison `u^* (X_J) ⟶ X_K` between the pullback of the
constant sheaf on `(C, J)` and the constant sheaf on `(D, K)`: it is adjoint to the map of
presheaves `X ⟶ (X_K)(u -)` induced by sheafification.

When `u` is final, which holds for instance when `u` is representably flat
(`CategoryTheory.Functor.final_of_representablyFlat`), so in particular for a morphism of sites,
this comparison is an isomorphism: maps out of either side into a sheaf `F` on `(D, K)` are cones
with apex `X` over `F`, restricted along `u` in the first case. Its inverse is described by the
unit of the adjunction `u^* ⊣ u_*`, on sections over the objects `u(U)` and, through the
adjunctions between constant sheaves and sections over terminal objects, on global sections.

For a functor `G : A ⥤ B` preserving sheafification, the sheafified composite with `G` sends the
constant sheaf with value `X` to the constant sheaf with value `G X`, on any site.

Separately, since the constant sheaf functor is left adjoint to sections over a terminal object
`T`, a constant sheaf whose sections over `T` vanish is zero
(`CategoryTheory.Sheaf.isZero_of_isConstant_of_isZero_obj`); for the same reason, the constant
sheaf with value a zero object is zero (`CategoryTheory.Sheaf.isZero_constantSheaf_obj`).

## Main declarations

* `CategoryTheory.toSheafify_app_const_comp_map`: restricting the image of `A` in the sections
  of the constant sheaf over `U` to `V` gives its image over `V`; its elementwise form is
  `CategoryTheory.toSheafify_app_const_map_apply`.
* `CategoryTheory.toSheafify_comp_constantSheaf_map_hom`: the constant sheaf functor on a
  morphism commutes with the canonical maps from the constant presheaves.
* `CategoryTheory.constantSheaf_hom_ext`: morphisms out of a constant sheaf are determined by
  their composites with the canonical map from the constant presheaf.
* `CategoryTheory.Sheaf.isZero_of_isConstant_of_isZero_obj`: a constant sheaf with vanishing
  sections over a terminal object is zero.
* `CategoryTheory.Sheaf.isZero_constantSheaf_obj`: on a site with a terminal object, the constant
  sheaf with value a zero object is zero.
* `CategoryTheory.Functor.sheafPullbackConstantSheafHom`: the comparison `u^* (X_J) ⟶ X_K`.
* `CategoryTheory.Functor.homEquiv_sheafPullbackConstantSheafHom`: the comparison is adjoint to
  the canonical map into the sheafification.
* `CategoryTheory.Functor.sheafPullbackConstantSheafHom_naturality`: the comparison is natural
  in `X`.
* `CategoryTheory.Functor.sheafPullbackConstantSheafIso`: the comparison as an isomorphism, for
  `u` final.
* `CategoryTheory.Functor.constantSheafCompSheafPullbackIso`: these isomorphisms as a natural
  isomorphism between functors of the value, for `u` final.
* `CategoryTheory.Functor.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv`: the
  inverse comparison `X_K ⟶ u^* (X_J)`, read on sections over objects `u(U)`, is the unit of the
  adjunction `u^* ⊣ u_*` on the constant section `X ⟶ X_J(U)`.
* `CategoryTheory.Functor.constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map`:
  under the adjunctions `constantSheafAdj` at a terminal object `T` and at `u(T)`, precomposition
  with the inverse comparison is the unit of `u^* ⊣ u_*` on sections over `T`.
* `CategoryTheory.Sheaf.constantSheafCompComposeAndSheafifyIso`: `Sheaf.composeAndSheafify J G`
  sends the constant sheaf with value `X` to the constant sheaf with value `G X`.
* `CategoryTheory.toSheafify_comp_constantCommuteCompose_inv_app_hom`: the inverse comparison
  carries the canonical map to the sheafification to the corresponding canonical map.
* `CategoryTheory.Sheaf.isConstant_constantSheaf_obj`: every constant sheaf
  `(constantSheaf J D).obj X` is constant.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

section ConstantPresheafRestriction

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {D : Type*} [Category* D]
  [HasWeakSheafify J D]

/-- On any site, restricting the image of `A` in the sections of the constant sheaf over `U`
along `i : U ⟶ V` gives the image of `A` over `V`, since the constant presheaf has identity
restrictions. -/
@[reassoc (attr := simp)]
theorem toSheafify_app_const_comp_map (A : D) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (toSheafify J ((Functor.const _).obj A)).app U ≫ ((constantSheaf J D).obj A).obj.map i =
      (toSheafify J ((Functor.const _).obj A)).app V :=
  -- `((constantSheaf J D).obj A).obj` is by definition the sheafification of the constant
  -- presheaf, whose restriction maps are identities.
  ((toSheafify J ((Functor.const _).obj A)).naturality i).symm.trans (by simp)

/-- The elementwise form of `toSheafify_app_const_comp_map`: restricting the image of `a : A` in
the sections of the constant sheaf over `U` along `i : U ⟶ V` gives the image of `a` over `V`. -/
@[simp]
theorem toSheafify_app_const_map_apply {FD : D → D → Type*} {CD : D → Type*}
    [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]
    (A : D) {U V : Cᵒᵖ} (i : U ⟶ V) (a : ToType A) :
    ((constantSheaf J D).obj A).obj.map i ((toSheafify J ((Functor.const _).obj A)).app U a) =
      (toSheafify J ((Functor.const _).obj A)).app V a := by
  rw [← ConcreteCategory.comp_apply, toSheafify_app_const_comp_map]

/-- On any site, the constant sheaf functor sends `f : A ⟶ B` to the sheafification of the
constant presheaf map, so it commutes with the canonical maps from the constant presheaves. -/
@[reassoc]
theorem toSheafify_comp_constantSheaf_map_hom {A B : D} (f : A ⟶ B) :
    toSheafify J ((Functor.const _).obj A) ≫ ((constantSheaf J D).map f).hom =
      (Functor.const _).map f ≫ toSheafify J ((Functor.const _).obj B) :=
  -- `constantSheaf J D` is by definition the constant presheaf functor followed by
  -- sheafification.
  (toSheafify_naturality J ((Functor.const _).map f)).symm

/-- Two morphisms out of the constant sheaf with value `A` are equal if they agree after
composing with the canonical map from the constant presheaf. -/
theorem constantSheaf_hom_ext {A : D} {F : Sheaf J D} {f g : (constantSheaf J D).obj A ⟶ F}
    (h : toSheafify J ((Functor.const _).obj A) ≫ f.hom =
      toSheafify J ((Functor.const _).obj A) ≫ g.hom) : f = g :=
  Sheaf.hom_ext (sheafify_hom_ext J _ _ F.property h)

end ConstantPresheafRestriction

section ChangeCoefficients

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  {D B : Type*} [Category* D] [Category* B] [HasWeakSheafify J D] [HasWeakSheafify J B]
  (F : D ⥤ B) [J.HasSheafCompose F] [J.PreservesSheafification F]

/-- The comparison between the constant sheaf of the changed coefficients and the change
of coefficients of the constant sheaf sends the canonical constant sections to each other. -/
@[reassoc]
lemma toSheafify_comp_constantCommuteCompose_inv_app_hom (M : D) :
    toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj M)) ≫
      ((constantCommuteCompose J F).inv.app M).hom =
    (Functor.constComp Cᵒᵖ M F).inv ≫
      Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj M)) F := by
  have h : Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj M)) F ≫
      ((constantCommuteCompose J F).hom.app M).hom =
      (Functor.constComp Cᵒᵖ M F).hom ≫
        toSheafify J ((Functor.const Cᵒᵖ).obj (F.obj M)) := by
    rw [constantCommuteCompose_hom_app_hom, ← Category.assoc, sheafComposeIso_inv_fac,
      ← toSheafify_naturality]
  -- Cancel the comparison isomorphism. The identity on the sheaf is an identity on its
  -- underlying presheaf by definition, so its composite is reduced by definitional equality.
  rw [← cancel_mono ((constantCommuteCompose J F).hom.app M).hom, Category.assoc]
  rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app,
    ObjectProperty.FullSubcategory.id_hom]
  erw [Category.comp_id]
  rw [Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end ChangeCoefficients

end CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (u : C ⥤ D)
  (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K] [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [HasWeakSheafify J A] [HasWeakSheafify K A]

noncomputable section

/-- The canonical comparison `u^* (X_J) ⟶ X_K` from the pullback of the constant sheaf with value
`X` on `(C, J)` to the constant sheaf with value `X` on `(D, K)`, both written as
sheafifications of constant presheaves (Mathlib's `constantSheaf` is by definition this
sheafification). It is adjoint, for the composite of sheafification and `u^* ⊣ u_*`, to the map
of presheaves `X ⟶ (X_K)(u -)` given by the canonical map to the sheafification. -/
def sheafPullbackConstantSheafHom (X : A) :
    (u.sheafPullback A J K).obj ((presheafToSheaf J A).obj ((Functor.const Cᵒᵖ).obj X)) ⟶
      (presheafToSheaf K A).obj ((Functor.const Dᵒᵖ).obj X) :=
  (((sheafificationAdjunction J A).comp (u.sheafAdjunctionContinuous A J K)).homEquiv _ _).symm
    ((constCompWhiskeringLeftIso _ (C := A) u.op).inv.app X ≫
      ((whiskeringLeft _ _ A).obj u.op).map (toSheafify K ((Functor.const Dᵒᵖ).obj X)) ≫
      (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).inv.app _)

/-- Maps out of `X_K` and out of `u^* (X_J)` into a sheaf `F` on `(D, K)` correspond to cones with
apex `X` over `F` and over `F(u -)` respectively; precomposition with
`sheafPullbackConstantSheafHom` is restriction of cones along `u`. -/
lemma homEquiv_sheafPullbackConstantSheafHom_comp (X : A) {F : Sheaf K A}
    (g : (presheafToSheaf K A).obj ((Functor.const Dᵒᵖ).obj X) ⟶ F) :
    ((sheafificationAdjunction J A).comp (u.sheafAdjunctionContinuous A J K)).homEquiv _ _
      (u.sheafPullbackConstantSheafHom A J K X ≫ g) =
      Functor.whiskerLeft u.op ((sheafificationAdjunction K A).homEquiv _ _ g) := by
  rw [sheafPullbackConstantSheafHom, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]
  ext U
  rw [Adjunction.homEquiv_apply]
  simp only [const_obj_obj, comp_obj, ObjectProperty.ι_obj, whiskeringLeft_obj_obj,
    whiskeringLeft_obj_map, comp_map, ObjectProperty.ι_map, Category.assoc, NatTrans.comp_app,
    op_obj, constCompWhiskeringLeftIso_inv_app_app, whiskerLeft_app,
    sheafPushforwardContinuousCompSheafToPresheafIso_inv_app_app,
    sheafPushforwardContinuous_map_hom_app, Category.id_comp, sheafificationAdjunction_unit_app]
  -- The remaining identity is on the sections of the pushforward of the sheafification, whose
  -- type `simp` does not match against `Category.id_comp` syntactically.
  exact congrArg _ (Category.id_comp _)

/-- The comparison `u^* (X_J) ⟶ X_K` corresponds, for the composite of sheafification and
`u^* ⊣ u_*`, to the canonical map `X ⟶ (X_K)(u -)` into the sheafification. -/
lemma homEquiv_sheafPullbackConstantSheafHom (X : A) :
    ((sheafificationAdjunction J A).comp (u.sheafAdjunctionContinuous A J K)).homEquiv _ _
      (u.sheafPullbackConstantSheafHom A J K X) =
      Functor.whiskerLeft u.op (toSheafify K ((Functor.const Dᵒᵖ).obj X)) := by
  have h := homEquiv_sheafPullbackConstantSheafHom_comp u A J K X (𝟙 _)
  rw [Category.comp_id, Adjunction.homEquiv_id, sheafificationAdjunction_unit_app] at h
  exact h

/-- The comparison `u^* (X_J) ⟶ X_K` is natural in `X`. -/
@[reassoc (attr := simp)]
lemma sheafPullbackConstantSheafHom_naturality {X Y : A} (f : X ⟶ Y) :
    (u.sheafPullback A J K).map ((presheafToSheaf J A).map ((Functor.const Cᵒᵖ).map f)) ≫
      u.sheafPullbackConstantSheafHom A J K Y =
      u.sheafPullbackConstantSheafHom A J K X ≫
        (presheafToSheaf K A).map ((Functor.const Dᵒᵖ).map f) := by
  let adj := (sheafificationAdjunction J A).comp (u.sheafAdjunctionContinuous A J K)
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left ((Functor.const Cᵒᵖ).map f) _).trans ?_
  rw [homEquiv_sheafPullbackConstantSheafHom_comp, sheafPullbackConstantSheafHom,
    Equiv.apply_symm_apply, ← Category.comp_id ((presheafToSheaf K A).map _),
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_id, sheafificationAdjunction_unit_app]
  ext U
  simp only [const_obj_obj, comp_obj, ObjectProperty.ι_obj, whiskeringLeft_obj_obj,
    whiskeringLeft_obj_map, NatTrans.comp_app, op_obj, constCompWhiskeringLeftIso_inv_app_app,
    whiskerLeft_app, sheafPushforwardContinuousCompSheafToPresheafIso_inv_app_app,
    Category.id_comp, const_map_app]
  -- The remaining identity is on the sections of the pushforward of the sheafification, whose
  -- type `simp` does not match against `Category.comp_id` syntactically.
  exact congrArg _ (Category.comp_id _)

instance [u.Final] (X : A) : IsIso (u.sheafPullbackConstantSheafHom A J K X) := by
  let adj := (sheafificationAdjunction J A).comp (u.sheafAdjunctionContinuous A J K)
  rw [isIso_iff_coyoneda_map_bijective]
  intro F
  have : (fun g => u.sheafPullbackConstantSheafHom A J K X ≫ g) =
      (adj.homEquiv _ _).symm ∘ Initial.constHomEquiv u.op F.obj X ∘
        (sheafificationAdjunction K A).homEquiv _ _ := by
    ext1 g
    exact (adj.homEquiv _ _).eq_symm_apply.2
      ((homEquiv_sheafPullbackConstantSheafHom_comp u A J K X g).trans
        (Initial.constHomEquiv_apply _ _ _ _).symm)
  rw [this]
  exact (adj.homEquiv _ _).symm.bijective.comp ((Initial.constHomEquiv u.op F.obj X).bijective.comp
    ((sheafificationAdjunction K A).homEquiv _ _).bijective)

/-- For `u` final, the pullback of the constant sheaf with value `X` on `(C, J)` is the constant
sheaf with value `X` on `(D, K)`, through `sheafPullbackConstantSheafHom`. -/
def sheafPullbackConstantSheafIso [u.Final] (X : A) :
    (u.sheafPullback A J K).obj ((constantSheaf J A).obj X) ≅ (constantSheaf K A).obj X :=
  -- `constantSheaf J A` is by definition `Functor.const Cᵒᵖ ⋙ presheafToSheaf J A`; elaborating
  -- `asIso` without the expected type lets the `IsIso` instance be found in the latter form.
  (asIso (u.sheafPullbackConstantSheafHom A J K X) :)

@[simp]
lemma sheafPullbackConstantSheafIso_hom [u.Final] (X : A) :
    (u.sheafPullbackConstantSheafIso A J K X).hom = u.sheafPullbackConstantSheafHom A J K X :=
  (rfl)

/-- For `u` final, the inverse comparison `X_K ⟶ u^* (X_J)` is natural in `X`. -/
@[reassoc (attr := simp)]
lemma sheafPullbackConstantSheafIso_inv_naturality [u.Final] {X Y : A} (f : X ⟶ Y) :
    (constantSheaf K A).map f ≫ (u.sheafPullbackConstantSheafIso A J K Y).inv =
      (u.sheafPullbackConstantSheafIso A J K X).inv ≫
        (u.sheafPullback A J K).map ((constantSheaf J A).map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (sheafPullbackConstantSheafHom_naturality u A J K f).symm

/-- For `u` final, the pullback of constant sheaves is the constant sheaf functor: the isomorphisms
`sheafPullbackConstantSheafIso` as a natural isomorphism. -/
def constantSheafCompSheafPullbackIso [u.Final] :
    constantSheaf J A ⋙ u.sheafPullback A J K ≅ constantSheaf K A :=
  NatIso.ofComponents (u.sheafPullbackConstantSheafIso A J K) fun f ↦ by
    simp only [comp_map, sheafPullbackConstantSheafIso_hom]
    exact sheafPullbackConstantSheafHom_naturality u A J K f

@[simp]
lemma constantSheafCompSheafPullbackIso_hom_app [u.Final] (X : A) :
    (u.constantSheafCompSheafPullbackIso A J K).hom.app X =
      u.sheafPullbackConstantSheafHom A J K X :=
  (rfl)

@[simp]
lemma constantSheafCompSheafPullbackIso_inv_app [u.Final] (X : A) :
    (u.constantSheafCompSheafPullbackIso A J K).inv.app X =
      (u.sheafPullbackConstantSheafIso A J K X).inv :=
  (rfl)

/-- The inverse comparison `X_K ⟶ u^* (X_J)`, restricted to the objects `u(U)`, is the unit of the
adjunction `u^* ⊣ u_*` on the constant sections: on sections over `u(U)` it sends the constant
section to the image of the constant section of `X_J` over `U`. -/
lemma whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv [u.Final] (X : A) :
    Functor.whiskerLeft u.op (toSheafify K ((Functor.const Dᵒᵖ).obj X) ≫
      (u.sheafPullbackConstantSheafIso A J K X).inv.hom) =
      toSheafify J ((Functor.const Cᵒᵖ).obj X) ≫
        ((u.sheafAdjunctionContinuous A J K).unit.app ((constantSheaf J A).obj X)).hom := by
  have := homEquiv_sheafPullbackConstantSheafHom_comp u A J K X
    (CategoryTheory.inv (u.sheafPullbackConstantSheafHom A J K X))
  rw [IsIso.hom_inv_id] at this
  simp only [Adjunction.homEquiv_apply, Functor.map_id, Adjunction.comp_unit_app] at this
  -- The identity left by `Functor.map_id` is on the sections of `u_* u^* X_J`, which `simp`
  -- does not match against `Category.comp_id` syntactically.
  exact ((Category.comp_id _).symm.trans this).symm

end

end CategoryTheory.Functor

namespace CategoryTheory
universe v u vA uA
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A : Type uA} [Category.{vA} A] [HasWeakSheafify J A]

/-- The constant-sheaf adjunction evaluates the sheafification hom at a terminal object. -/
lemma constantSheafAdj_homEquiv_apply {T : C} (hT : IsTerminal T) (M : A) (F : Sheaf J A)
    (f : (constantSheaf J A).obj M ⟶ F) :
    (constantSheafAdj J A hT).homEquiv M F f =
      ((sheafificationAdjunction J A).homEquiv ((Functor.const Cᵒᵖ).obj M) F f).app
        (Opposite.op T) := by
  rw [constantSheafAdj, Adjunction.comp_homEquiv]
  -- The constant-presheaf adjunction has identity unit; evaluation extracts this component.
  change 𝟙 M ≫ _ = _
  exact Category.id_comp _

/-- The unit of the constant-sheaf adjunction at `M` is the sheafification map of the constant
presheaf with value `M`, at the terminal object `T`. -/
lemma constantSheafAdj_unit_app {T : C} (hT : IsTerminal T) (M : A) :
    (constantSheafAdj J A hT).unit.app M =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (Opposite.op T) := by
  rw [← Adjunction.homEquiv_id, constantSheafAdj_homEquiv_apply]
  exact congrArg (NatTrans.app · _) (((sheafificationAdjunction J A).homEquiv_id _).trans
    (sheafificationAdjunction_unit_app J _))

/-- The constant-sheaf adjunction is compatible with a map of terminal objects. -/
lemma constantSheafAdj_homEquiv_comp_map {S T : C} (hS : IsTerminal S) (hT : IsTerminal T)
    (i : S ⟶ T) (M : A) (F : Sheaf J A) (f : (constantSheaf J A).obj M ⟶ F) :
    (constantSheafAdj J A hT).homEquiv M F f ≫ F.obj.map i.op =
      (constantSheafAdj J A hS).homEquiv M F f := by
  simp only [constantSheafAdj_homEquiv_apply]
  exact (((sheafificationAdjunction J A).homEquiv
    ((Functor.const Cᵒᵖ).obj M) F f).naturality i.op).symm.trans (Category.id_comp _)

end CategoryTheory

namespace CategoryTheory.Functor

open Opposite

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (u : C ⥤ D)
  {A : Type*} [Category* A] {J : GrothendieckTopology C} (K : GrothendieckTopology D)
  [u.IsContinuous J K] [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [HasWeakSheafify J A] [HasWeakSheafify K A] [u.Final]

/-- Under the adjunctions between constant sheaves and sections over a terminal object `T` of `C`
and over its image `u(T)`, assumed terminal in `D`, precomposing with the inverse comparison
`X_K ⟶ u^* (X_J)` of `sheafPullbackConstantSheafIso` corresponds to composing with the unit
`F ⟶ u_* u^* F` of `u^* ⊣ u_*` on sections over `T`. -/
lemma constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map {T : C}
    (hT : IsTerminal T) (huT : IsTerminal (u.obj T)) {X : A} {F : Sheaf J A}
    (a : (constantSheaf J A).obj X ⟶ F) :
    (constantSheafAdj K A huT).homEquiv _ _
        ((u.sheafPullbackConstantSheafIso A J K X).inv ≫ (u.sheafPullback A J K).map a) =
      (constantSheafAdj J A hT).homEquiv _ _ a ≫
        ((u.sheafAdjunctionContinuous A J K).unit.app F).hom.app (op T) := by
  rw [constantSheafAdj_homEquiv_apply, constantSheafAdj_homEquiv_apply]
  simp only [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  have hu := congr_app (congrArg (·.hom)
    ((u.sheafAdjunctionContinuous A J K).unit.naturality a)) (op T)
  have hs := congr_app (u.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv A J K X)
    (op T)
  simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, Functor.id_map,
    Functor.comp_map, Functor.sheafPushforwardContinuous_map_hom_app, whiskerLeft_app,
    Functor.op_obj] at hu hs
  simp only [NatTrans.comp_app, ObjectProperty.ι_map, sheafToPresheaf,
    ObjectProperty.FullSubcategory.comp_hom, reassoc_of% hs]
  rw [Category.assoc, hu]
  exact Category.assoc _ _ _

end CategoryTheory.Functor

namespace CategoryTheory.Sheaf

section

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B] (G : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B]
  [J.PreservesSheafification G]

/-- The sheafified composite with a functor `G` that preserves sheafification sends the constant
sheaf with value `X` to the constant sheaf with value `G X`. -/
noncomputable def constantSheafCompComposeAndSheafifyIso :
    constantSheaf J A ⋙ composeAndSheafify J G ≅ G ⋙ constantSheaf J B :=
  Functor.isoWhiskerLeft (Functor.const Cᵒᵖ) (presheafToSheafCompComposeAndSheafifyIso J G) ≪≫
    Functor.isoWhiskerRight (Functor.compConstIso Cᵒᵖ G).symm (presheafToSheaf J B)

/-- The component of `constantSheafCompComposeAndSheafifyIso` at `X` is the comparison
`presheafToSheafCompComposeAndSheafifyIso` at the constant presheaf with value `X`, followed by
the identification of the composite of that presheaf with `G` with the constant presheaf with
value `G X`. -/
@[simp, reassoc]
lemma constantSheafCompComposeAndSheafifyIso_hom_app (X : A) :
    (constantSheafCompComposeAndSheafifyIso J G).hom.app X =
      (presheafToSheafCompComposeAndSheafifyIso J G).hom.app ((Functor.const Cᵒᵖ).obj X) ≫
        (presheafToSheaf J B).map ((Functor.compConstIso Cᵒᵖ G).inv.app X) :=
  (rfl)

/-- The inverse component of `constantSheafCompComposeAndSheafifyIso` at `X`; see
`constantSheafCompComposeAndSheafifyIso_hom_app`. -/
@[simp, reassoc]
lemma constantSheafCompComposeAndSheafifyIso_inv_app (X : A) :
    (constantSheafCompComposeAndSheafifyIso J G).inv.app X =
      (presheafToSheaf J B).map ((Functor.compConstIso Cᵒᵖ G).hom.app X) ≫
        (presheafToSheafCompComposeAndSheafifyIso J G).inv.app ((Functor.const Cᵒᵖ).obj X) :=
  (rfl)

end

/-- Every sheaf in the image of `constantSheaf J D` is constant. -/
instance isConstant_constantSheaf_obj {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {D : Type*} [Category* D] [HasWeakSheafify J D] (X : D) :
    ((constantSheaf J D).obj X).IsConstant J :=
  Sheaf.isConstant_of_iso J (Iso.refl _)

section

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {D : Type*} [Category* D]
  [Preadditive D] [HasWeakSheafify J D]

/-- A constant sheaf whose sections over a terminal object `T` vanish is zero: by the adjunction
`constantSheafAdj`, endomorphisms of the constant sheaf on `N` are maps from `N` to its sections
over `T`. -/
theorem isZero_of_isConstant_of_isZero_obj {T : C} (hT : IsTerminal T) (F : Sheaf J D)
    [F.IsConstant J] (hF : IsZero (F.obj.obj (Opposite.op T))) : IsZero F := by
  obtain ⟨N, ⟨e⟩⟩ := F.mem_essImage_of_isConstant
  refine (IsZero.iff_id_eq_zero F).2 ?_
  have h := ((constantSheafAdj J D hT).homEquiv N F).injective
    (a₁ := e.hom ≫ 𝟙 F) (a₂ := e.hom ≫ 0) (hF.eq_of_tgt _ _)
  simpa using congr(e.inv ≫ $h)

/-- On a site with a terminal object `T`, the constant sheaf with value a zero object is zero: the
constant sheaf functor is left adjoint to sections over `T` (`constantSheafAdj`), so it preserves
zero objects. -/
theorem isZero_constantSheaf_obj {T : C} (hT : IsTerminal T) {Z : D} (hZ : IsZero Z) :
    IsZero ((constantSheaf J D).obj Z) :=
  haveI := (constantSheafAdj J D hT).isLeftAdjoint
  Functor.map_isZero _ hZ

end

end CategoryTheory.Sheaf
