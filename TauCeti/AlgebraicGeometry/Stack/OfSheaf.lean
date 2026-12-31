/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Discrete.Moduli

/-!
# The stack in setoids of an fppf sheaf

An fppf sheaf of sets `F` on schemes defines a stack in groupoids `StackInGroupoids.ofSheaf F`
(defined in `TauCeti.AlgebraicGeometry.Stack.StackInGroupoids`): its fibre over a scheme `T` is
the discrete groupoid on `F(T)`, with pullback given by the restriction maps of `F`. It is a stack
because `F` is a sheaf (`CategoryTheory.Pseudofunctor.isStack_ofPresheaf_iff`). This file
develops its API. This is how fppf sheaves, and in
particular algebraic spaces and schemes, are regarded as stacks in groupoids, so that 2-fibre
products and representability by algebraic spaces can be phrased inside the 2-category of stacks.

A morphism of fppf sheaves gives a morphism of the associated stacks
(`StackInGroupoids.ofSheafMap`). Since the fppf topology is subcanonical, every scheme `X`
defines the stack `StackInGroupoids.ofScheme X`, whose fibre over `T` is the discrete groupoid on
the set of morphisms `T ⟶ X`.

The 2-fibre product of stacks in setoids of fppf sheaves is the stack in setoids of their fibre
product (`StackInGroupoids.isPullback_iff_isEquivalence_lift_ofSheafMap_app`); in particular,
for schemes the 2-fibre product of represented stacks is represented by the fibre product of
schemes (`StackInGroupoids.isEquivalence_lift_ofSheafMap_yoneda_map_app`). Likewise the stack of
a product of schemes is the product of the stacks
(`StackInGroupoids.isEquivalence_prod'_ofSheafMap_yoneda_map_app`).

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf.objEquiv`: the objects of the fibre over
  `T` of the stack in setoids of an fppf sheaf `F` are the elements of `F(T)`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheafMap`: the morphism of stacks induced by a
  morphism of fppf sheaves, with `ofSheafMapId` and `ofSheafMapComp` comparing it with identities
  and composites, and `ofSheafMapCompWhiskerRightIso` for a composite followed by any further
  morphism.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.exists_ofSheafMap_eq`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheafMap_injective`: every morphism between stacks
  in setoids of fppf sheaves is induced by a unique morphism of sheaves.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.exists_ofSheaf_of_isThin`: a stack in groupoids with
  thin fibres and small sets of isomorphism classes is the stack in setoids of an fppf sheaf.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isIso_iff_isEquivalence_ofSheafMap_app`: a morphism
  of fppf sheaves is an isomorphism exactly when the morphism of stacks it induces has equivalence
  components.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.exists_ofSheafMap_yoneda_map_eq`: every morphism
  between represented stacks is induced by a morphism of schemes, unique by
  `ofSheafMap_yoneda_map_injective`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.ofScheme`: the stack represented by a scheme, with
  `ofScheme.objEquiv` identifying the objects of its fibre over `T` with the morphisms `T ⟶ X`.
  Its pseudofunctor is the discrete pseudofunctor of the presheaf represented by `X`
  (`ofScheme_toSchPseudofunctor`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheafMapCompIsoOfEq`: the invertible modification
  between composites of induced morphisms attached to a commutative square of fppf sheaves.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isPullback_iff_isEquivalence_lift_ofSheafMap_app`:
  a commutative square of fppf sheaves is a pullback exactly when the comparison from the stack
  of its corner to the 2-fibre product of stacks is an equivalence on every fibre.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isEquivalence_lift_ofSheafMap_yoneda_map_app`:
  for a pullback square of schemes, the stack represented by the corner is the 2-fibre product of
  the represented stacks.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.exists_scheme_twoFiberProduct`: the 2-fibre product of
  represented stacks over a represented stack is represented by a fibre product of schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isEquivalence_prod'_ofSheafMap_yoneda_map_app`: the
  projections of a product of schemes induce an equivalence from each fibre of the stack of the
  product to the product of the fibres.

## References

* [Stacks Project, Lemma 8.6.3](https://stacks.math.columbia.edu/tag/0432)
* [Stacks Project, Section 4.31](https://stacks.math.columbia.edu/tag/003O)
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- The objects of the fibre of the stack in setoids of `F` over `T` are the elements of
`F(T)`. -/
def ofSheaf.objEquiv (F : Sheaf Scheme.fppfTopology (Type u)) (T : Scheme.{u}) :
    (ofSheaf F).toSchPseudofunctor.obj (.mk (op T)) ≃ F.obj.obj (op T) :=
  Pseudofunctor.ofPresheaf.objEquiv (op T)

/-- The identification of the objects of the fibre with sections is the one for the underlying
presheaf. -/
lemma ofSheaf.objEquiv_def (F : Sheaf Scheme.fppfTopology (Type u)) (T : Scheme.{u}) :
    ofSheaf.objEquiv F T = Pseudofunctor.ofPresheaf.objEquiv (op T) := by
  unfold ofSheaf.objEquiv
  rfl

/-- Pulling back an object of the stack in setoids of `F` along `f` applies the restriction map
`F.map f.op`. -/
@[simp]
lemma ofSheaf.objEquiv_map_toFunctor_obj (F : Sheaf Scheme.fppfTopology (Type u))
    {T T' : Scheme.{u}} (f : T' ⟶ T) (M : (ofSheaf F).toSchPseudofunctor.obj (.mk (op T))) :
    ofSheaf.objEquiv F T' (((ofSheaf F).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj M) =
      F.obj.map f.op (ofSheaf.objEquiv F T M) :=
  Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj f.op.toLoc M

/-- The morphism of stacks in setoids induced by a morphism of fppf sheaves: on the fibre over
`T` it applies `α` at `T`. -/
def ofSheafMap {F G : Sheaf Scheme.fppfTopology (Type u)} (α : F ⟶ G) :
    (ofSheaf F).Hom (ofSheaf G) :=
  Pseudofunctor.ofPresheafMap α.hom

/-- The underlying strong transformation is the one induced by the presheaf morphism. -/
lemma ofSheafMap_def {F G : Sheaf Scheme.fppfTopology (Type u)} (α : F ⟶ G) :
    ofSheafMap α = Pseudofunctor.ofPresheafMap α.hom := by
  unfold ofSheafMap
  rfl

/-- The morphism of stacks induced by `α` applies `α` to the underlying elements. -/
@[simp]
lemma ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj {F G : Sheaf Scheme.fppfTopology (Type u)}
    (α : F ⟶ G) (T : Scheme.{u}) (M : (ofSheaf F).toSchPseudofunctor.obj (.mk (op T))) :
    ofSheaf.objEquiv G T (((ofSheafMap α).app (.mk (op T))).toFunctor.obj M) =
      α.hom.app (op T) (ofSheaf.objEquiv F T M) :=
  Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj α.hom M

/-- Over any `T`, the morphism of stacks induced by `α` sends the object of the section `x` to
that of `α.app T x`. Unlike `ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj`, this describes the
object itself, which lets lifts in the fibres of `ofSheaf` be built directly from sections. -/
lemma ofSheafMap_app_toFunctor_obj {F G : Sheaf Scheme.fppfTopology (Type u)} (α : F ⟶ G)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofSheaf F).toSchPseudofunctor.obj T) :
    ((ofSheafMap α).app T).toFunctor.obj x = ⟨⟨α.hom.app T.as x.down.as⟩⟩ :=
  (rfl)

/-- Every morphism between the stacks in setoids of fppf sheaves is induced by a morphism of
sheaves. -/
theorem exists_ofSheafMap_eq {F G : Sheaf Scheme.fppfTopology (Type u)}
    (η : (ofSheaf F).Hom (ofSheaf G)) : ∃ α : F ⟶ G, η = ofSheafMap α := by
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap η
  exact ⟨⟨α⟩, hα.trans (ofSheafMap_def _).symm⟩

open scoped Pseudofunctor.StrongTrans in
/-- **Stacks in setoids are sheaves.** A stack in groupoids over schemes whose fibres are thin, and
have `u`-small sets of isomorphism classes, is equivalent to the stack in setoids of an fppf
sheaf. -/
theorem exists_ofSheaf_of_isThin (X : StackInGroupoids.{u})
    [∀ a, Quiver.IsThin (X.toSchPseudofunctor.obj a)]
    [FunctorToTypes.Small.{u} X.toSchPseudofunctor.moduliFunctor] :
    ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
      (φ : (ofSheaf F).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      ∀ S, (φ.app S).toFunctor.IsEquivalence := by
  let ψ := Pseudofunctor.toModuliPresheaf.{u + 1} X.toSchPseudofunctor
  have hF := (Pseudofunctor.isStack_ofPresheaf_iff.{u + 1} _ Scheme.fppfTopology).1
    ((Pseudofunctor.isStack_iff_of_isEquivalence ψ fun _ ↦ inferInstance).1 X.isStack)
  let E := ψ.equivalenceOfIsEquivalence
  exact ⟨⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 hF⟩, E.inv, fun S ↦ E.isEquivalence_inv_app S⟩

open scoped Pseudofunctor.StrongTrans in
/-- The morphism of stacks induced by the identity of an fppf sheaf is isomorphic to the
identity. -/
def ofSheafMapId (F : Sheaf Scheme.fppfTopology (Type u)) :
    Iso (C := (ofSheaf F).toSchPseudofunctor ⟶ (ofSheaf F).toSchPseudofunctor)
      (ofSheafMap (𝟙 F)) (Pseudofunctor.StrongTrans.id _) :=
  Pseudofunctor.ofPresheafMapId F.obj

open scoped Pseudofunctor.StrongTrans in
/-- The morphism of stacks induced by a composite of morphisms of fppf sheaves is isomorphic to
the composite of the induced morphisms of stacks. -/
def ofSheafMapComp {F G H : Sheaf Scheme.fppfTopology (Type u)} (α : F ⟶ G) (β : G ⟶ H) :
    Iso (C := (ofSheaf F).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor)
      (ofSheafMap (α ≫ β)) ((ofSheafMap α).vcomp (ofSheafMap β)) :=
  Pseudofunctor.ofPresheafMapComp α.hom β.hom

section ofSheafMapCompWhiskerRightIso

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {F G H : Sheaf Scheme.fppfTopology.{u} (Type u)} {α : F ⟶ G} {β : G ⟶ H} {γ : F ⟶ H}
  (w : α ≫ β = γ) {Y : SchPseudofunctor.{u}} (z : (ofSheaf H).toSchPseudofunctor ⟶ Y)

/-- For morphisms of fppf sheaves with `α ≫ β = γ` and any morphism `z` from the stack of the target
of `β` to a pseudofunctor, the composite of `α`, `β` and `z` is isomorphic to that of `γ` and
`z`. -/
def ofSheafMapCompWhiskerRightIso :
    (ofSheafMap α : (ofSheaf F).toSchPseudofunctor ⟶ (ofSheaf G).toSchPseudofunctor) ≫
      (ofSheafMap β : (ofSheaf G).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor) ≫ z ≅
    (ofSheafMap γ : (ofSheaf F).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor) ≫ z :=
  -- `vcomp` is the composition `≫` of strong transformations by definition.
  (α_ _ _ _).symm ≪≫
    whiskerRightIso ((ofSheafMapComp α β).symm ≪≫ eqToIso (congrArg ofSheafMap w)) z

/-- The components of `ofSheafMapCompWhiskerRightIso w z` are the images under `z` of the morphisms
between the images of a section under `β ∘ α` and `γ`, which are unique since the fibres are
discrete. -/
lemma ofSheafMapCompWhiskerRightIso_hom_as_app_toNatTrans_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (ofSheaf F).toSchPseudofunctor.obj S)
    (m : ((ofSheafMap β).app S).toFunctor.obj (((ofSheafMap α).app S).toFunctor.obj x) ⟶
      ((ofSheafMap γ).app S).toFunctor.obj x) :
    ((ofSheafMapCompWhiskerRightIso w z).hom.as.app S).toNatTrans.app x =
      (z.app S).toFunctor.map m := by
  -- The associator has identity components, and whiskering with `z` applies `z` to the components.
  change 𝟙 _ ≫ (z.app S).toFunctor.map _ = _
  rw [Category.id_comp]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The inverse components of `ofSheafMapCompWhiskerRightIso w z`, described as for
`ofSheafMapCompWhiskerRightIso_hom_as_app_toNatTrans_app`. -/
lemma ofSheafMapCompWhiskerRightIso_inv_as_app_toNatTrans_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (ofSheaf F).toSchPseudofunctor.obj S)
    (m : ((ofSheafMap γ).app S).toFunctor.obj x ⟶
      ((ofSheafMap β).app S).toFunctor.obj (((ofSheafMap α).app S).toFunctor.obj x)) :
    ((ofSheafMapCompWhiskerRightIso w z).inv.as.app S).toNatTrans.app x =
      (z.app S).toFunctor.map m := by
  -- As for `ofSheafMapCompWhiskerRightIso_hom_as_app_toNatTrans_app`.
  change (z.app S).toFunctor.map _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact congrArg _ (Subsingleton.elim _ _)

end ofSheafMapCompWhiskerRightIso

/-- A morphism of fppf sheaves is an isomorphism exactly when the components of the morphism of
stacks in setoids it induces are equivalences: both say that the components of the morphism of
sheaves are bijections. -/
theorem isIso_iff_isEquivalence_ofSheafMap_app {F G : Sheaf Scheme.fppfTopology (Type u)}
    (β : F ⟶ G) : IsIso β ↔ ∀ S, ((ofSheafMap β).app S).toFunctor.IsEquivalence := by
  -- `(sheafToPresheaf _ _).map β` is `β.hom` by definition.
  rw [← isIso_iff_of_reflects_iso β (sheafToPresheaf _ _), ofSheafMap_def]
  exact Pseudofunctor.isIso_iff_isEquivalence_ofPresheafMap_app β.hom

/-- The morphism of stacks in setoids induced by an isomorphism of fppf sheaves has equivalence
components. -/
instance isEquivalence_ofSheafMap_app {F G : Sheaf Scheme.fppfTopology (Type u)} (β : F ⟶ G)
    [IsIso β] (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((ofSheafMap β).app S).toFunctor.IsEquivalence :=
  (isIso_iff_isEquivalence_ofSheafMap_app β).1 inferInstance S

/-- The stack represented by a scheme `X`: the stack in setoids of the fppf sheaf
`T ↦ (T ⟶ X)`, which is a sheaf because the fppf topology is subcanonical. -/
@[expose, simps! toSchPseudofunctor]
def ofScheme (X : Scheme.{u}) : StackInGroupoids.{u} :=
  ofSheaf (Scheme.fppfTopology.yoneda.obj X)

/-- The fibres of the stack represented by a scheme are discrete categories. -/
instance isDiscrete_ofScheme_obj (X : Scheme.{u}) (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsDiscrete ((ofScheme X).toSchPseudofunctor.obj S) :=
  isDiscrete_ofSheaf_obj _ S

/-- The objects of the fibre of the stack represented by `X` over `T` are the morphisms
`T ⟶ X`. -/
def ofScheme.objEquiv (X T : Scheme.{u}) :
    (ofScheme X).toSchPseudofunctor.obj (.mk (op T)) ≃ (T ⟶ X) :=
  ofSheaf.objEquiv _ T

/-- The morphism `T ⟶ X` of an object of the stack represented by `X` is its section of the sheaf
represented by `X`. The sections over `T` of this sheaf are by definition the morphisms `T ⟶ X`. -/
lemma ofScheme.objEquiv_def (X T : Scheme.{u}) :
    ofScheme.objEquiv X T = ofSheaf.objEquiv (Scheme.fppfTopology.yoneda.obj X) T :=
  (rfl)

/-- The section of the sheaf `h_X` given by the object of the stack of `X` attached to a morphism
`p : T ⟶ X` is `p`. It is not a `simp` lemma because `simp` rewrites the type of sections of `h_X`
on the left-hand side; use it with `rw`. -/
lemma ofSheaf.objEquiv_ofScheme_objEquiv_symm {X T : Scheme.{u}} (p : T ⟶ X) :
    ofSheaf.objEquiv (Scheme.fppfTopology.yoneda.obj X) T ((ofScheme.objEquiv X T).symm p) = p := by
  rw [ofScheme.objEquiv_def]
  exact Equiv.apply_symm_apply _ p

/-- `ofScheme.objEquiv` is the description of the fibres of the discrete pseudofunctor of the
presheaf represented by `X`. -/
lemma ofScheme.objEquiv_eq_ofPresheaf_objEquiv (X T : Scheme.{u}) :
    ofScheme.objEquiv X T =
      Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := CategoryTheory.yoneda.obj X) (op T) :=
  -- The two sides are about the same pseudofunctor by `ofScheme_toSchPseudofunctor`, which holds by
  -- definition: the presheaf underlying the sheaf `Scheme.fppfTopology.yoneda.obj X` is
  -- `yoneda.obj X` by definition of Mathlib's `GrothendieckTopology.yoneda`.
  (rfl)

/-- Pulling back an object `T ⟶ X` of the stack represented by `X` along `f` is composition with
`f`. -/
@[simp]
lemma ofScheme.objEquiv_map_toFunctor_obj (X : Scheme.{u}) {T T' : Scheme.{u}} (f : T' ⟶ T)
    (M : (ofScheme X).toSchPseudofunctor.obj (.mk (op T))) :
    ofScheme.objEquiv X T' (((ofScheme X).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj M) =
      f ≫ ofScheme.objEquiv X T M :=
  ofSheaf.objEquiv_map_toFunctor_obj _ f M

/-- The morphism of stacks induced by a morphism of schemes `f : X ⟶ Y` sends an object `T ⟶ X` to
its composition with `f`. -/
@[simp]
lemma ofScheme.objEquiv_ofSheafMap_yoneda_map_app_toFunctor_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (T : Scheme.{u}) (M : (ofScheme X).toSchPseudofunctor.obj (.mk (op T))) :
    ofScheme.objEquiv Y T
      (((ofSheafMap (Scheme.fppfTopology.yoneda.map f)).app (.mk (op T))).toFunctor.obj M) =
        ofScheme.objEquiv X T M ≫ f :=
  -- `ofScheme.objEquiv` is `ofSheaf.objEquiv` for the sheaf represented by the scheme, and the map
  -- of represented sheaves given by `f` is by definition composition with `f` on sections.
  ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj (Scheme.fppfTopology.yoneda.map f) T M

/-- A morphism of fppf sheaves is determined by the morphism of stacks in setoids it induces. -/
lemma ofSheafMap_injective {F G : Sheaf Scheme.fppfTopology (Type u)} :
    Function.Injective (ofSheafMap : (F ⟶ G) → (ofSheaf F).Hom (ofSheaf G)) := fun α β h ↦ by
  rw [ofSheafMap_def, ofSheafMap_def] at h
  exact Sheaf.hom_ext (Pseudofunctor.eq_of_ofPresheafMap_modification
    (h ▸ Pseudofunctor.StrongTrans.Modification.id _))

/-- A morphism of schemes is determined by the morphism of stacks it induces. -/
theorem ofSheafMap_yoneda_map_injective {W T : Scheme.{u}} :
    Function.Injective fun h : W ⟶ T ↦
      (ofSheafMap (Scheme.fppfTopology.yoneda.map h) : (ofScheme W).Hom (ofScheme T)) :=
  fun _ _ h ↦ Scheme.fppfTopology.yoneda.map_injective (ofSheafMap_injective h)

open scoped Pseudofunctor.StrongTrans in
/-- The morphism of stacks induced by a composite of morphisms of fppf sheaves. It is an equality,
not only the isomorphism `ofSheafMapComp`, because the fibres of the stack of a sheaf are
discrete. -/
theorem ofSheafMap_comp {F G H : Sheaf Scheme.fppfTopology (Type u)} (α : F ⟶ G) (β : G ⟶ H) :
    (show (ofSheaf F).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor from
      ofSheafMap (α ≫ β)) =
      (show (ofSheaf F).toSchPseudofunctor ⟶ (ofSheaf G).toSchPseudofunctor from ofSheafMap α) ≫
      (show (ofSheaf G).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor from ofSheafMap β) :=
  Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (ofSheafMapComp α β)

open scoped Pseudofunctor.StrongTrans in
/-- The morphism of stacks induced by a composite of morphisms of schemes, as an equality. -/
theorem ofSheafMap_yoneda_map_comp {W V T : Scheme.{u}} (a : W ⟶ V) (h : V ⟶ T) :
    (show (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor from
      ofSheafMap (Scheme.fppfTopology.yoneda.map (a ≫ h))) =
      (show (ofScheme W).toSchPseudofunctor ⟶ (ofScheme V).toSchPseudofunctor from
        ofSheafMap (Scheme.fppfTopology.yoneda.map a)) ≫
      (show (ofScheme V).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor from
        ofSheafMap (Scheme.fppfTopology.yoneda.map h)) := by
  rw [Functor.map_comp]
  exact ofSheafMap_comp _ _

/-- Every morphism between represented stacks is induced by a morphism of schemes. -/
theorem exists_ofSheafMap_yoneda_map_eq {T Y : Scheme.{u}}
    (y : (ofScheme T).Hom (ofScheme Y)) :
    ∃ t : T ⟶ Y, y = ofSheafMap (Scheme.fppfTopology.yoneda.map t) := by
  obtain ⟨α, rfl⟩ := exists_ofSheafMap_eq y
  obtain ⟨t, rfl⟩ := Scheme.fppfTopology.yoneda.map_surjective α
  exact ⟨t, rfl⟩

open scoped Pseudofunctor.StrongTrans in
/-- A commutative square `f ≫ α = g ≫ β` of fppf sheaves gives an invertible modification
between the composites of the induced morphisms of stacks. -/
def ofSheafMapCompIsoOfEq {P F G H : Sheaf Scheme.fppfTopology (Type u)} {f : P ⟶ F} {g : P ⟶ G}
    {α : F ⟶ H} {β : G ⟶ H} (w : f ≫ α = g ≫ β) :
    Iso (C := (ofSheaf P).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor)
      ((ofSheafMap f).vcomp (ofSheafMap α)) ((ofSheafMap g).vcomp (ofSheafMap β)) :=
  Pseudofunctor.ofPresheafMapCompIsoOfEq (Sheaf.hom_ext_iff.1 w)

open scoped Pseudofunctor.StrongTrans in
/-- The 2-fibre product of stacks in setoids of fppf sheaves is the stack in setoids of their
fibre product: a commutative square `f ≫ α = g ≫ β` of fppf sheaves, witnessed by an invertible
modification `e`, is a pullback exactly when the comparison from `ofSheaf P` to the 2-fibre
product of `ofSheafMap α` and `ofSheafMap β` is an equivalence on the fibre over every scheme. -/
theorem isPullback_iff_isEquivalence_lift_ofSheafMap_app
    {P F G H : Sheaf Scheme.fppfTopology (Type u)} {f : P ⟶ F} {g : P ⟶ G} {α : F ⟶ H}
    {β : G ⟶ H} (e : Iso (C := (ofSheaf P).toSchPseudofunctor ⟶ (ofSheaf H).toSchPseudofunctor)
      ((ofSheafMap f).vcomp (ofSheafMap α)) ((ofSheafMap g).vcomp (ofSheafMap β))) :
    IsPullback f g α β ↔ ∀ T : Scheme.{u},
      ((Stack.twoFiberProduct.lift.{u + 1, u} (ofSheafMap α) (ofSheafMap β) (ofSheafMap f)
        (ofSheafMap g) e).app (.mk (op T))).toFunctor.IsEquivalence := by
  refine ⟨fun h T ↦ ?_, fun h ↦ ?_⟩
  · exact (Stack.twoFiberProduct.isPullback_iff_isEquivalence_lift_ofPresheafMap_app e).1
      (h.map (sheafToPresheaf _ _)) _
  · exact ((Stack.twoFiberProduct.isPullback_iff_isEquivalence_lift_ofPresheafMap_app e).2
      fun X ↦ h X.as.unop).of_map_of_faithful (sheafToPresheaf _ _)

open scoped Pseudofunctor.StrongTrans in
/-- For a pullback square of schemes, the 2-fibre product of the represented stacks is the
stack represented by the fibre product: the comparison from `ofScheme P` to the 2-fibre product
of the induced morphisms of represented stacks is an equivalence on the fibre over every
scheme. -/
theorem isEquivalence_lift_ofSheafMap_yoneda_map_app {P X Y Z : Scheme.{u}} {f : P ⟶ X}
    {g : P ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z} (H : IsPullback f g h i)
    (e : Iso (C := (ofScheme P).toSchPseudofunctor ⟶ (ofScheme Z).toSchPseudofunctor)
      ((ofSheafMap (Scheme.fppfTopology.yoneda.map f)).vcomp
        (ofSheafMap (Scheme.fppfTopology.yoneda.map h)))
      ((ofSheafMap (Scheme.fppfTopology.yoneda.map g)).vcomp
        (ofSheafMap (Scheme.fppfTopology.yoneda.map i))))
    (T : Scheme.{u}) :
    ((Stack.twoFiberProduct.lift.{u + 1, u} (ofSheafMap (Scheme.fppfTopology.yoneda.map h))
      (ofSheafMap (Scheme.fppfTopology.yoneda.map i))
      (ofSheafMap (Scheme.fppfTopology.yoneda.map f))
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g)) e).app
        (.mk (op T))).toFunctor.IsEquivalence :=
  (isPullback_iff_isEquivalence_lift_ofSheafMap_app e).1 (H.map Scheme.fppfTopology.yoneda) T

open scoped Pseudofunctor.StrongTrans in
/-- The 2-fibre product of the stacks of two schemes over a third is the stack of a fibre product of
schemes. -/
theorem exists_scheme_twoFiberProduct {W T B : Scheme.{u}}
    {η : (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor} {h : W ⟶ T}
    (hη : η = ofSheafMap (Scheme.fppfTopology.yoneda.map h)) (g : B ⟶ T) :
    ∃ (W' : Scheme.{u}) (a : W' ⟶ W) (h' : W' ⟶ B)
      (L : (ofScheme W').toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} η
        (show (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor from
          ofSheafMap (Scheme.fppfTopology.yoneda.map g))),
      IsPullback a h' h g ∧ (∀ S, (L.app S).toFunctor.IsEquivalence) ∧
        L ≫ Stack.twoFiberProduct.fst.{u + 1, u} _ _ =
            ofSheafMap (Scheme.fppfTopology.yoneda.map a) ∧
          L ≫ Stack.twoFiberProduct.snd.{u + 1, u} _ _ =
            ofSheafMap (Scheme.fppfTopology.yoneda.map h') := by
  subst hη
  have H := IsPullback.of_hasPullback h g
  refine ⟨_, _, _, Stack.twoFiberProduct.lift.{u + 1, u} _ _ _ _
    (ofSheafMapCompIsoOfEq (H.map Scheme.fppfTopology.yoneda).w), H,
    fun S ↦ isEquivalence_lift_ofSheafMap_yoneda_map_app H _ S.as.unop, ?_, ?_⟩
  · exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _)
  · exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _)

open Limits in
/-- **The stack of a product of schemes is the product of the stacks.** On the fibre over every
scheme `U`, the morphisms of stacks induced by the projections of `T × T'` form an equivalence
from the morphisms `U ⟶ T × T'` to the pairs of morphisms `U ⟶ T` and `U ⟶ T'`. -/
instance isEquivalence_prod'_ofSheafMap_yoneda_map_app (T T' : Scheme.{u})
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (((ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.fst : T ⨯ T' ⟶ T))).app S).toFunctor.prod'
      ((ofSheafMap (Scheme.fppfTopology.yoneda.map
        (prod.snd : T ⨯ T' ⟶ T'))).app S).toFunctor).IsEquivalence := by
  obtain ⟨⟨U⟩⟩ := S
  -- An object of a fibre of the stack of a scheme is the morphism it corresponds to, and the
  -- projections compose it with the projections of the product.
  have hfst := ofScheme.objEquiv_ofSheafMap_yoneda_map_app_toFunctor_obj
    (prod.fst : T ⨯ T' ⟶ T) U
  have hsnd := ofScheme.objEquiv_ofSheafMap_yoneda_map_app_toFunctor_obj
    (prod.snd : T ⨯ T' ⟶ T') U
  exact
    { faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
      full := ⟨fun {M N} φ ↦ by
        have h : M = N := (ofScheme.objEquiv _ U).injective <| prod.hom_ext
          ((hfst M).symm.trans ((congrArg _ (IsDiscrete.eq_of_hom φ.1)).trans (hfst N)))
          ((hsnd M).symm.trans ((congrArg _ (IsDiscrete.eq_of_hom φ.2)).trans (hsnd N)))
        exact ⟨eqToHom h, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩
      essSurj := ⟨fun ⟨x, y⟩ ↦ by
        let M := (ofScheme.objEquiv (T ⨯ T') U).symm
          (prod.lift (ofScheme.objEquiv _ U x) (ofScheme.objEquiv _ U y))
        refine ⟨M, ⟨Iso.prod (eqToIso ((ofScheme.objEquiv _ U).injective ?_))
          (eqToIso ((ofScheme.objEquiv _ U).injective ?_))⟩⟩
        · exact (hfst M).trans (by simp [M])
        · exact (hsnd M).trans (by simp [M])⟩ }

end TauCeti.AlgebraicGeometry.StackInGroupoids
