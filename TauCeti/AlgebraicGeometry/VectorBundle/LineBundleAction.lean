/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality.Modules
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom
import TauCeti.CategoryTheory.Category.Basic

/-!
# Line bundles act on vector bundles by tensoring

Tensoring with line bundles is an action of the monoidal category `InvertibleSheaf X` on the
category of finite locally free sheaves on a scheme `X`, in the sense of
`CategoryTheory.MonoidalCategory.MonoidalLeftAction`: `L ⊙ₗ E` is `L ⊗ E`. It preserves the rank, so
that line bundles also act on the vector bundles `FixedRank X r` of rank `r`.

## Main declarations

* The instances `MonoidalLeftAction (InvertibleSheaf X) X.Modules`,
  `MonoidalLeftAction (InvertibleSheaf X) (FiniteLocallyFreeSheaf X)` and
  `(isConstantRank X r).IsStableUnderLeftAction (InvertibleSheaf X)`. The stability of
  `isConstantRank X r` provides the action on `FixedRank X r`.
* `FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso`: the action commutes with pullback,
  compatibly with tensor products and the unit
  (`FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_tensor`,
  `FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_unit`).
* `FiniteLocallyFreeSheaf.FixedRank.actionObjIsoTwist`: `L ⊙ₗ E` is the twist `E.twist L`. The
  change of the degree is computed in `TauCeti/AlgebraicGeometry/VectorBundle/Degree.lean`
  (`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_actionObj`).
* `InvertibleSheaf.tensorPullbackIsoOfEq`: for a morphism `g : P ⟶ Q` over `X`, the tensor product
  of an isomorphism `g^* A ≅ B` with a line bundle on `X`.
* `InvertibleSheaf.pullbackFiniteLocallyFreeLeftLinear`: for such a `g`, pullback of finite locally
  free sheaves along `g` is left-linear for the action of line bundles on `X`.
* `InvertibleSheaf.pullbackTensorModulesIsoOfEq`: for such a `g`, the isomorphism
  `g^*(L_Q ⊗ M) ≅ L_P ⊗ g^* M` for an `𝒪_Q`-module `M`;
* `InvertibleSheaf.pullbackModulesLeftLinear`: with these isomorphisms, pullback of modules along
  `g` is left-linear for the action of line bundles on `X`;
* `InvertibleSheaf.pullbackTensorIsoOfCommSq`: for a commutative square `g ≫ q = q' ≫ v`, the
  isomorphism `g^* (q^* L ⊗ A) ≅ q'^* v^* L ⊗ g^* A`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}}

namespace InvertibleSheaf

/-- Line bundles act on modules by tensoring: `L ⊙ₗ M = L ⊗ M`. -/
-- This is `(SheafOfModules.isInvertible X).restrictMonoidalLeftAction X.Modules`, with the
-- structure isomorphisms given directly by those of the tensor product. For the restricted action
-- the general `simp` lemmas would rewrite `L ⊙ₗ M` and these isomorphisms in terms of endofunctors
-- of `X.Modules`, instead of tensor products.
instance modulesAction : MonoidalLeftAction (InvertibleSheaf X) X.Modules where
  actionObj L M := L.obj ⊗ M
  actionHomLeft u M := u.hom ▷ M
  actionHomRight L _ _ φ := L.obj ◁ φ
  actionHom u φ := u.hom ⊗ₘ φ
  actionAssocIso L L' M := α_ L.obj L'.obj M
  actionUnitIso M := λ_ M
  actionHom_def _ _ := tensorHom_def _ _

/-- A line bundle `L` acts on a module `M` by `L ⊗ M`. -/
@[simp]
theorem actionObj_modules (L : InvertibleSheaf X) (M : X.Modules) : L ⊙ₗ M = L.obj ⊗ M :=
  (rfl)

/-- A morphism of line bundles acts on a module by tensoring on the left. -/
@[simp]
theorem actionHomLeft_modules {L L' : InvertibleSheaf X} (u : L ⟶ L') (M : X.Modules) :
    u ⊵ₗ M = u.hom ▷ M :=
  (rfl)

/-- A line bundle acts on a morphism of modules by tensoring. -/
@[simp]
theorem actionHomRight_modules (L : InvertibleSheaf X) {M N : X.Modules} (φ : M ⟶ N) :
    L ⊴ₗ φ = L.obj ◁ φ :=
  (rfl)

/-- The action of a morphism of line bundles on a morphism of modules is their tensor product. -/
@[simp]
theorem actionHom_modules {L L' : InvertibleSheaf X} (u : L ⟶ L') {M N : X.Modules} (φ : M ⟶ N) :
    u ⊙ₗₘ φ = u.hom ⊗ₘ φ :=
  (rfl)

/-- The associativity isomorphism of the action on modules is the associator of the tensor
product. -/
@[simp]
theorem actionAssocIso_modules (L L' : InvertibleSheaf X) (M : X.Modules) :
    αₗ L L' M = α_ L.obj L'.obj M :=
  (rfl)

/-- The unit isomorphism of the action on modules is the left unitor of the tensor product. -/
@[simp]
theorem actionUnitIso_modules (M : X.Modules) : λₗ[InvertibleSheaf X] M = λ_ M :=
  (rfl)

end InvertibleSheaf

namespace FiniteLocallyFreeSheaf

/-- Line bundles act on finite locally free sheaves by tensoring: `L ⊙ₗ E = L ⊗ E`. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (FiniteLocallyFreeSheaf X) :=
  (InvertibleSheaf.toFiniteLocallyFree X).restrictMonoidalLeftAction _

/-- A line bundle `L` acts on a finite locally free sheaf `E` by `L ⊗ E`. -/
theorem actionObj_eq (L : InvertibleSheaf X) (E : FiniteLocallyFreeSheaf X) :
    L ⊙ₗ E = (InvertibleSheaf.toFiniteLocallyFree X).obj L ⊗ E :=
  (rfl)

/-- A morphism of line bundles acts on a finite locally free sheaf by tensoring on the left. -/
theorem actionHomLeft_eq {L M : InvertibleSheaf X} (f : L ⟶ M) (E : FiniteLocallyFreeSheaf X) :
    f ⊵ₗ E = (InvertibleSheaf.toFiniteLocallyFree X).map f ▷ E :=
  (rfl)

/-- A line bundle acts on a morphism of finite locally free sheaves by tensoring. -/
theorem actionHomRight_eq (L : InvertibleSheaf X) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    L ⊴ₗ φ = (InvertibleSheaf.toFiniteLocallyFree X).obj L ◁ φ :=
  (rfl)

/-- The associativity isomorphism of the action is the associator of the tensor product. -/
theorem actionAssocIso_eq (L M : InvertibleSheaf X) (E : FiniteLocallyFreeSheaf X) :
    αₗ L M E = α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) E := by
  refine Iso.ext ((Functor.restrictMonoidalLeftAction_actionAssocIso_hom
    (InvertibleSheaf.toFiniteLocallyFree X) L M E).trans ?_)
  rw [InvertibleSheaf.toFiniteLocallyFree_δ, id_actionHomLeft]
  -- The associator of the tensor product acting on itself is `α_`, by definition.
  exact Category.id_comp _

/-- The unit isomorphism of the action is the left unitor of the tensor product. -/
theorem actionUnitIso_eq (E : FiniteLocallyFreeSheaf X) : λₗ[InvertibleSheaf X] E = λ_ E := by
  refine Iso.ext ((Functor.restrictMonoidalLeftAction_actionUnitIso_hom
    (InvertibleSheaf.toFiniteLocallyFree X) E).trans ?_)
  rw [InvertibleSheaf.toFiniteLocallyFree_η, id_actionHomLeft]
  -- The unitor of the tensor product acting on itself is `λ_`, by definition.
  exact Category.id_comp _

/-- The pullback of `L ⊗ E` is the tensor product of the pullbacks, for a line bundle `L` and a
finite locally free sheaf `E`. On the right the pullback of `L` is taken as a line bundle. -/
def pullbackLineBundleTensorIso (f : X ⟶ Y) (L : InvertibleSheaf Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullback f).obj ((InvertibleSheaf.toFiniteLocallyFree Y).obj L ⊗ E) ≅
      (InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L) ⊗
        (pullback f).obj E :=
  Functor.tensorObjIso (pullback f) (𝟭 _)
    ((InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso f).app L) (Iso.refl ((pullback f).obj E))

/-- The comparison `pullbackLineBundleTensorIso` is the tensor comparison of `f^*`, followed by the
identification of the two pullbacks of `L`. -/
theorem pullbackLineBundleTensorIso_hom (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (E : FiniteLocallyFreeSheaf Y) : (pullbackLineBundleTensorIso f L E).hom =
      δ (pullback f) ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) E ≫
        (InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L).hom ▷ (pullback f).obj E := by
  rw [pullbackLineBundleTensorIso, Functor.tensorObjIso_hom, Functor.tensorObjHom_id_right,
    Iso.app_hom, Iso.refl_hom, tensorHom_id,
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_hom_app]

/-- The inverse of `pullbackLineBundleTensorIso` in terms of the tensor comparison of `f^*`. -/
theorem pullbackLineBundleTensorIso_inv (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (E : FiniteLocallyFreeSheaf Y) : (pullbackLineBundleTensorIso f L E).inv =
      (InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L).inv ▷ (pullback f).obj E ≫
        μ (pullback f) ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) E := by
  rw [pullbackLineBundleTensorIso, Functor.tensorObjIso_inv, Functor.tensorObjHom_id_left,
    Iso.app_inv, Iso.refl_inv, tensorHom_id,
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_inv_app]

/-- The comparison `pullbackLineBundleTensorIso` is natural in the vector bundle. -/
@[reassoc]
theorem pullbackLineBundleTensorIso_hom_naturality_right (f : X ⟶ Y) (L : InvertibleSheaf Y)
    {E F : FiniteLocallyFreeSheaf Y} (φ : E ⟶ F) :
    (pullback f).map ((InvertibleSheaf.toFiniteLocallyFree Y).obj L ◁ φ) ≫
        (pullbackLineBundleTensorIso f L F).hom =
      (pullbackLineBundleTensorIso f L E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L) ◁
          (pullback f).map φ := by
  rw [pullbackLineBundleTensorIso_hom, pullbackLineBundleTensorIso_hom, Category.assoc,
    ← δ_natural_right_assoc, whisker_exchange]

/-- The comparison `pullbackLineBundleTensorIso` is natural in the line bundle. -/
@[reassoc]
theorem pullbackLineBundleTensorIso_hom_naturality_left (f : X ⟶ Y) {L M : InvertibleSheaf Y}
    (u : L ⟶ M) (E : FiniteLocallyFreeSheaf Y) :
    (pullback f).map ((InvertibleSheaf.toFiniteLocallyFree Y).map u ▷ E) ≫
        (pullbackLineBundleTensorIso f M E).hom =
      (pullbackLineBundleTensorIso f L E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).map ((InvertibleSheaf.pullback f).map u) ▷
          (pullback f).obj E := by
  rw [pullbackLineBundleTensorIso_hom, pullbackLineBundleTensorIso_hom, Category.assoc,
    ← δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    InvertibleSheaf.pullbackToFiniteLocallyFreeIso_naturality]

/-- The comparison `pullbackLineBundleTensorIso` for `L ⊗ M` is the one for `L` at `M ⊗ E`, followed
by the one for `M` tensored with `f^* L`, up to the associators and the tensor comparison of the
pullback of line bundles. -/
theorem pullbackLineBundleTensorIso_tensor (f : X ⟶ Y) (L M : InvertibleSheaf Y)
    (E : FiniteLocallyFreeSheaf Y) :
    (pullbackLineBundleTensorIso f (L ⊗ M) E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).map (δ (InvertibleSheaf.pullback f) L M) ▷
          (pullback f).obj E ≫
        (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L))
          ((InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj M))
          ((pullback f).obj E)).hom =
      (pullback f).map (α_ ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)
          ((InvertibleSheaf.toFiniteLocallyFree Y).obj M) E).hom ≫
        (pullbackLineBundleTensorIso f L _).hom ≫
          (InvertibleSheaf.toFiniteLocallyFree X).obj ((InvertibleSheaf.pullback f).obj L) ◁
            (pullbackLineBundleTensorIso f M E).hom := by
  have h := Functor.tensorObjHom_id_app_tensor
    (InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso f).hom (𝟙 ((pullback f).obj E)) L M
  rw [InvertibleSheaf.toFiniteLocallyFree_δ, id_whiskerRight, Category.id_comp, comp_δ,
    InvertibleSheaf.toFiniteLocallyFree_δ, Category.comp_id] at h
  simp only [Functor.tensorObjHom_id_right, tensorHom_id, tensorHom_def _ (_ ≫ _),
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_hom_app] at h
  rw [pullbackLineBundleTensorIso_hom, pullbackLineBundleTensorIso_hom,
    pullbackLineBundleTensorIso_hom, Category.assoc (δ _ _ _) _ (_ ◁ _)]
  -- In `h` the values of the composite `InvertibleSheaf.pullback f ⋙ toFiniteLocallyFree X` are not
  -- unfolded; they agree with those in the goal by definition (`Functor.comp_obj`).
  exact h

/-- The comparison `pullbackLineBundleTensorIso` for the trivial line bundle is the identity, up to
the left unitors and the unit comparison of the pullback of line bundles. -/
theorem pullbackLineBundleTensorIso_unit (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackLineBundleTensorIso f (𝟙_ (InvertibleSheaf Y)) E).hom ≫
        (InvertibleSheaf.toFiniteLocallyFree X).map (η (InvertibleSheaf.pullback f)) ▷
          (pullback f).obj E ≫ (λ_ ((pullback f).obj E)).hom =
      (pullback f).map (λ_ E).hom := by
  have h := Functor.tensorObjHom_id_app_unit
    (InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso f).hom (𝟙 ((pullback f).obj E))
  rw [InvertibleSheaf.toFiniteLocallyFree_η, id_whiskerRight, Category.id_comp, comp_η,
    InvertibleSheaf.toFiniteLocallyFree_η, Category.comp_id, Category.comp_id,
    Functor.tensorObjHom_id_right, tensorHom_id,
    InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso_hom_app] at h
  rw [pullbackLineBundleTensorIso_hom]
  -- In `h` the values of the composite `InvertibleSheaf.pullback f ⋙ toFiniteLocallyFree X` are not
  -- unfolded; they agree with those in the goal by definition (`Functor.comp_obj`).
  exact h

/-- The inclusion of finite locally free sheaves into modules is left-linear for the action of line
bundles, with identity lineators. -/
-- The module underlying `L ⊗ E` is the tensor product of the underlying modules, by definition, so
-- that naturality is `φ ≫ 𝟙 = 𝟙 ≫ φ` and the coherence axioms compare a morphism with itself.
instance leftLinearι :
    (Scheme.Modules.isFiniteLocallyFree X).ι.LeftLinear (InvertibleSheaf X) where
  μₗ L E := 𝟙 (L.obj ⊗ E.obj)
  δₗ L E := 𝟙 (L.obj ⊗ E.obj)
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _
  μₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity L M E := by
    rw [actionAssocIso_eq, InvertibleSheaf.actionAssocIso_modules]
    exact Category.comp_eq_comp_comp_of_eq_id rfl (whiskerLeft_id L.obj (M.obj ⊗ E.obj)) rfl rfl
  μₗ_unitality E := by
    rw [actionUnitIso_eq, InvertibleSheaf.actionUnitIso_modules]
    exact (Category.id_comp _).symm
  δₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity L M E := by
    rw [actionAssocIso_eq, InvertibleSheaf.actionAssocIso_modules]
    exact Category.comp_eq_comp_comp_of_eq_id rfl rfl (whiskerLeft_id L.obj (M.obj ⊗ E.obj)) rfl
  δₗ_unitality_inv E := by
    rw [actionUnitIso_eq, InvertibleSheaf.actionUnitIso_modules]
    exact (Category.comp_id _).symm

/-- The lineator `μₗ` of the inclusion into modules is the identity. -/
@[simp]
theorem ι_μₗ (L : InvertibleSheaf X) (E : FiniteLocallyFreeSheaf X) :
    Functor.LaxLeftLinear.μₗ (Scheme.Modules.isFiniteLocallyFree X).ι L E = 𝟙 (L.obj ⊗ E.obj) :=
  (rfl)

/-- The lineator `δₗ` of the inclusion into modules is the identity. -/
@[simp]
theorem ι_δₗ (L : InvertibleSheaf X) (E : FiniteLocallyFreeSheaf X) :
    Functor.OplaxLeftLinear.δₗ (Scheme.Modules.isFiniteLocallyFree X).ι L E = 𝟙 (L.obj ⊗ E.obj) :=
  (rfl)

/-- Tensoring with a line bundle does not change the rank. -/
instance (r : ℕ) : (isConstantRank X r).IsStableUnderLeftAction (InvertibleSheaf X) where
  prop_actionObj L E hE := (isConstantRank_iff _ r).2 fun x ↦ by
    rw [actionObj_eq, rank_tensor_apply, InvertibleSheaf.rank_toFiniteLocallyFree_apply,
      (isConstantRank_iff _ r).1 hE x, one_mul]

namespace FixedRank

variable {r : ℕ}

/-! The following lemmas are for rewriting. They are not `simp` lemmas, because the general `simp`
lemmas for restricted actions and for full subcategories already apply to their left-hand sides, and
continue to the underlying modules. -/

/-- The finite locally free sheaf underlying `L ⊙ₗ E` is `L ⊗ E`. -/
theorem actionObj_obj (L : InvertibleSheaf X) (E : FixedRank X r) :
    (L ⊙ₗ E).obj = (InvertibleSheaf.toFiniteLocallyFree X).obj L ⊗ E.obj :=
  (rfl)

/-- A morphism of line bundles acts by tensoring on the left. -/
theorem actionHomLeft_hom {L M : InvertibleSheaf X} (f : L ⟶ M) (E : FixedRank X r) :
    (f ⊵ₗ E).hom = (InvertibleSheaf.toFiniteLocallyFree X).map f ▷ E.obj :=
  (rfl)

/-- A line bundle acts on a morphism of vector bundles by tensoring. -/
theorem actionHomRight_hom (L : InvertibleSheaf X) {E F : FixedRank X r} (φ : E ⟶ F) :
    (L ⊴ₗ φ).hom = (InvertibleSheaf.toFiniteLocallyFree X).obj L ◁ φ.hom :=
  (rfl)

/-- The associativity isomorphism of the action is the associator of the tensor product. -/
theorem actionAssocIso_hom_hom (L M : InvertibleSheaf X) (E : FixedRank X r) :
    (αₗ L M E).hom.hom = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) E.obj).hom := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionAssocIso,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, actionAssocIso_eq]

/-- The inverse of the associativity isomorphism of the action is the inverse associator. -/
theorem actionAssocIso_inv_hom (L M : InvertibleSheaf X) (E : FixedRank X r) :
    (αₗ L M E).inv.hom = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) E.obj).inv := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionAssocIso,
    ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, actionAssocIso_eq]

/-- The unit isomorphism of the action is the left unitor of the tensor product. -/
theorem actionUnitIso_hom_hom (E : FixedRank X r) :
    (λₗ[InvertibleSheaf X] E).hom.hom = (λ_ E.obj).hom := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionUnitIso,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, actionUnitIso_eq]

/-- The inverse of the unit isomorphism of the action is the inverse left unitor. -/
theorem actionUnitIso_inv_hom (E : FixedRank X r) :
    (λₗ[InvertibleSheaf X] E).inv.hom = (λ_ E.obj).inv := by
  rw [ObjectProperty.fullSubcategoryMonoidalLeftActionStruct_actionUnitIso,
    ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, actionUnitIso_eq]

/-- Acting by `L` is the twist by `L`: the braiding `L ⊗ E ≅ E ⊗ L`. -/
def actionObjIsoTwist (L : InvertibleSheaf X) (E : FixedRank X r) : L ⊙ₗ E ≅ E.twist L :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (β_ L.obj E.obj.obj ≪≫ eqToIso (twist_obj_obj E L).symm))

/-- The isomorphism `actionObjIsoTwist` is the braiding of the tensor product of modules. -/
@[simp]
theorem actionObjIsoTwist_hom_hom_hom (L : InvertibleSheaf X) (E : FixedRank X r) :
    (actionObjIsoTwist L E).hom.hom.hom =
      (β_ L.obj E.obj.obj).hom ≫ eqToHom (twist_obj_obj E L).symm :=
  (rfl)

/-- The inverse of `actionObjIsoTwist` is the inverse braiding of the tensor product of modules. -/
@[simp]
theorem actionObjIsoTwist_inv_hom_hom (L : InvertibleSheaf X) (E : FixedRank X r) :
    (actionObjIsoTwist L E).inv.hom.hom =
      eqToHom (twist_obj_obj E L) ≫ (β_ L.obj E.obj.obj).inv :=
  (rfl)

end FixedRank

end FiniteLocallyFreeSheaf

namespace InvertibleSheaf

/-! For a line bundle `L` on `X` and schemes `p : P ⟶ X` and `q : Q ⟶ X`, let `L_P` and `L_Q` be the
pullbacks `p^* L` and `q^* L`, as finite locally free sheaves (`pullbackToFiniteLocallyFree`). -/

variable {P Q : Scheme.{u}} {p : P ⟶ X} {q : Q ⟶ X} {g : P ⟶ Q} (w : g ≫ q = p)
variable {A A' : FiniteLocallyFreeSheaf Q} {B B' : FiniteLocallyFreeSheaf P}

/-- Tensor an isomorphism `φ : g^* A ≅ B`, for a morphism `g : P ⟶ Q` over `X`, with a line
bundle `L` on `X`: since `g^* L_Q ≅ L_P`, this is an isomorphism `g^* (L_Q ⊗ A) ≅ L_P ⊗ B`. -/
def tensorPullbackIsoOfEq (L : InvertibleSheaf X)
    (φ : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ B) :
    (FiniteLocallyFreeSheaf.pullback g).obj ((pullbackToFiniteLocallyFree q).obj L ⊗ A) ≅
      (pullbackToFiniteLocallyFree p).obj L ⊗ B :=
  Functor.tensorObjIso (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
    ((pullbackToFiniteLocallyFreeCompIsoOfEq w).app L) φ

variable (φ : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ B)
  (ψ : (FiniteLocallyFreeSheaf.pullback g).obj A' ≅ B')

/-- The isomorphism `tensorPullbackIsoOfEq w L φ` is the tensor product of `g^* L_Q ≅ L_P` with `φ`,
in the sense of `Functor.tensorObjHom`. By `Functor.tensorObjHom_id_right` it is the tensor
comparison of `g^*`, followed by the tensor product of the two morphisms. -/
-- Not a `simp` lemma, and neither is the next one: the naturality, tensor and unit lemmas below are
-- stated for `tensorPullbackIsoOfEq`.
theorem tensorPullbackIsoOfEq_hom (L : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w L φ).hom = Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g)
      (𝟭 _) ((pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app L) φ.hom := by
  rw [tensorPullbackIsoOfEq, Functor.tensorObjIso_hom, Iso.app_hom]

/-- The inverse of `tensorPullbackIsoOfEq w L φ` is the tensor product of the inverses. By
`Functor.tensorObjHom_id_left` it is their tensor product, followed by the tensor comparison of
`g^*`. -/
theorem tensorPullbackIsoOfEq_inv (L : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w L φ).inv = Functor.tensorObjHom (𝟭 _)
      (FiniteLocallyFreeSheaf.pullback g)
        ((pullbackToFiniteLocallyFreeCompIsoOfEq w).inv.app L) φ.inv := by
  rw [tensorPullbackIsoOfEq, Functor.tensorObjIso_inv, Iso.app_inv]

/-- The isomorphism `tensorPullbackIsoOfEq` is natural in the line bundle. -/
@[reassoc]
theorem tensorPullbackIsoOfEq_hom_naturality_left {L M : InvertibleSheaf X} (u : L ⟶ M) :
    (tensorPullbackIsoOfEq w L φ).hom ≫ (pullbackToFiniteLocallyFree p).map u ▷ B =
      (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).map u ▷ A) ≫
        (tensorPullbackIsoOfEq w M φ).hom := by
  simp only [tensorPullbackIsoOfEq_hom]
  -- The lemma has `(𝟭 _).map` around the right-hand factor, which is the identity by definition.
  exact Functor.tensorObjHom_app_comp_map_whiskerRight (G := 𝟭 _)
    (K := pullbackToFiniteLocallyFree p) (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom u φ.hom

/-- The isomorphism `tensorPullbackIsoOfEq` is natural in `φ`. -/
@[reassoc]
theorem tensorPullbackIsoOfEq_hom_naturality_right (L : InvertibleSheaf X) (a : A ⟶ A')
    (b : B ⟶ B') (h : φ.hom ≫ b = (FiniteLocallyFreeSheaf.pullback g).map a ≫ ψ.hom) :
    (tensorPullbackIsoOfEq w L φ).hom ≫ (pullbackToFiniteLocallyFree p).obj L ◁ b =
      (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).obj L ◁ a) ≫
        (tensorPullbackIsoOfEq w L ψ).hom := by
  simp only [tensorPullbackIsoOfEq_hom]
  -- The lemma has `(𝟭 _).map b` in place of `b`; the two agree by definition (`Functor.id_map`).
  exact Functor.tensorObjHom_comp_map_whiskerLeft (G := 𝟭 _) _ h

/-- Tensoring `φ` with `L ⊗ M` is tensoring it with `M` and then with `L`. -/
theorem tensorPullbackIsoOfEq_tensor (L M : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w (L ⊗ M) φ).hom ≫
        δ (pullbackToFiniteLocallyFree p) L M ▷ B ≫ (α_ _ _ B).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (δ (pullbackToFiniteLocallyFree q) L M ▷ A ≫ (α_ _ _ A).hom) ≫
        (tensorPullbackIsoOfEq w L (tensorPullbackIsoOfEq w M φ)).hom := by
  simp only [tensorPullbackIsoOfEq_hom]
  exact Functor.tensorObjHom_id_app_tensor (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom φ.hom L M

/-- Tensoring `φ` with the trivial line bundle does nothing. -/
theorem tensorPullbackIsoOfEq_unit :
    (tensorPullbackIsoOfEq w (𝟙_ (InvertibleSheaf X)) φ).hom ≫
        η (pullbackToFiniteLocallyFree p) ▷ B ≫ (λ_ B).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) ≫
        φ.hom := by
  simp only [tensorPullbackIsoOfEq_hom]
  exact Functor.tensorObjHom_id_app_unit (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom φ.hom

/-- Tensoring `φ` with `L` is tensoring the identity with `L`, followed by `L_P ◁ φ`. -/
theorem tensorPullbackIsoOfEq_refl_hom_comp_whiskerLeft (L : InvertibleSheaf X) :
    (tensorPullbackIsoOfEq w L (Iso.refl ((FiniteLocallyFreeSheaf.pullback g).obj A))).hom ≫
        (pullbackToFiniteLocallyFree p).obj L ◁ φ.hom = (tensorPullbackIsoOfEq w L φ).hom := by
  simpa using tensorPullbackIsoOfEq_hom_naturality_right w (Iso.refl _) φ L (𝟙 A) φ.hom (by simp)

/-- The oplax part of `pullbackFiniteLocallyFreeLeftLinear`. -/
@[instance_reducible]
private def pullbackFiniteLocallyFreeOplaxLeftLinear :
    letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
    letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
    (FiniteLocallyFreeSheaf.pullback g).OplaxLeftLinear (InvertibleSheaf X) :=
  letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
  letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
  -- A line bundle on `X` acts on vector bundles by tensoring with its pullback, by definition
  -- (`actionObj_eq`, `actionHomLeft_eq`, `actionHomRight_eq`).
  { δₗ L A := (tensorPullbackIsoOfEq w L (Iso.refl _)).hom
    δₗ_naturality_left u A := (tensorPullbackIsoOfEq_hom_naturality_left w (Iso.refl _) u).symm
    δₗ_naturality_right L A A' a := (tensorPullbackIsoOfEq_hom_naturality_right w (Iso.refl _)
      (Iso.refl _) L a _ ((Category.id_comp _).trans (Category.comp_id _).symm)).symm
    δₗ_associativity L M A := by
      have h := tensorPullbackIsoOfEq_tensor w
        (Iso.refl ((FiniteLocallyFreeSheaf.pullback g).obj A)) L M
      rw [← tensorPullbackIsoOfEq_refl_hom_comp_whiskerLeft w (tensorPullbackIsoOfEq w M _),
        comp_δ, comp_δ, toFiniteLocallyFree_δ, toFiniteLocallyFree_δ, Category.comp_id,
        Category.comp_id] at h
      rw [Functor.restrictMonoidalLeftAction_actionAssocIso_hom (pullback q),
        Functor.restrictMonoidalLeftAction_actionAssocIso_hom (pullback p),
        FiniteLocallyFreeSheaf.actionAssocIso_eq, FiniteLocallyFreeSheaf.actionAssocIso_eq]
      exact h
    δₗ_unitality_inv A := by
      have h : (tensorPullbackIsoOfEq w (𝟙_ _) (Iso.refl _)).hom ≫
          (λₗ[InvertibleSheaf X] ((FiniteLocallyFreeSheaf.pullback g).obj A)).hom =
            (FiniteLocallyFreeSheaf.pullback g).map (λₗ[InvertibleSheaf X] A).hom := by
        have h := tensorPullbackIsoOfEq_unit w
          (Iso.refl ((FiniteLocallyFreeSheaf.pullback g).obj A))
        rw [comp_η, comp_η, toFiniteLocallyFree_η, toFiniteLocallyFree_η, Category.comp_id,
          Category.comp_id, Iso.refl_hom, Category.comp_id] at h
        rw [Functor.restrictMonoidalLeftAction_actionUnitIso_hom (pullback q),
          Functor.restrictMonoidalLeftAction_actionUnitIso_hom (pullback p),
          FiniteLocallyFreeSheaf.actionUnitIso_eq, FiniteLocallyFreeSheaf.actionUnitIso_eq]
        exact h
      exact (Iso.eq_inv_comp ((FiniteLocallyFreeSheaf.pullback g).mapIso (λₗ A))).mpr
        ((Iso.comp_inv_eq _).mpr h.symm) }

private theorem isIso_pullbackFiniteLocallyFreeOplaxLeftLinear_δₗ (L : InvertibleSheaf X)
    (A : FiniteLocallyFreeSheaf Q) :
    letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
    letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
    letI := pullbackFiniteLocallyFreeOplaxLeftLinear w
    IsIso (Functor.OplaxLeftLinear.δₗ (FiniteLocallyFreeSheaf.pullback g) L A) :=
  (tensorPullbackIsoOfEq w L (Iso.refl _)).isIso_hom

/-- For a morphism `g : P ⟶ Q` over `X`, pullback of finite locally free sheaves along `g` is
left-linear for the actions of line bundles on `X` through their pullbacks to `Q` and to `P`. -/
@[instance_reducible]
def pullbackFiniteLocallyFreeLeftLinear :
    letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
    letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
    (FiniteLocallyFreeSheaf.pullback g).LeftLinear (InvertibleSheaf X) :=
  letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
  letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
  letI := pullbackFiniteLocallyFreeOplaxLeftLinear w
  haveI := isIso_pullbackFiniteLocallyFreeOplaxLeftLinear_δₗ w
  .ofOplaxLeftLinear _

/-! The next two lemmas are not `simp` lemmas, because `pullbackFiniteLocallyFreeLeftLinear` and the
actions in their statements are not global instances. -/

/-- The lineators `δₗ` of `pullbackFiniteLocallyFreeLeftLinear` are the comparisons
`tensorPullbackIsoOfEq` for the identity of `g^* A`. -/
theorem pullbackFiniteLocallyFreeLeftLinear_δₗ (L : InvertibleSheaf X)
    (A : FiniteLocallyFreeSheaf Q) :
    letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
    letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
    letI := pullbackFiniteLocallyFreeLeftLinear w
    Functor.OplaxLeftLinear.δₗ (FiniteLocallyFreeSheaf.pullback g) L A =
      (tensorPullbackIsoOfEq w L (Iso.refl _)).hom :=
  letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
  letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
  letI := pullbackFiniteLocallyFreeOplaxLeftLinear w
  haveI := isIso_pullbackFiniteLocallyFreeOplaxLeftLinear_δₗ w
  congr(($(Functor.LeftLinear.ofOplaxLeftLinear_toOplaxLeftLinear (C := InvertibleSheaf X)
    (FiniteLocallyFreeSheaf.pullback g))).δₗ L A)

/-- The lineators `μₗ` of `pullbackFiniteLocallyFreeLeftLinear` are the inverses of the comparisons
`tensorPullbackIsoOfEq` for the identity of `g^* A`. -/
theorem pullbackFiniteLocallyFreeLeftLinear_μₗ (L : InvertibleSheaf X)
    (A : FiniteLocallyFreeSheaf Q) :
    letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
    letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
    letI := pullbackFiniteLocallyFreeLeftLinear w
    Functor.LaxLeftLinear.μₗ (FiniteLocallyFreeSheaf.pullback g) L A =
      (tensorPullbackIsoOfEq w L (Iso.refl _)).inv :=
  letI := (pullback q).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf Q)
  letI := (pullback p).restrictMonoidalLeftAction (FiniteLocallyFreeSheaf P)
  letI := pullbackFiniteLocallyFreeOplaxLeftLinear w
  haveI := isIso_pullbackFiniteLocallyFreeOplaxLeftLinear_δₗ w
  (Functor.LeftLinear.ofOplaxLeftLinear_μₗ (FiniteLocallyFreeSheaf.pullback g) L A).trans
    (IsIso.Iso.inv_hom (tensorPullbackIsoOfEq w L (Iso.refl _)))

/-- For a finite locally free sheaf `V` on `X`, tensoring the canonical isomorphism `g^* V_Q ≅ V_P`
with `L` gives the canonical isomorphism `g^* (L ⊗ V)_Q ≅ (L ⊗ V)_P`, up to the tensor comparisons
`(L ⊗ V)_Q ≅ L_Q ⊗ V_Q` and `(L ⊗ V)_P ≅ L_P ⊗ V_P`. -/
theorem pullbackCompIsoOfEq_hom_app_comp_pullbackLineBundleTensorIso_hom (L : InvertibleSheaf X)
    (V : FiniteLocallyFreeSheaf X) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom.app ((toFiniteLocallyFree X).obj L ⊗ V) ≫
        (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso p L V).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso q L V).hom ≫
        (tensorPullbackIsoOfEq w L ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).app V)).hom := by
  let G := FiniteLocallyFreeSheaf.pullback g
  let σ := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom
  -- The isomorphism `σ : g^* q^* ≅ p^*` is monoidal, and on `L` it is the one of line bundles.
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app σ ((toFiniteLocallyFree X).obj L) V
  rw [comp_δ, Category.assoc] at h
  have hL := pullbackCompIsoOfEq_hom_app_comp_pullbackToFiniteLocallyFreeIso_hom w L
  -- Both sides are `g^*` of the tensor comparison of `q^*`, followed by the tensor product of the
  -- two sides of `hL` with `σ_V`.
  have hl : δ G _ _ ≫ (σ.app ((toFiniteLocallyFree X).obj L) ⊗ₘ σ.app V) ≫
      (pullbackToFiniteLocallyFreeIso p L).hom ▷ _ = Functor.tensorObjHom G (𝟭 _)
        (σ.app ((toFiniteLocallyFree X).obj L) ≫ (pullbackToFiniteLocallyFreeIso p L).hom)
          (σ.app V) := by
    rw [Functor.tensorObjHom_id_right, tensorHom_comp_whiskerRight]
  have hr : G.map ((pullbackToFiniteLocallyFreeIso q L).hom ▷ _) ≫ (tensorPullbackIsoOfEq w L
      ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).app V)).hom = Functor.tensorObjHom G (𝟭 _)
        (G.map (pullbackToFiniteLocallyFreeIso q L).hom ≫
          (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app L) (σ.app V) := by
    rw [tensorPullbackIsoOfEq_hom, Functor.map_whiskerRight_comp_tensorObjHom, Iso.app_hom]
  rw [FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom,
    FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom, Functor.map_comp, Category.assoc, hr,
    pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app, ← hL, ← hl, reassoc_of% h]

/-- For a morphism `g : P ⟶ Q` over `X`, pullback along `g` takes tensoring an `𝒪_Q`-module `M` with
`L_Q` to tensoring `g^* M` with `L_P`. -/
def pullbackTensorModulesIsoOfEq (L : InvertibleSheaf X) (M : Q.Modules) :
    (Scheme.Modules.pullback g).obj (((pullback q).obj L).obj ⊗ M) ≅
      ((pullback p).obj L).obj ⊗ (Scheme.Modules.pullback g).obj M :=
  Functor.tensorObjIso (Scheme.Modules.pullback g) (𝟭 _) ((pullbackToModulesCompIsoOfEq w).app L)
    (Iso.refl _)

/-! The next two lemmas are not `simp` lemmas: the `simp` lemmas on the Frobenius twist of Iwahori
bundles express its lineators by `pullbackTensorModulesIsoOfEq`, which is their normal form. -/

/-- The isomorphism `pullbackTensorModulesIsoOfEq` is the tensor comparison of `g^*`, followed by
the comparison `g^* L_Q ≅ L_P`. -/
theorem pullbackTensorModulesIsoOfEq_hom (L : InvertibleSheaf X) (M : Q.Modules) :
    (pullbackTensorModulesIsoOfEq w L M).hom =
      δ (Scheme.Modules.pullback g) ((pullback q).obj L).obj M ≫
        (pullbackToModulesCompIsoOfEq w).hom.app L ▷ (Scheme.Modules.pullback g).obj M :=
  (Functor.tensorObjIso_hom _ _).trans
    ((Functor.tensorObjHom_id_right _ _).trans (congrArg (_ ≫ ·) (tensorHom_id _ _)))

/-- The inverse of `pullbackTensorModulesIsoOfEq` is the comparison `L_P ≅ g^* L_Q`, followed by the
tensor comparison of `g^*`. -/
theorem pullbackTensorModulesIsoOfEq_inv (L : InvertibleSheaf X) (M : Q.Modules) :
    (pullbackTensorModulesIsoOfEq w L M).inv =
      (pullbackToModulesCompIsoOfEq w).inv.app L ▷ (Scheme.Modules.pullback g).obj M ≫
        μ (Scheme.Modules.pullback g) ((pullback q).obj L).obj M :=
  (Functor.tensorObjIso_inv _ _).trans
    ((Functor.tensorObjHom_id_left _ _).trans (congrArg (· ≫ _) (tensorHom_id _ _)))

private theorem pullbackTensorModulesIsoOfEq_hom_eq_tensorObjHom (L : InvertibleSheaf X)
    (M : Q.Modules) : (pullbackTensorModulesIsoOfEq w L M).hom =
      Functor.tensorObjHom (Scheme.Modules.pullback g) (𝟭 _)
        ((pullbackToModulesCompIsoOfEq w).hom.app L) (𝟙 _) :=
  Functor.tensorObjIso_hom _ _

/-- The isomorphism `pullbackTensorModulesIsoOfEq` is natural in the line bundle. -/
@[reassoc]
theorem pullbackTensorModulesIsoOfEq_hom_naturality_left {L L' : InvertibleSheaf X} (u : L ⟶ L')
    (M : Q.Modules) :
    (Scheme.Modules.pullback g).map (((pullback q).map u).hom ▷ M) ≫
        (pullbackTensorModulesIsoOfEq w L' M).hom =
      (pullbackTensorModulesIsoOfEq w L M).hom ≫ ((pullback p).map u).hom ▷ _ := by
  simp only [pullbackTensorModulesIsoOfEq_hom_eq_tensorObjHom]
  -- The lemma has `(𝟭 _).map` around the right-hand factor, which is the identity by definition.
  exact (Functor.tensorObjHom_app_comp_map_whiskerRight (G := 𝟭 _)
    (K := pullbackToFiniteLocallyFree p ⋙ ObjectProperty.ι _)
    (pullbackToModulesCompIsoOfEq w).hom u _).symm

/-- The isomorphism `pullbackTensorModulesIsoOfEq` is natural in the module. -/
@[reassoc]
theorem pullbackTensorModulesIsoOfEq_hom_naturality_right (L : InvertibleSheaf X) {M N : Q.Modules}
    (φ : M ⟶ N) :
    (Scheme.Modules.pullback g).map (((pullback q).obj L).obj ◁ φ) ≫
        (pullbackTensorModulesIsoOfEq w L N).hom =
      (pullbackTensorModulesIsoOfEq w L M).hom ≫
        ((pullback p).obj L).obj ◁ (Scheme.Modules.pullback g).map φ := by
  simp only [pullbackTensorModulesIsoOfEq_hom_eq_tensorObjHom]
  -- As above, `(𝟭 _).map` is the identity by definition.
  exact (Functor.tensorObjHom_comp_map_whiskerLeft (F := Scheme.Modules.pullback g) (G := 𝟭 _) _
    ((Category.id_comp _).trans (Category.comp_id _).symm)).symm

/-- The isomorphism `pullbackTensorModulesIsoOfEq` for `L ⊗ L'` is the one for `L` at `L'_Q ⊗ M`,
followed by the one for `L'`, up to the associators and the tensor comparisons of the pullbacks. -/
theorem pullbackTensorModulesIsoOfEq_tensor (L L' : InvertibleSheaf X) (M : Q.Modules) :
    (pullbackTensorModulesIsoOfEq w (L ⊗ L') M).hom ≫
        (δ (pullback p) L L').hom ▷ _ ≫ (α_ _ _ _).hom =
      (Scheme.Modules.pullback g).map ((δ (pullback q) L L').hom ▷ M ≫ (α_ _ _ M).hom) ≫
        (pullbackTensorModulesIsoOfEq w L _).hom ≫
          ((pullback p).obj L).obj ◁ (pullbackTensorModulesIsoOfEq w L' M).hom := by
  have h := Functor.tensorObjHom_id_app_tensor (pullbackToModulesCompIsoOfEq w).hom
    (𝟙 ((Scheme.Modules.pullback g).obj M)) L L'
  have h' : (pullbackTensorModulesIsoOfEq w L _).hom ≫
      ((pullback p).obj L).obj ◁ (pullbackTensorModulesIsoOfEq w L' M).hom =
        Functor.tensorObjHom (Scheme.Modules.pullback g) (𝟭 _)
          ((pullbackToModulesCompIsoOfEq w).hom.app L)
            (pullbackTensorModulesIsoOfEq w L' M).hom := by
    rw [pullbackTensorModulesIsoOfEq_hom, Functor.tensorObjHom_id_right, tensorHom_def,
      Category.assoc]
    -- The two sides differ in how the module underlying `L_P` is written.
    rfl
  rw [pullbackToFiniteLocallyFree_comp_ι_δ, pullbackToFiniteLocallyFree_comp_ι_δ,
    ← pullbackTensorModulesIsoOfEq_hom_eq_tensorObjHom,
    ← pullbackTensorModulesIsoOfEq_hom_eq_tensorObjHom] at h
  -- As above, `h` differs from the goal in how the modules underlying the pullbacks are written.
  exact h.trans (congrArg (_ ≫ ·) h'.symm)

/-- The isomorphism `pullbackTensorModulesIsoOfEq` for the trivial line bundle is the identity, up
to the unitors and the unit comparisons of the pullbacks. -/
theorem pullbackTensorModulesIsoOfEq_unit (M : Q.Modules) :
    (pullbackTensorModulesIsoOfEq w (𝟙_ _) M).hom ≫ (η (pullback p)).hom ▷ _ ≫ (λ_ _).hom =
      (Scheme.Modules.pullback g).map ((η (pullback q)).hom ▷ M ≫ (λ_ M).hom) := by
  have h := Functor.tensorObjHom_id_app_unit (pullbackToModulesCompIsoOfEq w).hom
    (𝟙 ((Scheme.Modules.pullback g).obj M))
  rw [pullbackToFiniteLocallyFree_comp_ι_η, pullbackToFiniteLocallyFree_comp_ι_η, Category.comp_id,
    ← pullbackTensorModulesIsoOfEq_hom_eq_tensorObjHom] at h
  -- As in `pullbackTensorModulesIsoOfEq_tensor`, `h` differs from the goal in how the modules
  -- underlying the pullbacks are written.
  exact h

/-- The oplax part of `pullbackModulesLeftLinear`. -/
@[instance_reducible]
private def pullbackModulesOplaxLeftLinear :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    (Scheme.Modules.pullback g).OplaxLeftLinear (InvertibleSheaf X) :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  -- A line bundle on `X` acts on modules by tensoring with its pullback, by definition
  -- (`actionObj_modules`, `actionHomLeft_modules`, `actionHomRight_modules`).
  { δₗ L M := (pullbackTensorModulesIsoOfEq w L M).hom
    δₗ_naturality_left u M := pullbackTensorModulesIsoOfEq_hom_naturality_left w u M
    δₗ_naturality_right L _ _ φ := pullbackTensorModulesIsoOfEq_hom_naturality_right w L φ
    δₗ_associativity L L' M := by
      rw [Functor.restrictMonoidalLeftAction_actionAssocIso_hom (pullback q),
        Functor.restrictMonoidalLeftAction_actionAssocIso_hom (pullback p), actionAssocIso_modules,
        actionAssocIso_modules]
      exact pullbackTensorModulesIsoOfEq_tensor w L L' M
    δₗ_unitality_inv M := by
      have h : (pullbackTensorModulesIsoOfEq w (𝟙_ _) M).hom ≫
          (λₗ[InvertibleSheaf X] ((Scheme.Modules.pullback g).obj M)).hom =
            (Scheme.Modules.pullback g).map (λₗ[InvertibleSheaf X] M).hom := by
        rw [Functor.restrictMonoidalLeftAction_actionUnitIso_hom (pullback q),
          Functor.restrictMonoidalLeftAction_actionUnitIso_hom (pullback p), actionUnitIso_modules,
          actionUnitIso_modules]
        exact pullbackTensorModulesIsoOfEq_unit w M
      exact (Iso.eq_inv_comp ((Scheme.Modules.pullback g).mapIso (λₗ M))).mpr
        ((Iso.comp_inv_eq _).mpr h.symm) }

private theorem isIso_pullbackModulesOplaxLeftLinear_δₗ (L : InvertibleSheaf X) (M : Q.Modules) :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    letI := pullbackModulesOplaxLeftLinear w
    IsIso (Functor.OplaxLeftLinear.δₗ (Scheme.Modules.pullback g) L M) :=
  (pullbackTensorModulesIsoOfEq w L M).isIso_hom

/-- For a morphism `g : P ⟶ Q` over `X`, pullback of modules along `g` is left-linear for the
actions of line bundles on `X` through their pullbacks to `Q` and to `P`. -/
@[instance_reducible]
def pullbackModulesLeftLinear :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    (Scheme.Modules.pullback g).LeftLinear (InvertibleSheaf X) :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  letI := pullbackModulesOplaxLeftLinear w
  haveI := isIso_pullbackModulesOplaxLeftLinear_δₗ w
  .ofOplaxLeftLinear _

/-! The next two lemmas are not `simp` lemmas, because `pullbackModulesLeftLinear` and the actions
in their statements are not global instances. -/

/-- The lineators `δₗ` of `pullbackModulesLeftLinear` are the comparisons
`pullbackTensorModulesIsoOfEq`. -/
theorem pullbackModulesLeftLinear_δₗ (L : InvertibleSheaf X) (M : Q.Modules) :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    letI := pullbackModulesLeftLinear w
    Functor.OplaxLeftLinear.δₗ (Scheme.Modules.pullback g) L M =
      (pullbackTensorModulesIsoOfEq w L M).hom :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  letI := pullbackModulesOplaxLeftLinear w
  haveI := isIso_pullbackModulesOplaxLeftLinear_δₗ w
  congr(($(Functor.LeftLinear.ofOplaxLeftLinear_toOplaxLeftLinear (C := InvertibleSheaf X)
    (Scheme.Modules.pullback g))).δₗ L M)

/-- The lineators `μₗ` of `pullbackModulesLeftLinear` are the inverses of the comparisons
`pullbackTensorModulesIsoOfEq`. -/
theorem pullbackModulesLeftLinear_μₗ (L : InvertibleSheaf X) (M : Q.Modules) :
    letI := (pullback q).restrictMonoidalLeftAction Q.Modules
    letI := (pullback p).restrictMonoidalLeftAction P.Modules
    letI := pullbackModulesLeftLinear w
    Functor.LaxLeftLinear.μₗ (Scheme.Modules.pullback g) L M =
      (pullbackTensorModulesIsoOfEq w L M).inv :=
  letI := (pullback q).restrictMonoidalLeftAction Q.Modules
  letI := (pullback p).restrictMonoidalLeftAction P.Modules
  letI := pullbackModulesOplaxLeftLinear w
  haveI := isIso_pullbackModulesOplaxLeftLinear_δₗ w
  (Functor.LeftLinear.ofOplaxLeftLinear_μₗ (Scheme.Modules.pullback g) L M).trans
    (IsIso.Iso.inv_hom (pullbackTensorModulesIsoOfEq w L M))

end InvertibleSheaf

namespace InvertibleSheaf

/-! ### Commutative squares

The previous section compares pullbacks of a line bundle on `X` to schemes over `X`. Now `X` varies
as well: for a commutative square
```
P --g--> Q
|q'      |q
v        v
X' --v-> X
```
and a line bundle `L` on `X`, the pullback along `g` of the tensor product with `L_Q` is the tensor
product with the pullback of `v^* L` to `P`. This tensors the isomorphism
`pullbackToFiniteLocallyFreeCompIsoOfCommSq` of line bundles with a vector bundle. -/

variable {P Q X' : Scheme.{u}} {g : P ⟶ Q} {q' : P ⟶ X'} {q : Q ⟶ X} {v : X' ⟶ X}

section Tensor

variable (sq : CommSq g q' q v)

/-- For a commutative square `g ≫ q = q' ≫ v` and a line bundle `L` on `X`, the pullback of
`q^* L ⊗ A` along `g` is `q'^* v^* L ⊗ g^* A`. -/
def pullbackTensorIsoOfCommSq (L : InvertibleSheaf X) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g).obj ((pullbackToFiniteLocallyFree q).obj L ⊗ A) ≅
      (pullbackToFiniteLocallyFree q').obj ((pullback v).obj L) ⊗
        (FiniteLocallyFreeSheaf.pullback g).obj A :=
  Functor.tensorObjIso (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
    ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).app L) (Iso.refl _)

/-- The isomorphism `pullbackTensorIsoOfCommSq` in terms of `Functor.tensorObjHom`. -/
theorem pullbackTensorIsoOfCommSq_hom (L : InvertibleSheaf X) (A : FiniteLocallyFreeSheaf Q) :
    (pullbackTensorIsoOfCommSq sq L A).hom =
      Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g) (𝟭 _)
        ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L) (𝟙 _) := by
  rw [pullbackTensorIsoOfCommSq, Functor.tensorObjIso_hom, Iso.app_hom, Iso.refl_hom]

/-- The inverse form of `pullbackTensorIsoOfCommSq_hom`. -/
theorem pullbackTensorIsoOfCommSq_inv (L : InvertibleSheaf X) (A : FiniteLocallyFreeSheaf Q) :
    (pullbackTensorIsoOfCommSq sq L A).inv =
      Functor.tensorObjHom (𝟭 _) (FiniteLocallyFreeSheaf.pullback g)
        ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).inv.app L) (𝟙 _) := by
  rw [pullbackTensorIsoOfCommSq, Functor.tensorObjIso_inv, Iso.app_inv, Iso.refl_inv]
  -- The identity on the left is that of `(𝟭 _).obj (g^* A)`, which is `g^* A` by definition.
  rfl

/-- The isomorphism `pullbackTensorIsoOfCommSq` is the comparison `g^* (L_Q ⊗ A) ≅ g^* L_Q ⊗ g^* A`,
followed by the isomorphism `g^* q^* L ≅ q'^* v^* L` of line bundles. -/
theorem pullbackLineBundleTensorIso_hom_comp_eq_pullbackTensorIsoOfCommSq_hom
    (L : InvertibleSheaf X) (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso g ((pullback q).obj L) A).hom ≫
      (toFiniteLocallyFree P).map ((pullbackCompIsoOfEq sq.w).hom.app L ≫
        (pullbackCompIsoOfEq (rfl : q' ≫ v = q' ≫ v)).inv.app L) ▷ _ =
      (pullbackTensorIsoOfCommSq sq L A).hom := by
  rw [FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom, Category.assoc, ← comp_whiskerRight,
    pullbackTensorIsoOfCommSq_hom, Functor.tensorObjHom_id_right, tensorHom_id,
    pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app,
    pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app, Functor.map_comp, Category.assoc]
  -- The two sides are typed by `(pullbackToFiniteLocallyFree q).obj L` and by its unfolding.
  rfl

/-- The isomorphism `pullbackTensorIsoOfCommSq` is natural in the line bundle. -/
@[reassoc]
theorem pullbackTensorIsoOfCommSq_hom_naturality_left {L M : InvertibleSheaf X} (a : L ⟶ M)
    (A : FiniteLocallyFreeSheaf Q) :
    (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).map a ▷ A) ≫
        (pullbackTensorIsoOfCommSq sq M A).hom =
      (pullbackTensorIsoOfCommSq sq L A).hom ≫
        (pullbackToFiniteLocallyFree q').map ((pullback v).map a) ▷ _ := by
  simp only [pullbackTensorIsoOfCommSq_hom]
  -- The lemma has `(𝟭 _).map` around the right-hand factor, which is the identity by definition.
  exact (Functor.tensorObjHom_app_comp_map_whiskerRight (G := 𝟭 _)
    (K := pullback v ⋙ pullbackToFiniteLocallyFree q')
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom a (𝟙 _)).symm

/-- The isomorphism `pullbackTensorIsoOfCommSq` is natural in the vector bundle. -/
@[reassoc]
theorem pullbackTensorIsoOfCommSq_hom_naturality_right (L : InvertibleSheaf X)
    {A B : FiniteLocallyFreeSheaf Q} (b : A ⟶ B) :
    (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).obj L ◁ b) ≫
        (pullbackTensorIsoOfCommSq sq L B).hom =
      (pullbackTensorIsoOfCommSq sq L A).hom ≫
        (pullbackToFiniteLocallyFree q').obj ((pullback v).obj L) ◁
          (FiniteLocallyFreeSheaf.pullback g).map b := by
  rw [pullbackTensorIsoOfCommSq_hom, pullbackTensorIsoOfCommSq_hom, Functor.tensorObjHom_id_right,
    Functor.tensorObjHom_id_right, tensorHom_id, tensorHom_id, Category.assoc,
    ← δ_natural_right_assoc, whisker_exchange]

/-- The isomorphism `pullbackTensorIsoOfCommSq` for `L ⊗ M` is the one for `L` at `M_Q ⊗ A`,
followed by the one for `M` tensored with `(v^* L)_P`. -/
theorem pullbackTensorIsoOfCommSq_tensor (L M : InvertibleSheaf X) (A : FiniteLocallyFreeSheaf Q) :
    (pullbackTensorIsoOfCommSq sq (L ⊗ M) A).hom ≫
        (pullbackToFiniteLocallyFree q').map (δ (pullback v) L M) ▷ _ ≫
          δ (pullbackToFiniteLocallyFree q') _ _ ▷ _ ≫ (α_ _ _ _).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (δ (pullbackToFiniteLocallyFree q) L M ▷ A ≫ (α_ _ _ A).hom) ≫
        (pullbackTensorIsoOfCommSq sq L _).hom ≫
          (pullbackToFiniteLocallyFree q').obj ((pullback v).obj L) ◁
            (pullbackTensorIsoOfCommSq sq M A).hom := by
  have h := Functor.tensorObjHom_id_app_tensor
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom
      (𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj A)) L M
  rw [comp_δ (pullback v) (pullbackToFiniteLocallyFree q'), comp_whiskerRight, Category.assoc] at h
  rw [pullbackTensorIsoOfCommSq_hom sq L, Functor.tensorObjHom_id_comp_whiskerLeft,
    Category.id_comp, pullbackTensorIsoOfCommSq_hom, pullbackTensorIsoOfCommSq_hom]
  -- In `h` the values of the composite functors are not unfolded (`Functor.comp_obj`).
  exact h

/-- The isomorphism `pullbackTensorIsoOfCommSq` for the trivial line bundle is the identity of
`g^* A`, up to the unitors. -/
theorem pullbackTensorIsoOfCommSq_unit (A : FiniteLocallyFreeSheaf Q) :
    (pullbackTensorIsoOfCommSq sq (𝟙_ (InvertibleSheaf X)) A).hom ≫
        (pullbackToFiniteLocallyFree q').map (η (pullback v)) ▷ _ ≫
          η (pullbackToFiniteLocallyFree q') ▷ _ ≫ (λ_ _).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
        (η (pullbackToFiniteLocallyFree q) ▷ A ≫ (λ_ A).hom) := by
  have h := Functor.tensorObjHom_id_app_unit
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom
      (𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj A))
  rw [comp_η (pullback v) (pullbackToFiniteLocallyFree q'), comp_whiskerRight, Category.assoc,
    Category.comp_id] at h
  rw [pullbackTensorIsoOfCommSq_hom]
  -- In `h` the values of the composite functors are not unfolded (`Functor.comp_obj`).
  exact h

/-- Compatibility with a prism, as in
`pullback_map_pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp`: the isomorphism
`pullbackTensorIsoOfCommSq` carries the tensor product of `L` with an isomorphism `φ : F^* A ≅ B` to
the tensor product of `v^* L` with the pullback of `φ`. For the Frobenius endomorphisms `F` and `F'`
this is what makes the pullback of shtukas equivariant. -/
theorem pullback_map_pullbackTensorIsoOfCommSq_hom_comp_tensorPullbackIsoOfEq_hom
    {P₁ Q₁ : Scheme.{u}} {g₁ : P₁ ⟶ Q₁} {q₁' : P₁ ⟶ X'} {q₁ : Q₁ ⟶ X} (sq₁ : CommSq g₁ q₁' q₁ v)
    {F' : P₁ ⟶ P} {F : Q₁ ⟶ Q} (hF' : F' ≫ q' = q₁') (hF : F ≫ q = q₁) (hg : CommSq F' g₁ g F)
    (L : InvertibleSheaf X) {A : FiniteLocallyFreeSheaf Q} {B : FiniteLocallyFreeSheaf Q₁}
    (φ : (FiniteLocallyFreeSheaf.pullback F).obj A ≅ B) :
    (FiniteLocallyFreeSheaf.pullback F').map (pullbackTensorIsoOfCommSq sq L A).hom ≫
        (tensorPullbackIsoOfEq hF' ((pullback v).obj L)
          ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq hg).app A ≪≫
            (FiniteLocallyFreeSheaf.pullback g₁).mapIso φ)).hom =
      ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq hg).app
          ((pullbackToFiniteLocallyFree q).obj L ⊗ A) ≪≫
        (FiniteLocallyFreeSheaf.pullback g₁).mapIso (tensorPullbackIsoOfEq hF L φ)).hom ≫
          (pullbackTensorIsoOfCommSq sq₁ L B).hom := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, pullbackTensorIsoOfCommSq_hom,
    pullbackTensorIsoOfCommSq_hom, tensorPullbackIsoOfEq_hom, tensorPullbackIsoOfEq_hom,
    Functor.map_tensorObjHom_id_comp_tensorObjHom_id,
    Functor.map_tensorObjHom_id_comp_tensorObjHom_id, Functor.app_comp_tensorObjHom]
  congr 1
  · exact pullback_map_pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp sq sq₁ hF' hF hg L
  · simp

end Tensor

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
