/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Deligne

/-!
# The two-sided action of `C ⊠ Cᴹᵒᵖ` on `C`

Let `C` be a `k`-linear monoidal category with finite biproducts. The Deligne product
`C ⊠ Cᴹᵒᵖ` acts on `C` from the left by tensoring on both sides, `(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`.
This file assembles the action from the functor `TauCeti.DeligneProduct.twoSidedTensorFunctor` and
its comparisons with the tensor product and the tensor unit. What is left to prove is the pentagon
identity. Both sides of it are natural and additive in the three objects of `C ⊠ Cᴹᵒᵖ`, so it
suffices to check it on pairs `X ⊠ Y`, where it is the pentagon identity of the action
`TauCeti.DeligneProduct.twoSidedLinearTensorAction` of the linear tensor product.

The action is `k`-linear in both variables. It makes `C` a module category over `C ⊠ Cᴹᵒᵖ`, in which
the internal endomorphisms of the unit are the canonical algebra of `C`.

## Main declarations

* `TauCeti.DeligneProduct.twoSidedTensorAction`: the action of `C ⊠ Cᴹᵒᵖ` on `C`;
* `TauCeti.DeligneProduct.actionObjPairIso`: the isomorphism `(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`, natural in
  the three objects;
* `TauCeti.DeligneProduct.twoSidedTensorAction_actionObj` and its companions express the data of the
  action through `twoSidedTensorFunctor` and its comparisons.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 7.1.1 and Example 7.4.2.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonoidalLeftAction

namespace TauCeti.DeligneProduct

section Pentagon

/-! ### The pentagon identity for a comparison with composition

Here `F : B ⥤ C ⥤ C` is a functor to endofunctors and `A` is a natural comparison of `F (M ⊗ N)`
with the composite of `F N` and `F M`. The lemmas reduce the pentagon identity for `A` to objects in
the image of a functor, for the proof below only. -/

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] (F : B ⥤ C ⥤ C)
  (A : ∀ (M N : B) (Z : C), (F.obj (M ⊗ N)).obj Z ⟶ (F.obj M).obj ((F.obj N).obj Z))

/-- The pentagon identity for the comparison `A` of tensor products with composites. -/
private def Pentagon (M N K : B) (Z : C) : Prop :=
  (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
    A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z)

variable
  (hA₁ : ∀ {M M' : B} (f : M ⟶ M') (N : B) (Z : C),
    (F.map (f ▷ N)).app Z ≫ A M' N Z = A M N Z ≫ (F.map f).app _)
  (hA₂ : ∀ (M : B) {N N' : B} (g : N ⟶ N') (Z : C),
    (F.map (M ◁ g)).app Z ≫ A M N' Z = A M N Z ≫ (F.obj M).map ((F.map g).app Z))
  (hA₃ : ∀ (M N : B) {Z Z' : C} (h : Z ⟶ Z'),
    (F.obj (M ⊗ N)).map h ≫ A M N Z' = A M N Z ≫ (F.obj M).map ((F.obj N).map h))

include hA₁ in
/-- The pentagon identity at `M'` implies the one at `M` after composition with `u : M' ⟶ M`. -/
private theorem Pentagon.comp_left {M M' N K : B} {Z : C} (h : Pentagon F A M' N K Z)
    (u : M' ⟶ M) :
    (F.map (u ▷ N ▷ K)).app Z ≫
        (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
      (F.map (u ▷ N ▷ K)).app Z ≫ A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) := by
  rw [reassoc_of% (hA₁ (u ▷ N) K Z), hA₁, ← reassoc_of% h, ← NatTrans.comp_app_assoc,
    ← F.map_comp, associator_naturality_left, F.map_comp, NatTrans.comp_app_assoc,
    reassoc_of% (hA₁ u (N ⊗ K) Z), NatTrans.naturality]

include hA₁ hA₂ in
/-- The pentagon identity at `N'` implies the one at `N` after composition with `u : N' ⟶ N`. -/
private theorem Pentagon.comp_middle {M N N' K : B} {Z : C} (h : Pentagon F A M N' K Z)
    (u : N' ⟶ N) :
    (F.map ((M ◁ u) ▷ K)).app Z ≫
        (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
      (F.map ((M ◁ u) ▷ K)).app Z ≫ A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) := by
  rw [reassoc_of% (hA₁ (M ◁ u) K Z), hA₂, ← reassoc_of% h, ← NatTrans.comp_app_assoc,
    ← F.map_comp, associator_naturality_middle, F.map_comp, NatTrans.comp_app_assoc,
    reassoc_of% (hA₂ M (u ▷ K) Z), ← Functor.map_comp, ← Functor.map_comp, hA₁]

include hA₂ hA₃ in
/-- The pentagon identity at `K'` implies the one at `K` after composition with `u : K' ⟶ K`. -/
private theorem Pentagon.comp_right {M N K K' : B} {Z : C} (h : Pentagon F A M N K' Z)
    (u : K' ⟶ K) :
    (F.map ((M ⊗ N) ◁ u)).app Z ≫
        (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
      (F.map ((M ⊗ N) ◁ u)).app Z ≫ A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) := by
  rw [reassoc_of% (hA₂ (M ⊗ N) u Z), hA₃, ← reassoc_of% h, ← NatTrans.comp_app_assoc,
    ← F.map_comp, associator_naturality_right, F.map_comp, NatTrans.comp_app_assoc,
    reassoc_of% (hA₂ M (N ◁ u) Z), ← Functor.map_comp, ← Functor.map_comp, hA₂]

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [MonoidalLeftAction D C]

include hA₁ hA₂ in
/-- If `F` restricts along a monoidal functor `E` to an action of `D`, and `A` restricts to the
associator of the action, then `A` satisfies the pentagon identity on the image of `E`. -/
private theorem pentagon_of_restriction (E : D ⥤ B) [E.Monoidal]
    (e : ∀ (P : D) (Z : C), (F.obj (E.obj P)).obj Z ≅ P ⊙ₗ Z)
    (he₁ : ∀ {P P' : D} (f : P ⟶ P') (Z : C),
      (F.map (E.map f)).app Z ≫ (e P' Z).hom = (e P Z).hom ≫ f ⊵ₗ Z)
    (he₂ : ∀ (P : D) {Z Z' : C} (h : Z ⟶ Z'),
      (F.obj (E.obj P)).map h ≫ (e P Z').hom = (e P Z).hom ≫ P ⊴ₗ h)
    (hA : ∀ (P Q : D) (Z : C),
      (F.map (Functor.OplaxMonoidal.δ E P Q)).app Z ≫ A (E.obj P) (E.obj Q) Z =
        (e (P ⊗ Q) Z).hom ≫ (αₗ P Q Z).hom ≫
          (e P (Q ⊙ₗ Z)).inv ≫ (F.obj (E.obj P)).map (e Q Z).inv)
    (P Q R : D) (Z : C) : Pentagon F A (E.obj P) (E.obj Q) (E.obj R) Z := by
  have he₂' (P : D) {Z Z' : C} (h : Z ⟶ Z') :
      (e P Z).inv ≫ (F.obj (E.obj P)).map h = P ⊴ₗ h ≫ (e P Z').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← he₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hl : (F.map (Functor.OplaxMonoidal.δ E (P ⊗ Q) R ≫
      Functor.OplaxMonoidal.δ E P Q ▷ E.obj R)).app Z ≫
        (F.map (α_ (E.obj P) (E.obj Q) (E.obj R)).hom).app Z =
      (F.map (E.map (α_ P Q R).hom)).app Z ≫ (F.map (Functor.OplaxMonoidal.δ E P (Q ⊗ R))).app Z ≫
        (F.map (E.obj P ◁ Functor.OplaxMonoidal.δ E Q R)).app Z := by
    simp only [← NatTrans.comp_app, ← F.map_comp, Category.assoc,
      Functor.OplaxMonoidal.associativity E P Q R]
  -- Precomposing with the comparison from `E.obj ((P ⊗ Q) ⊗ R)` turns both sides into composites
  -- of action associators of `D`, conjugated by `e`.
  rw [Pentagon, ← cancel_epi ((F.map (Functor.OplaxMonoidal.δ E (P ⊗ Q) R ≫
      Functor.OplaxMonoidal.δ E P Q ▷ E.obj R)).app Z), reassoc_of% hl,
    reassoc_of% (hA₂ (E.obj P) (Functor.OplaxMonoidal.δ E Q R) Z), ← Functor.map_comp, hA,
    reassoc_of% (hA P (Q ⊗ R) Z), F.map_comp, NatTrans.comp_app, Category.assoc,
    reassoc_of% (hA₁ (Functor.OplaxMonoidal.δ E P Q) (E.obj R) Z), hA,
    reassoc_of% (hA (P ⊗ Q) R Z), reassoc_of% (he₁ (α_ P Q R).hom Z)]
  -- What remains is the pentagon identity of the action, after moving `e` past the action maps.
  simp only [← Functor.map_comp, Iso.inv_hom_id_assoc]
  rw [he₂', reassoc_of% (he₂' (P ⊗ Q) (e R Z).inv), Iso.inv_hom_id_assoc, he₂' P,
    he₂' Q (e R Z).inv]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    MonoidalLeftAction.associator_actionHom_assoc, MonoidalLeftAction.tensor_actionHomRight,
    Iso.inv_hom_id_assoc]

end Pentagon

universe w u

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

section Naturality

variable {k C}

/-- The components of the comparison `twoSidedTensorAssocNatIso`. -/
private noncomputable abbrev assocHom (M N : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).obj (M ⊗ N)).obj Z ⟶
      ((twoSidedTensorFunctor k C).obj M).obj (((twoSidedTensorFunctor k C).obj N).obj Z) :=
  (((twoSidedTensorAssocNatIso k C).hom.app M).app N).app Z

private theorem assocHom_naturality_left {M M' : DeligneProduct k C Cᴹᵒᵖ}
    (f : M ⟶ M') (N : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (f ▷ N)).app Z ≫ assocHom M' N Z =
      assocHom M N Z ≫ ((twoSidedTensorFunctor k C).map f).app _ :=
  congr((($((twoSidedTensorAssocNatIso k C).hom.naturality f)).app N).app Z)

private theorem assocHom_naturality_middle (M : DeligneProduct k C Cᴹᵒᵖ)
    {N N' : DeligneProduct k C Cᴹᵒᵖ} (g : N ⟶ N') (Z : C) :
    ((twoSidedTensorFunctor k C).map (M ◁ g)).app Z ≫ assocHom M N' Z =
      assocHom M N Z ≫
        ((twoSidedTensorFunctor k C).obj M).map (((twoSidedTensorFunctor k C).map g).app Z) :=
  congr(($(((twoSidedTensorAssocNatIso k C).hom.app M).naturality g)).app Z)

private theorem assocHom_naturality_right (M N : DeligneProduct k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedTensorFunctor k C).obj (M ⊗ N)).map h ≫ assocHom M N Z' =
      assocHom M N Z ≫
        ((twoSidedTensorFunctor k C).obj M).map (((twoSidedTensorFunctor k C).obj N).map h) :=
  (((twoSidedTensorAssocNatIso k C).hom.app M).app N).naturality h

private theorem assocHom_naturality {M M' N N' : DeligneProduct k C Cᴹᵒᵖ} {Z Z' : C}
    (f : M ⟶ M') (g : N ⟶ N') (h : Z ⟶ Z') :
    (((twoSidedTensorFunctor k C).map (f ⊗ₘ g)).app Z ≫
        ((twoSidedTensorFunctor k C).obj (M' ⊗ N')).map h) ≫ assocHom M' N' Z' =
      assocHom M N Z ≫ ((twoSidedTensorFunctor k C).map f).app _ ≫
        ((twoSidedTensorFunctor k C).obj M').map
          (((twoSidedTensorFunctor k C).map g).app Z ≫
            ((twoSidedTensorFunctor k C).obj N').map h) := by
  rw [Category.assoc, assocHom_naturality_right, tensorHom_def, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, reassoc_of% (assocHom_naturality_middle M' g Z),
    reassoc_of% (assocHom_naturality_left f N Z), Functor.map_comp]

section

attribute [local instance] twoSidedLinearTensorAction

/-- The pentagon identity on pairs is that of the action of the linear tensor product. -/
private theorem pentagon_embedding (P Q R : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    Pentagon (twoSidedTensorFunctor k C) assocHom
      ((Mat_.embedding _).obj P) ((Mat_.embedding _).obj Q) ((Mat_.embedding _).obj R) Z :=
  pentagon_of_restriction (twoSidedTensorFunctor k C) assocHom assocHom_naturality_left
    assocHom_naturality_middle (Mat_.embedding _)
    (fun P Z ↦ ((tensorEmbeddingIso k C).app P).app Z)
    (fun f Z ↦ congr(($((tensorEmbeddingIso k C).hom.naturality f)).app Z))
    (fun P _ _ h ↦ ((tensorEmbeddingIso k C).hom.app P).naturality h)
    (fun P Q Z ↦ by
      refine (congrArg _ (twoSidedTensorAssocNatIso_hom_app_embedding k C P Q Z)).trans ?_
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Functor.Monoidal.δ_μ,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      -- The components of `tensorEmbeddingIso` at a pair, applied to an object, are the given ones.
      rfl)
    P Q R Z

end

/-- The pentagon identity extends from pairs to all objects of `C ⊠ Cᴹᵒᵖ`, one variable at a
time. -/
private theorem pentagon_assocHom (M N K : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    Pentagon (twoSidedTensorFunctor k C) assocHom M N K Z := by
  have h₁ (P Q : LinearTensor k C Cᴹᵒᵖ) (K : DeligneProduct k C Cᴹᵒᵖ) :
      Pentagon (twoSidedTensorFunctor k C) assocHom
        ((Mat_.embedding _).obj P) ((Mat_.embedding _).obj Q) K Z :=
    Mat_.map_hom_ext_on_embedding
      (tensorLeft ((Mat_.embedding _).obj P ⊗ (Mat_.embedding _).obj Q) ⋙
      twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z) fun R u ↦
        (pentagon_embedding P Q R Z).comp_right _ _ assocHom_naturality_middle
          assocHom_naturality_right u
  have h₂ (P : LinearTensor k C Cᴹᵒᵖ) (N K : DeligneProduct k C Cᴹᵒᵖ) :
      Pentagon (twoSidedTensorFunctor k C) assocHom
        ((Mat_.embedding _).obj P) N K Z :=
    Mat_.map_hom_ext_on_embedding (tensorLeft ((Mat_.embedding _).obj P) ⋙ tensorRight K ⋙
      twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z) fun Q u ↦
        (h₁ P Q K).comp_middle _ _ assocHom_naturality_left
          assocHom_naturality_middle u
  exact Mat_.map_hom_ext_on_embedding (tensorRight N ⋙ tensorRight K ⋙
    twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z) fun P u ↦
      (h₂ P N K).comp_left _ _ assocHom_naturality_left u

end Naturality

/-- **The two-sided action**: the Deligne product `C ⊠ Cᴹᵒᵖ` acts on `C` from the left by
`(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`. -/
noncomputable instance twoSidedTensorAction : MonoidalLeftAction (DeligneProduct k C Cᴹᵒᵖ) C where
  actionObj M Z := ((twoSidedTensorFunctor k C).obj M).obj Z
  actionHomLeft f Z := ((twoSidedTensorFunctor k C).map f).app Z
  actionHomRight M _ _ h := ((twoSidedTensorFunctor k C).obj M).map h
  actionAssocIso M N Z := (((twoSidedTensorAssocNatIso k C).app M).app N).app Z
  actionUnitIso Z := (twoSidedTensorUnitIso k C).app Z
  id_actionHomLeft M Z := congr(($((twoSidedTensorFunctor k C).map_id M)).app Z)
  actionHom_comp f₁ f₂ g₁ g₂ := (Functor.uncurry.obj (twoSidedTensorFunctor k C)).map_comp
    (Prod.mkHom f₁ g₁) (Prod.mkHom f₂ g₂)
  actionAssocIso_hom_naturality {M M' N N' Z Z'} f g h := by
    exact assocHom_naturality f g h
  actionUnitIso_hom_naturality h := ((twoSidedTensorUnitIso k C).hom.naturality h).symm
  whiskerLeft_actionHomLeft M N N' f Z := by
    exact (Iso.eq_comp_inv ((((twoSidedTensorAssocNatIso k C).app M).app N').app Z)).2
      (assocHom_naturality_middle M f Z) |>.trans (Category.assoc _ _ _)
  whiskerRight_actionHomLeft {M M'} N f Z := by
    exact (Iso.eq_comp_inv ((((twoSidedTensorAssocNatIso k C).app M').app N).app Z)).2
      (assocHom_naturality_left f N Z) |>.trans (Category.assoc _ _ _)
  associator_actionHom M N K Z := by exact pentagon_assocHom M N K Z
  leftUnitor_actionHom M Z := twoSidedTensorFunctor_map_leftUnitor k C M Z
  rightUnitor_actionHom M Z := twoSidedTensorFunctor_map_rightUnitor k C M Z

section API

variable {k C}

/-- The object `X ⊠ Y` of the Deligne product. -/
local notation X:70 " ⊠[" k "] " Y:70 =>
  Functor.obj (Mat_.embedding (LinearTensor k _ _)) (LinearTensor.mk X Y)

/-- An object of `C ⊠ Cᴹᵒᵖ` acts through `twoSidedTensorFunctor`. -/
theorem twoSidedTensorAction_actionObj (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    M ⊙ₗ Z = ((twoSidedTensorFunctor k C).obj M).obj Z := rfl

/-- A morphism of `C ⊠ Cᴹᵒᵖ` acts through `twoSidedTensorFunctor`. -/
theorem twoSidedTensorAction_actionHomLeft {M N : DeligneProduct k C Cᴹᵒᵖ} (f : M ⟶ N) (Z : C) :
    f ⊵ₗ Z = ((twoSidedTensorFunctor k C).map f).app Z := (rfl)

/-- A morphism of `C` is acted on through `twoSidedTensorFunctor`. -/
theorem twoSidedTensorAction_actionHomRight (M : DeligneProduct k C Cᴹᵒᵖ) {Z Z' : C}
    (h : Z ⟶ Z') : M ⊴ₗ h = ((twoSidedTensorFunctor k C).obj M).map h := (rfl)

/-- The associator of the two-sided action is the comparison `twoSidedTensorAssocNatIso`. -/
theorem twoSidedTensorAction_actionAssocIso (M N : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    αₗ M N Z = (((twoSidedTensorAssocNatIso k C).app M).app N).app Z := (rfl)

/-- The unitor of the two-sided action is the comparison `twoSidedTensorUnitIso`. -/
theorem twoSidedTensorAction_actionUnitIso (Z : C) :
    λₗ[DeligneProduct k C Cᴹᵒᵖ] Z = (twoSidedTensorUnitIso k C).app Z := (rfl)

instance (M : DeligneProduct k C Cᴹᵒᵖ) : (MonoidalLeftAction.actionLeft C M).Additive :=
  inferInstanceAs ((twoSidedTensorFunctor k C).obj M).Additive

instance (M : DeligneProduct k C Cᴹᵒᵖ) : (MonoidalLeftAction.actionLeft C M).Linear k :=
  inferInstanceAs (((twoSidedTensorFunctor k C).obj M).Linear k)

instance (Z : C) : (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) Z).Additive :=
  inferInstanceAs (twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z).Additive

instance (Z : C) : (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) Z).Linear k :=
  inferInstanceAs ((twoSidedTensorFunctor k C ⋙ (evaluation C C).obj Z).Linear k)

variable (k) in
/-- A pair `X ⊠ Y` acts by tensoring with `X` on the left and with `Y` on the right. -/
noncomputable def actionObjPairIso (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    (X ⊠[k] Y) ⊙ₗ Z ≅ X ⊗ Z ⊗ unmop Y :=
  (twoSidedTensorPairIso k C X Y).app Z

/-- The comparison `actionObjPairIso` consists of the components of `twoSidedTensorPairIso`. -/
theorem actionObjPairIso_eq (X : C) (Y : Cᴹᵒᵖ) (Z : C) :
    actionObjPairIso k X Y Z = (twoSidedTensorPairIso k C X Y).app Z := (rfl)

/-- The comparison `actionObjPairIso` is natural in the two components of the pair. -/
@[reassoc]
theorem actionObjPairIso_hom_naturality {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y')
    (Z : C) :
    (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).map (LinearTensor.tmul f g) ⊵ₗ Z ≫
        (actionObjPairIso k X' Y' Z).hom =
      (actionObjPairIso k X Y Z).hom ≫ (f ⊗ₘ (Z ◁ g.unmop)) := by
  have he (X : C) (Y : Cᴹᵒᵖ) :
      (tensorEmbeddingIso k C).hom.app ⟨X, Y⟩ = (twoSidedTensorPairIso k C X Y).hom :=
    (tensorEmbeddingIso_hom_app k C ⟨X, Y⟩).trans (twoSidedTensorPairIso_hom k C X Y).symm
  have h := congr(($((tensorEmbeddingIso k C).hom.naturality
    (LinearTensor.tmul f g : (⟨X, Y⟩ : LinearTensor k C Cᴹᵒᵖ) ⟶ ⟨X', Y'⟩))).app Z)
  rw [he, he] at h
  exact h.trans (congrArg _ (twoSidedLinearTensorFunctor_map_tmul_app k C f g Z))

/-- The inverse of `actionObjPairIso` is natural in the two components of the pair. -/
@[reassoc]
theorem actionObjPairIso_inv_naturality {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y')
    (Z : C) :
    (actionObjPairIso k X Y Z).inv ≫
        (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).map (LinearTensor.tmul f g) ⊵ₗ Z =
      (f ⊗ₘ (Z ◁ g.unmop)) ≫ (actionObjPairIso k X' Y' Z).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← actionObjPairIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The comparison `actionObjPairIso` is natural in the object acted on. -/
@[reassoc]
theorem actionObjPairIso_hom_naturality_right (X : C) (Y : Cᴹᵒᵖ) {Z Z' : C} (h : Z ⟶ Z') :
    (X ⊠[k] Y) ⊴ₗ h ≫ (actionObjPairIso k X Y Z').hom =
      (actionObjPairIso k X Y Z).hom ≫ X ◁ h ▷ unmop Y :=
  (twoSidedTensorPairIso k C X Y).hom.naturality h

end API

end TauCeti.DeligneProduct
