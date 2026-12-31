/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Subterminal

/-!
# Binary products with a terminal object and base change along projections

Mathlib's `CategoryTheory.Limits.prod.leftUnitor` and `CategoryTheory.Limits.prod.rightUnitor`
identify `⊤_ C ⨯ X` and `X ⨯ ⊤_ C` with `X` for the chosen terminal object `⊤_ C`. This file gives
the same identifications, natural in `X`, for an arbitrary terminal object `T`.

It also gives `CategoryTheory.IsPullback.of_prod_snd_with_id`, the second-factor counterpart of
Mathlib's `CategoryTheory.IsPullback.of_prod_fst_with_id`, and deduces that `(X ⨯ -)` and `(- ⨯ X)`
preserve epimorphisms whenever epimorphisms in `C` are stable under base change.

## Main definitions and results

* `CategoryTheory.Limits.IsTerminal.prodRightUnitor`: the projections `X ⨯ T ⟶ X`, as a natural
  isomorphism `(- ⨯ T) ≅ 𝟭 C`.
* `CategoryTheory.Limits.IsTerminal.prodLeftUnitor`: the projections `T ⨯ X ⟶ X`, as a natural
  isomorphism `(T ⨯ -) ≅ 𝟭 C`.
* `CategoryTheory.Limits.IsTerminal.restrictionIso`: restriction of a presheaf by a terminal
  factor is isomorphic to the original presheaf in a category with binary products.
* `TauCeti.CategoryTheory.Limits.prod.restrictionIso`: in a category with binary products, two
  successive restrictions of a presheaf agree with restriction by the product.
* `TauCeti.CategoryTheory.Limits.prod.restrictionHom`: the map from a presheaf `P` to its
  restriction `P(Y ⨯ -)` along the projections `Y ⨯ X ⟶ X`.
* `CategoryTheory.IsPullback.of_prod_snd_with_id`: `prod.map (𝟙 X) f` is the base change of `f`
  along `prod.snd : X ⨯ B ⟶ B`.
* `CategoryTheory.Limits.preservesEpimorphisms_prod_functor_obj` and
  `CategoryTheory.Limits.preservesEpimorphisms_prod_functor_flip_obj`: `(X ⨯ -)` and `(- ⨯ X)`
  preserve epimorphisms when epimorphisms are stable under base change.
* `CategoryTheory.Limits.prod.map_epi_of_isStableUnderBaseChange`: a product of two epimorphisms is
  an epimorphism when epimorphisms are stable under base change.
* `CategoryTheory.IsPullback.prodMap`: the product of two pullback squares is a pullback square.
-/

public section

noncomputable section

universe v u

namespace CategoryTheory.Limits.IsTerminal

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {T : C} (hT : IsTerminal T)

/-- For a terminal object `T`, the projections `X ⨯ T ⟶ X` onto the first factor form a natural
isomorphism `(- ⨯ T) ≅ 𝟭 C`. -/
def prodRightUnitor : prod.functor.flip.obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ BinaryFan.rightUnitor hT (limit.isLimit (pair X T)))
    fun f ↦ prod.map_fst f (𝟙 T)

/-- The component of `prodRightUnitor` at `X` is the first projection `X ⨯ T ⟶ X`. -/
@[simp]
lemma prodRightUnitor_hom_app (X : C) : hT.prodRightUnitor.hom.app X = (prod.fst : X ⨯ T ⟶ X) := by
  rfl

/-- The inverse component of `prodRightUnitor` at `X` is `prod.lift (𝟙 X) (hT.from X)`. -/
@[simp]
lemma prodRightUnitor_inv_app (X : C) :
    hT.prodRightUnitor.inv.app X = (prod.lift (𝟙 X) (hT.from X) : X ⟶ X ⨯ T) := by
  apply (cancel_mono (hT.prodRightUnitor.hom.app X)).1
  rw [Iso.inv_hom_id_app, prodRightUnitor_hom_app]
  exact (prod.lift_fst (𝟙 X) (hT.from X)).symm

/-- For a terminal object `T`, the projections `T ⨯ X ⟶ X` onto the second factor form a natural
isomorphism `(T ⨯ -) ≅ 𝟭 C`. -/
def prodLeftUnitor : prod.functor.obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ BinaryFan.leftUnitor hT (limit.isLimit (pair T X)))
    fun f ↦ prod.map_snd (𝟙 T) f

/-- The component of `prodLeftUnitor` at `X` is the second projection `T ⨯ X ⟶ X`. -/
@[simp]
lemma prodLeftUnitor_hom_app (X : C) : hT.prodLeftUnitor.hom.app X = (prod.snd : T ⨯ X ⟶ X) := by
  rfl

/-- The inverse component of `prodLeftUnitor` at `X` is `prod.lift (hT.from X) (𝟙 X)`. -/
@[simp]
lemma prodLeftUnitor_inv_app (X : C) :
    hT.prodLeftUnitor.inv.app X = (prod.lift (hT.from X) (𝟙 X) : X ⟶ T ⨯ X) := by
  apply (cancel_mono (hT.prodLeftUnitor.hom.app X)).1
  rw [Iso.inv_hom_id_app, prodLeftUnitor_hom_app]
  exact (prod.lift_snd (hT.from X) (𝟙 X)).symm

variable {A : Type*} [Category* A] (P : Cᵒᵖ ⥤ A)

/-- Restricting a presheaf by a terminal factor gives back the original presheaf. -/
def restrictionIso : (prod.functor.obj T).op ⋙ P ≅ P :=
  -- The opposite of the identity composed with P is definitionally P.
  (Functor.isoWhiskerRight (NatIso.op hT.prodLeftUnitor) P).symm

/-- The forward map is induced by the inverse of the second projection. -/
@[simp]
lemma restrictionIso_hom_app (X : Cᵒᵖ) :
    (hT.restrictionIso P).hom.app X = P.map (prod.lift (hT.from X.unop) (𝟙 X.unop)).op := by
  -- Whiskering an opposite transformation applies P to its opposite components.
  exact congrArg (fun f : X.unop ⟶ T ⨯ X.unop ↦ P.map f.op) (hT.prodLeftUnitor_inv_app _)

/-- The inverse map is induced by the second projection. -/
@[simp]
lemma restrictionIso_inv_app (X : Cᵒᵖ) :
    (hT.restrictionIso P).inv.app X = P.map (prod.snd : T ⨯ X.unop ⟶ X.unop).op := by
  rfl

end CategoryTheory.Limits.IsTerminal

namespace TauCeti.CategoryTheory.Limits.prod

open _root_.CategoryTheory _root_.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {A : Type*} [Category* A]
  (Y Z : C) (P : Cᵒᵖ ⥤ A)

/-- Restricting a presheaf by `Y` and then by `Z` agrees with restriction by `Y ⨯ Z`. -/
def restrictionIso : (prod.functor.obj Z).op ⋙ (prod.functor.obj Y).op ⋙ P ≅
    (prod.functor.obj (Y ⨯ Z)).op ⋙ P :=
  -- Opposites preserve composition and functor composition associates by definition.
  Functor.isoWhiskerRight (NatIso.op (prod.functorLeftComp Y Z)) P

/-- The forward map is induced by the product associator. -/
@[simp]
lemma restrictionIso_hom_app (X : Cᵒᵖ) :
    (restrictionIso Y Z P).hom.app X = P.map (prod.associator Y Z X.unop).hom.op := by
  rfl

/-- The inverse map is induced by the inverse product associator. -/
@[simp]
lemma restrictionIso_inv_app (X : Cᵒᵖ) :
    (restrictionIso Y Z P).inv.app X = P.map (prod.associator Y Z X.unop).inv.op := by
  rfl

/-- The map from a presheaf `P` to its restriction `P(Y ⨯ -)`, given by the projections
`Y ⨯ X ⟶ X`. For a presheaf on the opens of a space it restricts sections over `X` to `Y ⊓ X`. -/
def restrictionHom : P ⟶ (prod.functor.obj Y).op ⋙ P where
  app X := P.map (prod.snd : Y ⨯ X.unop ⟶ X.unop).op
  naturality _ _ f := by
    simp only [Functor.comp_map, ← P.map_comp]
    exact P.congr_map (Quiver.Hom.unop_inj (by simp))

/-- The components of `restrictionHom` are induced by the second projections. -/
@[simp]
lemma restrictionHom_app (X : Cᵒᵖ) :
    (restrictionHom Y P).app X = P.map (prod.snd : Y ⨯ X.unop ⟶ X.unop).op := by
  rfl

variable {Y Z} in
/-- Restricting to `P(Z ⨯ -)` and then along a morphism `Y ⟶ Z` is restricting to `P(Y ⨯ -)`. -/
@[reassoc (attr := simp)]
lemma restrictionHom_comp_whiskerRight (h : Y ⟶ Z) :
    restrictionHom Z P ≫ Functor.whiskerRight (NatTrans.op (prod.functor.map h)) P =
      restrictionHom Y P := by
  ext X
  simp [← P.map_comp, ← op_comp]

variable {P} in
/-- `restrictionHom` is natural in the presheaf. -/
@[reassoc]
lemma restrictionHom_naturality {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) :
    α ≫ restrictionHom Y Q =
      restrictionHom Y P ≫ Functor.whiskerLeft (prod.functor.obj Y).op α := by
  ext X
  simp

/-- The components of the map from a presheaf `P` to a product of restrictions `P(Y i ⨯ -)` are
induced by the second projections. -/
@[reassoc (attr := simp)]
lemma piLift_restrictionHom_app_comp_π {ι : Type*} (Y : ι → C)
    [HasProduct fun i ↦ (prod.functor.obj (Y i)).op ⋙ P] (X : Cᵒᵖ) (i : ι) :
    (Pi.lift fun i ↦ restrictionHom (Y i) P).app X ≫
        (Pi.π (fun i ↦ (prod.functor.obj (Y i)).op ⋙ P) i).app X =
      P.map (prod.snd : Y i ⨯ X.unop ⟶ X.unop).op := by
  rw [← NatTrans.comp_app, Pi.lift_comp_π, restrictionHom_app]

/-- For a presheaf `P` of sets with structure, the component at `i` of the restrictions of a section
`x` to the products `Y i ⨯ X` is its restriction along the second projection. -/
@[simp]
lemma piLift_restrictionHom_app_π_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA] {ι : Type*} (Y : ι → C)
    [HasProduct fun i ↦ (prod.functor.obj (Y i)).op ⋙ P] (X : Cᵒᵖ) (i : ι)
    (x : ToType (P.obj X)) :
    (Pi.π (fun i ↦ (prod.functor.obj (Y i)).op ⋙ P) i).app X
        ((Pi.lift fun i ↦ restrictionHom (Y i) P).app X x) =
      P.map (prod.snd : Y i ⨯ X.unop ⟶ X.unop).op x := by
  rw [← ConcreteCategory.comp_apply, piLift_restrictionHom_app_comp_π]

/-- For a subterminal object `Y`, such as any object of a thin category
(`CategoryTheory.isSubterminal_of_isThin`), `restrictionHom Y P` is invertible over the objects `X`
with a morphism to `Y`: these satisfy `Y ⨯ X ≅ X`. -/
lemma isIso_restrictionHom_app {Y X : C} (hY : IsSubterminal Y) (f : X ⟶ Y) :
    IsIso ((restrictionHom Y P).app (Opposite.op X)) := by
  have : IsIso (prod.snd : Y ⨯ X ⟶ X) :=
    ⟨prod.lift f (𝟙 X), prod.hom_ext (hY _ _) (by simp), prod.lift_snd _ _⟩
  rw [restrictionHom_app]
  infer_instance

end TauCeti.CategoryTheory.Limits.prod

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- For any object `X` and morphism `f : A ⟶ B`, `prod.map (𝟙 X) f : X ⨯ A ⟶ X ⨯ B` is the base
change of `f` along `prod.snd : X ⨯ B ⟶ B`. This is the second-factor counterpart of
`CategoryTheory.IsPullback.of_prod_fst_with_id`. -/
lemma IsPullback.of_prod_snd_with_id {A B : C} (X : C) (f : A ⟶ B) [HasBinaryProduct X A]
    [HasBinaryProduct X B] :
    IsPullback prod.snd (prod.map (𝟙 X) f) f prod.snd where
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦
    ⟨prod.lift (s.snd ≫ prod.fst) s.fst, by simp, by ext <;> simp [PullbackCone.condition],
      fun {m} h₁ h₂ ↦ by
        dsimp at m h₁ h₂ ⊢
        ext
        · simp [← h₂]
        · simpa using h₁⟩⟩

namespace Limits

/-- In a category with binary products whose epimorphisms are stable under base change, taking the
binary product `X ⨯ -` on the left preserves epimorphisms. -/
instance preservesEpimorphisms_prod_functor_obj [HasBinaryProducts C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] (X : C) :
    (prod.functor.obj X).PreservesEpimorphisms where
  preserves f _ := MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
    (IsPullback.of_prod_snd_with_id X f) ‹_›

/-- In a category with binary products whose epimorphisms are stable under base change, taking the
binary product `- ⨯ X` on the right preserves epimorphisms. -/
instance preservesEpimorphisms_prod_functor_flip_obj [HasBinaryProducts C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] (X : C) :
    (prod.functor.flip.obj X).PreservesEpimorphisms where
  preserves f _ := MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
    (IsPullback.of_prod_fst_with_id f X) ‹_›

end Limits

/-- In a category with binary products whose epimorphisms are stable under base change, a product
of two epimorphisms is an epimorphism. -/
instance Limits.prod.map_epi_of_isStableUnderBaseChange [HasBinaryProducts C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange] {A B A' B' : C} (f : A ⟶ B)
    (g : A' ⟶ B') [Epi f] [Epi g] : Epi (prod.map f g) := by
  have h₁ : Epi (prod.map f (𝟙 A')) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
      (IsPullback.of_prod_fst_with_id f A') ‹_›
  have h₂ : Epi (prod.map (𝟙 B) g) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.epimorphisms C)
      (IsPullback.of_prod_snd_with_id B g) ‹_›
  simpa using epi_comp (prod.map f (𝟙 A')) (prod.map (𝟙 B) g)

/-- The product of two pullback squares is a pullback square. In particular the product of two
kernel pairs is the kernel pair of the product of the two morphisms. -/
theorem IsPullback.prodMap {W X Y Z W' X' Y' Z' : C} [HasBinaryProduct W W']
    [HasBinaryProduct X X'] [HasBinaryProduct Y Y'] [HasBinaryProduct Z Z'] {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g') :
    IsPullback (prod.map a a') (prod.map b b') (prod.map f f') (prod.map g g') := by
  refine IsPullback.mk' ?_ ?_ ?_
  · ext <;> simp [h.w, h'.w]
  · intro T φ φ' h₁ h₂
    have e₁ := congrArg (· ≫ prod.fst) h₁
    have e₂ := congrArg (· ≫ prod.snd) h₁
    have e₃ := congrArg (· ≫ prod.fst) h₂
    have e₄ := congrArg (· ≫ prod.snd) h₂
    simp only [Category.assoc, prod.map_fst, prod.map_snd] at e₁ e₂ e₃ e₄
    apply prod.hom_ext
    · exact IsPullback.hom_ext h (by simpa using e₁) (by simpa using e₃)
    · exact IsPullback.hom_ext h' (by simpa using e₂) (by simpa using e₄)
  · intro T x y hxy
    have h₁ : (x ≫ prod.fst) ≫ f = (y ≫ prod.fst) ≫ g := by
      simpa using congrArg (· ≫ prod.fst) hxy
    have h₂ : (x ≫ prod.snd) ≫ f' = (y ≫ prod.snd) ≫ g' := by
      simpa using congrArg (· ≫ prod.snd) hxy
    refine ⟨prod.lift (h.lift _ _ h₁) (h'.lift _ _ h₂), ?_, ?_⟩
    · ext <;> simp
    · ext <;> simp

end CategoryTheory
