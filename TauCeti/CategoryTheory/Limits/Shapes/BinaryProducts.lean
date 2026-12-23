/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Binary products with a terminal object and base change along projections

Mathlib's `CategoryTheory.Limits.prod.leftUnitor` and `CategoryTheory.Limits.prod.rightUnitor`
identify `⊤_ C ⨯ X` and `X ⨯ ⊤_ C` with `X` for the chosen terminal object `⊤_ C`. This file gives
the same identifications, natural in `X`, for an arbitrary terminal object `T`.

It also gives `CategoryTheory.IsPullback.of_prod_snd_with_id`, the second-factor counterpart of
Mathlib's `CategoryTheory.IsPullback.of_prod_fst_with_id`, and deduces that `(X ⨯ -)` and `(- ⨯ X)`
preserve epimorphisms whenever epimorphisms in `C` are stable under base change. Finally it relates
products to pullbacks: a triple product is a pullback of two binary products over the common factor,
and suitable functors send pullbacks to products.

## Main definitions and results

* `CategoryTheory.Limits.IsTerminal.prodRightUnitor`: the projections `X ⨯ T ⟶ X`, as a natural
  isomorphism `(- ⨯ T) ≅ 𝟭 C`.
* `CategoryTheory.Limits.IsTerminal.prodLeftUnitor`: the projections `T ⨯ X ⟶ X`, as a natural
  isomorphism `(T ⨯ -) ≅ 𝟭 C`.
* `CategoryTheory.IsPullback.of_prod_snd_with_id`: `prod.map (𝟙 X) f` is the base change of `f`
  along `prod.snd : X ⨯ B ⟶ B`.
* `CategoryTheory.Limits.preservesEpimorphisms_prod_functor_obj` and
  `CategoryTheory.Limits.preservesEpimorphisms_prod_functor_flip_obj`: `(X ⨯ -)` and `(- ⨯ X)`
  preserve epimorphisms when epimorphisms are stable under base change.
* `CategoryTheory.Limits.prod.map_epi_of_isStableUnderBaseChange`: a product of two epimorphisms is
  an epimorphism when epimorphisms are stable under base change.
* `CategoryTheory.IsPullback.prodMap`: the product of two pullback squares is a pullback square.
* `CategoryTheory.IsPullback.prod_fst_prod_lift`: the triple product `(X ⨯ Y) ⨯ Z` is the pullback
  of `X ⨯ Y` and `Y ⨯ Z` over `Y`.
* `CategoryTheory.IsPullback.isLimitBinaryFanMap`: a functor which lifts morphisms into the image of
  an object `e` and is fully faithful on the objects over `e` sends pullbacks over `e` to products.
-/

public section

noncomputable section

universe v v' u u'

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

end CategoryTheory.Limits.IsTerminal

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

/-- The triple product `(X ⨯ Y) ⨯ Z` is the pullback of `X ⨯ Y` and `Y ⨯ Z` over `Y`. -/
lemma IsPullback.prod_fst_prod_lift (X Y Z : C) [HasBinaryProduct X Y] [HasBinaryProduct Y Z]
    [HasBinaryProduct (X ⨯ Y) Z] :
    IsPullback (prod.fst : (X ⨯ Y) ⨯ Z ⟶ X ⨯ Y)
      (prod.lift (prod.fst ≫ prod.snd) prod.snd : (X ⨯ Y) ⨯ Z ⟶ Y ⨯ Z) prod.snd prod.fst where
  w := by simp
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦
    ⟨prod.lift s.fst (s.snd ≫ prod.snd), by simp, by ext <;> simp [PullbackCone.condition],
      fun {m} h₁ h₂ ↦ by
        dsimp at m h₁ h₂ ⊢
        ext1
        · simpa using h₁
        · simp [← h₂]⟩⟩

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms into `F.obj e` lift
to `E`, up to an isomorphism of the source, and that `F` is fully faithful on the objects over `e`.
Then `F` sends a pullback of `A` and `B` over `e` to a product of `F.obj A` and `F.obj B`. -/
def IsPullback.isLimitBinaryFanMap {E : Type u} [Category.{v} E] {H : Type u'} [Category.{v'} H]
    {P A B e : E} {fst : P ⟶ A} {snd : P ⟶ B} {a : A ⟶ e} {b : B ⟶ e}
    (h : IsPullback fst snd a b) (F : E ⥤ H) [(Over.post (X := e) F).EssSurj]
    [(Over.forget e ⋙ F).Full] [(Over.forget e ⋙ F).Faithful] :
    IsLimit (BinaryFan.mk (F.map fst) (F.map snd)) := by
  -- Every morphism from `W` to the image of an object over `e` comes from a morphism over `e`
  -- with source `L f`, where `f` is a fixed morphism from `W` to the image of `e`.
  let L {W : H} (f : W ⟶ F.obj e) : Over e := (Over.post F).objPreimage (Over.mk f)
  let i {W : H} (f : W ⟶ F.obj e) : F.obj (L f).left ≅ W :=
    (Over.forget _).mapIso ((Over.post F).objObjPreimageIso (Over.mk f))
  have hL {W : H} (f : W ⟶ F.obj e) {X : E} (x : X ⟶ e) (g : W ⟶ F.obj X) :
      ∃ g' : L f ⟶ Over.mk x, F.map g'.left = (i f).hom ≫ g :=
    (Over.forget e ⋙ F).map_surjective (X := L f) (Y := Over.mk x) ((i f).hom ≫ g)
  refine BinaryFan.IsLimit.mk _
    (fun {W} f g ↦ (i (f ≫ F.map a)).inv ≫ F.map (h.lift (hL (f ≫ F.map a) a f).choose.left
      (hL (f ≫ F.map a) b g).choose.left ((Over.w _).trans (Over.w _).symm)))
    (fun f g ↦ ?_) (fun f g ↦ ?_) (fun f g m hf hg ↦ ?_)
  · dsimp only [BinaryFan.mk_fst]
    rw [Category.assoc, ← F.map_comp, h.lift_fst, (hL _ a f).choose_spec, Iso.inv_hom_id_assoc]
  · dsimp only [BinaryFan.mk_snd]
    rw [Category.assoc, ← F.map_comp, h.lift_snd, (hL _ b g).choose_spec, Iso.inv_hom_id_assoc]
  · dsimp only [BinaryFan.mk_fst, BinaryFan.mk_snd] at hf hg
    obtain ⟨m', hm'⟩ := hL (f ≫ F.map a) (fst ≫ a) m
    rw [Iso.eq_inv_comp, ← hm']
    congr 1
    -- Both components are morphisms over `e`, so they are determined by their images.
    refine h.hom_ext ?_ ?_
    · rw [h.lift_fst]
      refine congrArg Over.Hom.left ((Over.forget e ⋙ F).map_injective
        (a₁ := m' ≫ Over.homMk (V := Over.mk a) fst rfl) ?_)
      simp [hm', hf, (hL (f ≫ F.map a) a f).choose_spec]
    · rw [h.lift_snd]
      refine congrArg Over.Hom.left ((Over.forget e ⋙ F).map_injective
        (a₁ := m' ≫ Over.homMk (V := Over.mk b) snd h.w.symm) ?_)
      simp [hm', hg, (hL (f ≫ F.map a) b g).choose_spec]

end CategoryTheory
