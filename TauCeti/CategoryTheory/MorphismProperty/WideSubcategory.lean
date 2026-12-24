/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Pullback squares, functors and slices of a wide subcategory

Let `P` be a multiplicative class of morphisms of a category `C`. Mathlib's
`CategoryTheory.WideSubcategory P` has the objects of `C` and the morphisms in `P`. This file
compares it with `C`: which pullback squares of `C` are pullback squares of `WideSubcategory P`,
which functors restrict to wide subcategories, and what the slices of `WideSubcategory P` are.

## Main definitions

* `CategoryTheory.WideSubcategory.map`: a functor that carries `P` into `Q` restricts to a functor
  `WideSubcategory P ⥤ WideSubcategory Q`.
* `CategoryTheory.WideSubcategory.overEquivalence`: if `P` has right cancellation, the slice of
  `WideSubcategory P` over `S` is the category `P.Over ⊤ S` of the morphisms to `S` in `P` and all
  morphisms over `S`.

## Main results

* `CategoryTheory.WideSubcategory.isPullback_of_isPullback_hom`: if `P` has right cancellation, a
  square in `WideSubcategory P` is a pullback square when it is one in `C`. More generally, the
  inclusion reflects limits of every nonempty shape.
* `CategoryTheory.WideSubcategory.exists_isPullback`: if moreover the pullback in `C` of two
  morphisms `f` and `g` of `P` exists, and `P` is stable under base change along `f`, then this
  pullback is also one in `WideSubcategory P`. So `WideSubcategory P` has pullbacks and the
  inclusion preserves them, if this holds for all such `f` and `g`.
* If `P` has right cancellation, `P.Over ⊤ S` has the limits of each connected shape that
  `WideSubcategory P` has, and the functor from `P.Over ⊤ S` to `C` preserves those that the
  inclusion of `WideSubcategory P` preserves.
-/

public section

namespace CategoryTheory.WideSubcategory

open Limits MorphismProperty

universe v₁ v₂ v₃ u₁ u₂ u₃

-- `map` and `overEquivalence` are exposed, as `wideSubcategoryInclusion` is: the types of the
-- component lemmas of the comparison isomorphisms contain the values of these functors on objects.

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

section Pullback

variable {P : MorphismProperty C} [P.IsMultiplicative] [P.HasOfPostcompProperty P]

/-- If `P` has right cancellation, the inclusion of the wide subcategory of `P` reflects limits of
every nonempty shape. -/
instance {J : Type*} [Category* J] [Nonempty J] :
    ReflectsLimitsOfShape J (wideSubcategoryInclusion P) where
  reflectsLimit := ⟨fun {c} hc ↦ by
    -- The inclusion sends a morphism of the wide subcategory to its underlying morphism `.hom`.
    refine ⟨IsLimit.ofFaithful (wideSubcategoryInclusion P) hc
      (fun s ↦ ⟨hc.lift ((wideSubcategoryInclusion P).mapCone s), ?_⟩) fun _ ↦ rfl⟩
    obtain ⟨j⟩ := ‹Nonempty J›
    have h : hc.lift ((wideSubcategoryInclusion P).mapCone s) ≫ (c.π.app j).hom = (s.π.app j).hom :=
      hc.fac _ j
    exact P.of_postcomp (W' := P) _ (c.π.app j).hom (c.π.app j).property
      (h ▸ (s.π.app j).property)⟩

/-- Let `P` have right cancellation. A square of morphisms of `P` which is a pullback square in `C`
is a pullback square in the wide subcategory of `P`. -/
theorem isPullback_of_isPullback_hom {W X Y Z : WideSubcategory P} {fst : W ⟶ X} {snd : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback fst snd f g :=
  .of_map (wideSubcategoryInclusion P) (hom_ext P h.w) h

end Pullback

section HasPullbacks

variable {P : MorphismProperty C} [P.IsMultiplicative] [P.HasOfPostcompProperty P]

/-- Let `P` have right cancellation, and let `f` and `g` be morphisms of `P` with the same target.
If their pullback in `C` exists and `P` is stable under base change along `f`, then the cospan of
`f` and `g` in the wide subcategory has a pullback square which is also a pullback square of `C`. -/
theorem exists_isPullback {X Y Z : WideSubcategory P} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f.hom g.hom] [P.IsStableUnderBaseChangeAlong f.hom] :
    ∃ (W : WideSubcategory P) (fst : W ⟶ X) (snd : W ⟶ Y), IsPullback fst snd f g ∧
      IsPullback fst.hom snd.hom f.hom g.hom := by
  have h := IsPullback.of_hasPullback f.hom g.hom
  let fst : (⟨pullback f.hom g.hom⟩ : WideSubcategory P) ⟶ X :=
    ⟨pullback.fst f.hom g.hom, P.pullback_fst _ _ g.property⟩
  let snd : (⟨pullback f.hom g.hom⟩ : WideSubcategory P) ⟶ Y :=
    ⟨pullback.snd f.hom g.hom, P.of_postcomp (W' := P) _ g.hom g.property
      (h.w ▸ P.comp_mem _ _ fst.property f.property)⟩
  exact ⟨_, fst, snd, isPullback_of_isPullback_hom h, h⟩

variable [P.HasPullbacksAgainst P] [P.IsStableUnderBaseChangeAgainst P]

/-- If moreover the pullbacks of morphisms of `P` along each other exist and are in `P`, each cospan
of the wide subcategory satisfies the conditions of
`CategoryTheory.WideSubcategory.exists_isPullback`. -/
private theorem exists_isPullback_of_hasPullbacksAgainst {X Y Z : WideSubcategory P} (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    ∃ (W : WideSubcategory P) (fst : W ⟶ X) (snd : W ⟶ Y), IsPullback fst snd f g ∧
      IsPullback fst.hom snd.hom f.hom g.hom :=
  have := hasPullback_ofHasPullbacksAgainst (P := P) (P' := P) f.property g.property
  have := IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong (P := P) f.hom f.property
  exists_isPullback f g

/-- If `P` has right cancellation, and the pullbacks of morphisms of `P` along each other exist and
are in `P`, the wide subcategory of `P` has pullbacks. -/
instance : Limits.HasPullbacks (WideSubcategory P) :=
  have {X Y Z : WideSubcategory P} {f : X ⟶ Z} {g : Y ⟶ Z} : HasLimit (cospan f g) :=
    have ⟨_, _, _, h, _⟩ := exists_isPullback_of_hasPullbacksAgainst f g
    h.hasPullback
  hasPullbacks_of_hasLimit_cospan _

/-- Under the same conditions, the inclusion of the wide subcategory preserves pullbacks. -/
instance : PreservesLimitsOfShape WalkingCospan (wideSubcategoryInclusion P) :=
  -- The inclusion sends a morphism of the wide subcategory to its underlying morphism `.hom`.
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
    exists_isPullback_of_hasPullbacksAgainst f g

end HasPullbacks

section Map

variable {P : MorphismProperty C} [P.IsMultiplicative] {Q : MorphismProperty D} [Q.IsMultiplicative]
  {R : MorphismProperty E} [R.IsMultiplicative]

/-- A functor that carries the class `P` into the class `Q` restricts to a functor of wide
subcategories. -/
@[expose, simps]
def map (F : C ⥤ D) (h : P ≤ Q.inverseImage F) : WideSubcategory P ⥤ WideSubcategory Q where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.hom, h _ f.property⟩

/-- The restriction of a functor to wide subcategories is compatible with the inclusions. -/
def mapCompInclusion (F : C ⥤ D) (h : P ≤ Q.inverseImage F) :
    map F h ⋙ wideSubcategoryInclusion Q ≅ wideSubcategoryInclusion P ⋙ F :=
  -- Both functors have the same maps by definition. `simp` does not see it, because the two
  -- identities are identities of objects that are written differently.
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem mapCompInclusion_hom_app (F : C ⥤ D) (h : P ≤ Q.inverseImage F) (X : WideSubcategory P) :
    (mapCompInclusion F h).hom.app X = 𝟙 (F.obj X.obj) :=
  (rfl)

@[simp]
theorem mapCompInclusion_inv_app (F : C ⥤ D) (h : P ≤ Q.inverseImage F) (X : WideSubcategory P) :
    (mapCompInclusion F h).inv.app X = 𝟙 (F.obj X.obj) :=
  (rfl)

/-- The identity functor restricts to the identity functor. -/
def mapId : map (𝟭 C) (le_refl P) ≅ 𝟭 (WideSubcategory P) :=
  -- The maps agree by definition, as in `mapCompInclusion`.
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem mapId_hom_app (X : WideSubcategory P) :
    (mapId (P := P)).hom.app X = 𝟙 X :=
  (rfl)

@[simp]
theorem mapId_inv_app (X : WideSubcategory P) :
    (mapId (P := P)).inv.app X = 𝟙 X :=
  (rfl)

/-- The restriction to wide subcategories is compatible with the composition of functors. -/
def mapComp (F : C ⥤ D) (G : D ⥤ E) (hF : P ≤ Q.inverseImage F) (hG : Q ≤ R.inverseImage G) :
    map (F ⋙ G) (fun _ _ f hf ↦ hG _ (hF f hf)) ≅ map F hF ⋙ map G hG :=
  -- The maps agree by definition, as in `mapCompInclusion`.
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem mapComp_hom_app (F : C ⥤ D) (G : D ⥤ E) (hF : P ≤ Q.inverseImage F)
    (hG : Q ≤ R.inverseImage G) (X : WideSubcategory P) :
    (mapComp F G hF hG).hom.app X = 𝟙 ((map F hF ⋙ map G hG).obj X) :=
  (rfl)

@[simp]
theorem mapComp_inv_app (F : C ⥤ D) (G : D ⥤ E) (hF : P ≤ Q.inverseImage F)
    (hG : Q ≤ R.inverseImage G) (X : WideSubcategory P) :
    (mapComp F G hF hG).inv.app X = 𝟙 ((map F hF ⋙ map G hG).obj X) :=
  (rfl)

end Map

section Over

variable {P : MorphismProperty C} [P.IsMultiplicative] [P.HasOfPostcompProperty P]

/-- Let `P` have right cancellation. The morphisms to `S` in `P`, with all morphisms over `S`, form
the slice over `S` of the wide subcategory of `P`. -/
@[expose, simps]
def overEquivalence (S : WideSubcategory P) : P.Over ⊤ S.obj ≌ Over S where
  functor.obj A := Over.mk (Y := ⟨A.left⟩) ⟨A.hom, A.prop⟩
  functor.map {A B} f := Over.homMk ⟨f.left, P.of_postcomp (W' := P) f.left B.hom B.prop
    (by simpa using A.prop)⟩ (hom_ext P (MorphismProperty.Over.w f))
  inverse.obj A := MorphismProperty.Over.mk ⊤ A.hom.hom A.hom.property
  inverse.map f := MorphismProperty.Over.homMk f.left.hom congr(($(Over.w f)).hom)
  unitIso := NatIso.ofComponents fun A ↦ MorphismProperty.Over.isoMk (Iso.refl _)
  counitIso := NatIso.ofComponents fun A ↦ Over.isoMk (Iso.refl _)

/-- The equivalence `CategoryTheory.WideSubcategory.overEquivalence` does not change the underlying
object of `C`. -/
def overEquivalenceFunctorCompForget (S : WideSubcategory P) :
    (overEquivalence S).functor ⋙ Over.forget S ⋙ wideSubcategoryInclusion P ≅
      MorphismProperty.Over.forget P ⊤ S.obj ⋙ Over.forget S.obj :=
  -- The maps agree by definition, as in `mapCompInclusion`.
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
theorem overEquivalenceFunctorCompForget_hom_app (S : WideSubcategory P) (A : P.Over ⊤ S.obj) :
    (overEquivalenceFunctorCompForget S).hom.app A = 𝟙 A.left :=
  (rfl)

@[simp]
theorem overEquivalenceFunctorCompForget_inv_app (S : WideSubcategory P) (A : P.Over ⊤ S.obj) :
    (overEquivalenceFunctorCompForget S).inv.app A = 𝟙 A.left :=
  (rfl)

section Limits

variable (P) (S : C) {J : Type*} [Category* J] [IsConnected J]

/-- Let `P` have right cancellation. Then `P.Over ⊤ S` has the limits of each connected shape that
the wide subcategory of `P` has, for example pullbacks. The category `C` need not have them. -/
instance [HasLimitsOfShape J (WideSubcategory P)] : HasLimitsOfShape J (P.Over ⊤ S) :=
  Adjunction.hasLimitsOfShape_of_equivalence (overEquivalence (P := P) ⟨S⟩).functor

/-- Let `P` have right cancellation. The functor from `P.Over ⊤ S` to `C` preserves the limits of
each connected shape that the inclusion of the wide subcategory of `P` preserves, for example
pullbacks. -/
instance [PreservesLimitsOfShape J (wideSubcategoryInclusion P)] :
    PreservesLimitsOfShape J (MorphismProperty.Over.forget P ⊤ S ⋙ Over.forget S) :=
  preservesLimitsOfShape_of_natIso (overEquivalenceFunctorCompForget (P := P) ⟨S⟩)

end Limits

end Over

end CategoryTheory.WideSubcategory
