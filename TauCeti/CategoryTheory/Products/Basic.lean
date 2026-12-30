/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Basic structures on product categories

This file supplies componentwise smallness, countability, zero morphisms, and zero objects for
Cartesian product categories. These structures let additive constructions and invariants apply to
products. An object of a product category is zero exactly when both components are
(`CategoryTheory.Prod.isZero_iff`).

It also shows that pushout and pullback squares in a product category are detected
componentwise: a square in `C × D` is a pushout (resp. pullback) exactly when both of its
projected squares are (`CategoryTheory.IsPushout.fst`, `CategoryTheory.IsPushout.snd`,
`CategoryTheory.IsPushout.prod`, and their pullback counterparts). Epimorphisms and monomorphisms
in `C × D` are likewise characterized componentwise (`CategoryTheory.Prod.epi_iff`,
`CategoryTheory.Prod.mono_iff`), and the projections `Prod.fst C D` and `Prod.snd C D` preserve
epimorphisms, monomorphisms, limits of arbitrary size, and colimits of arbitrary size. They also
jointly reflect colimits (`CategoryTheory.Limits.Cocone.isColimitOfProd`), so a product category has
the colimits that both factors have, and a functor into `C × D` preserves the colimits that both of
its components preserve (`CategoryTheory.Functor.preservesColimitsOfShape_prod'`); so does a product
of two functors (`CategoryTheory.Functor.preservesColimitsOfShape_prod`).

Products of natural transformations compose componentwise
(`CategoryTheory.NatTrans.prod_comp_prod`).

Finally, an isomorphism of pairs is a pair of isomorphisms (`CategoryTheory.Prod.isoEquiv`), so
the automorphism group of a pair `(x, y)` has cardinality `#Aut x * #Aut y`
(`TauCeti.natCard_aut_prod`).
-/

public section

open CategoryTheory

namespace TauCeti

open Limits ZeroObject

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Zero morphisms in a product category are computed componentwise. -/
instance instHasZeroMorphismsProd [HasZeroMorphisms C] [HasZeroMorphisms D] :
    HasZeroMorphisms (C × D) where
  zero := fun X Y => ⟨⟨0, 0⟩⟩
  comp_zero _ _ := by ext <;> simp
  zero_comp _ _ _ _ := by ext <;> simp

/-- The product of essentially small categories is essentially small. -/
noncomputable instance [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    EssentiallySmall.{max w₁ w₂} (C × D) :=
  EssentiallySmall.mk' ((equivSmallModel C).prod (equivSmallModel D))

/-- A product of countable categories is countable. -/
instance instCountableCategoryProd [CountableCategory C] [CountableCategory D] :
    CountableCategory (C × D) where
  countableHom X Y := Function.Injective.countable (f := fun f : X ⟶ Y ↦ (f.1, f.2))
    (fun _ _ h ↦ Prod.hom_ext (congrArg _root_.Prod.fst h) (congrArg _root_.Prod.snd h))

end TauCeti

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A A' B B' : C × D} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}

namespace IsPushout

/-- The first projection of a pushout square in a product category is a pushout square. -/
theorem fst (sq : IsPushout g f f' g') : IsPushout g.1 f.1 f'.1 g'.1 := by
  refine IsPushout.mk' (congrArg _root_.Prod.fst sq.w) ?_ ?_
  · intro T φ φ' h₁ h₂
    have h := sq.hom_ext (k := ((φ, 𝟙 B'.2) : B' ⟶ (T, B'.2))) (l := (φ', 𝟙 B'.2))
      (Prod.hom_ext h₁ rfl) (Prod.hom_ext h₂ rfl)
    exact congrArg _root_.Prod.fst h
  · intro T a b h
    have hab : g ≫ ((a, f'.2) : B ⟶ (T, B'.2)) = f ≫ ((b, g'.2) : A' ⟶ (T, B'.2)) :=
      Prod.hom_ext h (by simpa using congrArg _root_.Prod.snd sq.w)
    exact ⟨(sq.desc _ _ hab).1, congrArg _root_.Prod.fst (sq.inl_desc _ _ hab),
      congrArg _root_.Prod.fst (sq.inr_desc _ _ hab)⟩

/-- The second projection of a pushout square in a product category is a pushout square. -/
theorem snd (sq : IsPushout g f f' g') : IsPushout g.2 f.2 f'.2 g'.2 :=
  -- `Prod.swap C D` sends a morphism `(a, b)` to `(b, a)` by definition, so the first
  -- projection of the swapped square is the second projection of `sq`.
  (sq.map (Prod.swap C D)).fst

/-- A square in a product category whose two projections are pushout squares is a pushout
square. -/
theorem prod (h₁ : IsPushout g.1 f.1 f'.1 g'.1) (h₂ : IsPushout g.2 f.2 f'.2 g'.2) :
    IsPushout g f f' g' := by
  refine IsPushout.mk' (Prod.hom_ext h₁.w h₂.w) ?_ ?_
  · intro T φ φ' h₁' h₂'
    exact Prod.hom_ext
      (h₁.hom_ext (congrArg _root_.Prod.fst h₁') (congrArg _root_.Prod.fst h₂'))
      (h₂.hom_ext (congrArg _root_.Prod.snd h₁') (congrArg _root_.Prod.snd h₂'))
  · intro T a b h
    exact ⟨(h₁.desc a.1 b.1 (congrArg _root_.Prod.fst h),
        h₂.desc a.2 b.2 (congrArg _root_.Prod.snd h)),
      Prod.hom_ext (h₁.inl_desc _ _ _) (h₂.inl_desc _ _ _),
      Prod.hom_ext (h₁.inr_desc _ _ _) (h₂.inr_desc _ _ _)⟩

end IsPushout

namespace IsPullback

/-- The first projection of a pullback square in a product category is a pullback square. -/
theorem fst (sq : IsPullback f g g' f') : IsPullback f.1 g.1 g'.1 f'.1 := by
  refine IsPullback.mk' (congrArg _root_.Prod.fst sq.w) ?_ ?_
  · intro T φ φ' h₁ h₂
    have h := sq.hom_ext (k := ((φ, 𝟙 A.2) : (T, A.2) ⟶ A)) (l := (φ', 𝟙 A.2))
      (Prod.hom_ext h₁ rfl) (Prod.hom_ext h₂ rfl)
    exact congrArg _root_.Prod.fst h
  · intro T a b h
    have hab : ((a, f.2) : (T, A.2) ⟶ A') ≫ g' = ((b, g.2) : (T, A.2) ⟶ B) ≫ f' :=
      Prod.hom_ext h (by simpa using congrArg _root_.Prod.snd sq.w)
    exact ⟨(sq.lift _ _ hab).1, congrArg _root_.Prod.fst (sq.lift_fst _ _ hab),
      congrArg _root_.Prod.fst (sq.lift_snd _ _ hab)⟩

/-- The second projection of a pullback square in a product category is a pullback square. -/
theorem snd (sq : IsPullback f g g' f') : IsPullback f.2 g.2 g'.2 f'.2 :=
  -- `Prod.swap C D` sends a morphism `(a, b)` to `(b, a)` by definition, so the first
  -- projection of the swapped square is the second projection of `sq`.
  (sq.map (Prod.swap C D)).fst

/-- A square in a product category whose two projections are pullback squares is a pullback
square. -/
theorem prod (h₁ : IsPullback f.1 g.1 g'.1 f'.1) (h₂ : IsPullback f.2 g.2 g'.2 f'.2) :
    IsPullback f g g' f' := by
  refine IsPullback.mk' (Prod.hom_ext h₁.w h₂.w) ?_ ?_
  · intro T φ φ' h₁' h₂'
    exact Prod.hom_ext
      (h₁.hom_ext (congrArg _root_.Prod.fst h₁') (congrArg _root_.Prod.fst h₂'))
      (h₂.hom_ext (congrArg _root_.Prod.snd h₁') (congrArg _root_.Prod.snd h₂'))
  · intro T a b h
    exact ⟨(h₁.lift a.1 b.1 (congrArg _root_.Prod.fst h),
        h₂.lift a.2 b.2 (congrArg _root_.Prod.snd h)),
      Prod.hom_ext (h₁.lift_fst _ _ _) (h₂.lift_fst _ _ _),
      Prod.hom_ext (h₁.lift_snd _ _ _) (h₂.lift_snd _ _ _)⟩

end IsPullback

namespace Prod

/-- The first projection is essentially surjective when the second factor is inhabited. -/
instance essSurj_fst [Nonempty D] : (Prod.fst C D).EssSurj :=
  (Prod.fst C D).essSurj_of_surj _root_.Prod.fst_surjective

/-- The second projection is essentially surjective when the first factor is inhabited. -/
instance essSurj_snd [Nonempty C] : (Prod.snd C D).EssSurj :=
  (Prod.snd C D).essSurj_of_surj _root_.Prod.snd_surjective

universe w w'

/-- Precomposing `ψ × 𝟭` with `Prod.sectR l D` agrees with `Prod.sectR (ψ.obj l) D` on arrows. -/
lemma sectR_comp_prod_id_map {Λ : Type*} [Category* Λ] (ψ : Λ ⥤ C)
    (l : Λ) {a b : D} (f : a ⟶ b) :
    (Prod.sectR l D ⋙ ψ.prod (𝟭 D)).map f = (Prod.sectR (ψ.obj l) D).map f :=
  Prod.hom_ext (ψ.map_id l) rfl

/-- Precomposing `ψ × 𝟭` with `Prod.sectR l D` equals `Prod.sectR (ψ.obj l) D`. -/
lemma sectR_comp_prod_id_eq {Λ : Type*} [Category* Λ] (ψ : Λ ⥤ C)
    (l : Λ) :
    Prod.sectR l D ⋙ ψ.prod (𝟭 D) = Prod.sectR (ψ.obj l) D :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (Prod.sectR_comp_prod_id_map ψ l f))

/-- A morphism in a Cartesian product of categories is an epimorphism if and only if both of its
components are epimorphisms. -/
theorem epi_iff {X Y : C × D} (f : X ⟶ Y) : Epi f ↔ Epi f.1 ∧ Epi f.2 := by
  refine ⟨fun hf ↦ ⟨⟨fun g₁ g₂ h ↦ ?_⟩, ⟨fun g₁ g₂ h ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun g₁ g₂ h ↦ Prod.hom_ext
      ((cancel_epi f.1).1 (congrArg _root_.Prod.fst h))
      ((cancel_epi f.2).1 (congrArg _root_.Prod.snd h))⟩⟩
  · have h' : f ≫ (g₁ ×ₘ 𝟙 Y.2) = f ≫ (g₂ ×ₘ 𝟙 Y.2) := Prod.hom_ext h rfl
    exact congrArg _root_.Prod.fst ((cancel_epi f).1 h')
  · have h' : f ≫ (𝟙 Y.1 ×ₘ g₁) = f ≫ (𝟙 Y.1 ×ₘ g₂) := Prod.hom_ext rfl h
    exact congrArg _root_.Prod.snd ((cancel_epi f).1 h')

/-- A morphism in a Cartesian product of categories is a monomorphism if and only if both of its
components are monomorphisms. -/
theorem mono_iff {X Y : C × D} (f : X ⟶ Y) : Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  refine ⟨fun hf ↦ ⟨⟨fun g₁ g₂ h ↦ ?_⟩, ⟨fun g₁ g₂ h ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun g₁ g₂ h ↦ Prod.hom_ext
      ((cancel_mono f.1).1 (congrArg _root_.Prod.fst h))
      ((cancel_mono f.2).1 (congrArg _root_.Prod.snd h))⟩⟩
  · have h' : (g₁ ×ₘ 𝟙 X.2) ≫ f = (g₂ ×ₘ 𝟙 X.2) ≫ f := Prod.hom_ext h rfl
    exact congrArg _root_.Prod.fst ((cancel_mono f).1 h')
  · have h' : (𝟙 X.1 ×ₘ g₁) ≫ f = (𝟙 X.1 ×ₘ g₂) ≫ f := Prod.hom_ext rfl h
    exact congrArg _root_.Prod.snd ((cancel_mono f).1 h')

/-- The first projection `C × D ⥤ C` preserves epimorphisms. -/
instance preservesEpimorphisms_fst : (Prod.fst C D).PreservesEpimorphisms where
  preserves f _ := ((epi_iff f).1 ‹_›).1

/-- The second projection `C × D ⥤ D` preserves epimorphisms. -/
instance preservesEpimorphisms_snd : (Prod.snd C D).PreservesEpimorphisms where
  preserves f _ := ((epi_iff f).1 ‹_›).2

/-- The first projection `C × D ⥤ C` preserves monomorphisms. -/
instance preservesMonomorphisms_fst : (Prod.fst C D).PreservesMonomorphisms where
  preserves f _ := ((mono_iff f).1 ‹_›).1

/-- The second projection `C × D ⥤ D` preserves monomorphisms. -/
instance preservesMonomorphisms_snd : (Prod.snd C D).PreservesMonomorphisms where
  preserves f _ := ((mono_iff f).1 ‹_›).2

/-- The first projection `C × D ⥤ C` preserves limits of any size. -/
instance preservesLimitsOfSize_fst : Limits.PreservesLimitsOfSize.{w', w} (Prod.fst C D) where
  preservesLimitsOfShape {_} _ :=
    { preservesLimit {F} := ⟨fun {c} hc ↦
        let cone (s : Limits.Cone (F ⋙ Prod.fst C D)) : Limits.Cone F :=
          { pt := (s.pt, c.pt.2)
            π :=
              { app k := s.π.app k ×ₘ (c.π.app k).2
                naturality _ _ u :=
                  Prod.hom_ext (s.π.naturality u) (((Prod.snd C D).mapCone c).π.naturality u) } }
        ⟨{ lift s := (hc.lift (cone s)).1
           fac s k := congrArg _root_.Prod.fst (hc.fac (cone s) k)
           uniq s m hm := congrArg _root_.Prod.fst <|
             hc.uniq (cone s) (m ×ₘ 𝟙 c.pt.2) fun k ↦
               Prod.hom_ext (hm k) (Category.id_comp _) }⟩⟩ }

/-- The second projection `C × D ⥤ D` preserves limits of any size. -/
instance preservesLimitsOfSize_snd : Limits.PreservesLimitsOfSize.{w', w} (Prod.snd C D) :=
  Limits.preservesLimits_of_natIso (F := Prod.swap C D ⋙ Prod.fst D C)
    (NatIso.ofComponents fun _ ↦ Iso.refl _)

/-- The first projection `C × D ⥤ C` preserves colimits of any size. -/
instance preservesColimitsOfSize_fst : Limits.PreservesColimitsOfSize.{w', w} (Prod.fst C D) where
  preservesColimitsOfShape {_} _ :=
    { preservesColimit {F} := ⟨fun {c} hc ↦
        let cocone (s : Limits.Cocone (F ⋙ Prod.fst C D)) : Limits.Cocone F :=
          { pt := (s.pt, c.pt.2)
            ι :=
              { app k := s.ι.app k ×ₘ (c.ι.app k).2
                naturality _ _ u :=
                  Prod.hom_ext (s.ι.naturality u) (((Prod.snd C D).mapCocone c).ι.naturality u) } }
        ⟨{ desc s := (hc.desc (cocone s)).1
           fac s k := congrArg _root_.Prod.fst (hc.fac (cocone s) k)
           uniq s m hm := congrArg _root_.Prod.fst <|
             hc.uniq (cocone s) (m ×ₘ 𝟙 c.pt.2) fun k ↦
               Prod.hom_ext (hm k) (Category.comp_id _) }⟩⟩ }

/-- The second projection `C × D ⥤ D` preserves colimits of any size. -/
instance preservesColimitsOfSize_snd : Limits.PreservesColimitsOfSize.{w', w} (Prod.snd C D) :=
  Limits.preservesColimits_of_natIso (F := Prod.swap C D ⋙ Prod.fst D C)
    (NatIso.ofComponents fun _ ↦ Iso.refl _)

open Limits

/-- A pair is zero precisely when each of its coordinates is zero. -/
@[simp] theorem isZero_iff (X : C × D) : IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  constructor
  · intro h
    -- Both projections preserve the empty limit and colimit.
    constructor
    · exact {
        unique_to Y := ⟨isInitialEquivUnique _ _ (h.isInitial.isInitialObj (fst C D) X) Y⟩
        unique_from Y := ⟨isTerminalEquivUnique _ _ (h.isTerminal.isTerminalObj (fst C D) X) Y⟩ }
    · exact {
        unique_to Y := ⟨isInitialEquivUnique _ _ (h.isInitial.isInitialObj (snd C D) X) Y⟩
        unique_from Y := ⟨isTerminalEquivUnique _ _ (h.isTerminal.isTerminalObj (snd C D) X) Y⟩ }
  · rintro ⟨h, k⟩
    -- Product homs are definitionally pairs. Forgetting their unique second entry
    -- identifies them with the homs in the first category.
    have pair {P : Type v₁} {Q : Type v₂} (hp : Nonempty (Unique P)) (hq : Nonempty (Unique Q)) :
        Nonempty (Unique (P × Q)) := by
      obtain ⟨u⟩ := hq
      exact (Equiv.prodUnique P Q).uniqueCongr.nonempty_congr.mpr hp
    exact {
      unique_to Y := pair (h.unique_to Y.1) (k.unique_to Y.2)
      unique_from Y := pair (h.unique_from Y.1) (k.unique_from Y.2) }

end Prod

/-- The two projections jointly reflect colimits: a cocone in a product of two categories is a
colimit as soon as both of its projections are. This is the binary analogue of
`CategoryTheory.Limits.Cocone.isColimitOfPiEval`. -/
def Limits.Cocone.isColimitOfProd {J : Type*} [Category* J] {F : J ⥤ C × D} (c : Limits.Cocone F)
    (h₁ : Limits.IsColimit ((Prod.fst C D).mapCocone c))
    (h₂ : Limits.IsColimit ((Prod.snd C D).mapCocone c)) : Limits.IsColimit c where
  desc s := Prod.mkHom (h₁.desc ((Prod.fst C D).mapCocone s))
    (h₂.desc ((Prod.snd C D).mapCocone s))
  fac s j := Prod.hom_ext (h₁.fac ((Prod.fst C D).mapCocone s) j)
    (h₂.fac ((Prod.snd C D).mapCocone s) j)
  uniq s m hm := Prod.hom_ext
    (h₁.uniq ((Prod.fst C D).mapCocone s) m.1 fun j ↦ congrArg _root_.Prod.fst (hm j))
    (h₂.uniq ((Prod.snd C D).mapCocone s) m.2 fun j ↦ congrArg _root_.Prod.snd (hm j))

section Colimits

open Limits

namespace Prod

variable {A C : Type*} [Category* A] [Category* C] {J : Type*} [Category* J] {D : J ⥤ A × C}

/-- Assemble cocones over the two components of a diagram into a cocone in the product category.
This is the binary analogue of `CategoryTheory.Pi.coconeOfCoconeCompEval`. -/
@[expose] def coconeOfCoconeCompFstSnd (c₁ : Cocone (D ⋙ Prod.fst A C))
    (c₂ : Cocone (D ⋙ Prod.snd A C)) : Cocone D where
  pt := (c₁.pt, c₂.pt)
  ι :=
    { app := fun j => Prod.mkHom (c₁.ι.app j) (c₂.ι.app j)
      naturality := fun _ _ f => Prod.hom_ext (c₁.ι.naturality f) (c₂.ι.naturality f) }

@[simp] lemma coconeOfCoconeCompFstSnd_pt (c₁ : Cocone (D ⋙ Prod.fst A C))
    (c₂ : Cocone (D ⋙ Prod.snd A C)) : (coconeOfCoconeCompFstSnd c₁ c₂).pt = (c₁.pt, c₂.pt) :=
  rfl

@[simp] lemma coconeOfCoconeCompFstSnd_ι_app (c₁ : Cocone (D ⋙ Prod.fst A C))
    (c₂ : Cocone (D ⋙ Prod.snd A C)) (j : J) :
    (coconeOfCoconeCompFstSnd c₁ c₂).ι.app j = Prod.mkHom (c₁.ι.app j) (c₂.ι.app j) :=
  rfl

/-- The cocone assembled from colimit cocones of both components is a colimit cocone. -/
def isColimitCoconeOfCoconeCompFstSnd {c₁ : Cocone (D ⋙ Prod.fst A C)}
    {c₂ : Cocone (D ⋙ Prod.snd A C)} (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) :
    IsColimit (coconeOfCoconeCompFstSnd c₁ c₂) :=
  -- The two projections of the assembled cocone are by definition `c₁` and `c₂`.
  (coconeOfCoconeCompFstSnd c₁ c₂).isColimitOfProd h₁ h₂

end Prod

/-- A diagram in a binary product of categories has a colimit if both of its components do; the
colimit is computed componentwise, see `CategoryTheory.Limits.Cocone.isColimitOfProd`. -/
theorem Prod.hasColimit_of_hasColimit_comp_fst_of_hasColimit_comp_snd
    {A C : Type*} [Category* A] [Category* C]
    {J : Type*} [Category* J] (D : J ⥤ A × C)
    [HasColimit (D ⋙ Prod.fst A C)] [HasColimit (D ⋙ Prod.snd A C)] : HasColimit D :=
  HasColimit.mk
    { cocone := Prod.coconeOfCoconeCompFstSnd (colimit.cocone _) (colimit.cocone _)
      isColimit := Prod.isColimitCoconeOfCoconeCompFstSnd (colimit.isColimit _)
        (colimit.isColimit _) }

/-- A binary product of categories with colimits of shape `J` has such colimits. -/
instance hasColimitsOfShape_prod {A C : Type*} [Category* A] [Category* C]
    (J : Type*) [Category* J] [HasColimitsOfShape J A] [HasColimitsOfShape J C] :
    HasColimitsOfShape J (A × C) :=
  ⟨fun D => Prod.hasColimit_of_hasColimit_comp_fst_of_hasColimit_comp_snd D⟩

/-- A functor into a binary product preserves colimits of a given shape when both components
do. -/
instance Functor.preservesColimitsOfShape_prod'
    {K A C : Type*} [Category* K] [Category* A] [Category* C]
    (F : K ⥤ A) (G : K ⥤ C) (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (F.prod' G) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  -- By definition of `Functor.prod'`, the projections of `(F.prod' G).mapCocone c` are
  -- `F.mapCocone c` and `G.mapCocone c`.
  exact ⟨((F.prod' G).mapCocone c).isColimitOfProd (isColimitOfPreserves F hc)
    (isColimitOfPreserves G hc)⟩

/-- The product `K × L ⥤ A × C` of two functors that preserve colimits of a given shape preserves
them as well. -/
instance Functor.preservesColimitsOfShape_prod
    {K L A C : Type*} [Category* K] [Category* L] [Category* A] [Category* C]
    (F : K ⥤ A) (G : L ⥤ C) (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (F.prod G) :=
  -- By definition `F.prod G` is the functor with components `Prod.fst K L ⋙ F` and
  -- `Prod.snd K L ⋙ G`.
  inferInstanceAs (PreservesColimitsOfShape J ((Prod.fst K L ⋙ F).prod' (Prod.snd K L ⋙ G)))

end Colimits

end CategoryTheory

namespace TauCeti

open Limits ZeroObject

variable {C D : Type*} [Category* C] [Category* D]

/-- A pair of zero objects is a zero object of the product category. -/
instance [HasZeroObject C] [HasZeroObject D] : HasZeroObject (C × D) where
  zero := ⟨(0, 0), (Prod.isZero_iff _).2 ⟨isZero_zero C, isZero_zero D⟩⟩

end TauCeti

namespace CategoryTheory.NatTrans

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- Products of natural transformations compose componentwise. -/
@[reassoc (attr := simp)]
lemma prod_comp_prod {F G K : A ⥤ B} {F' G' K' : C ⥤ D} (α : F ⟶ G) (β : G ⟶ K)
    (α' : F' ⟶ G') (β' : G' ⟶ K') :
    NatTrans.prod α α' ≫ NatTrans.prod β β' = NatTrans.prod (α ≫ β) (α' ≫ β') :=
  (rfl)

end CategoryTheory.NatTrans

namespace CategoryTheory.Prod

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- An isomorphism between pairs of objects of a product category is a pair of isomorphisms. -/
def isoEquiv {x x' : C} {y y' : D} : ((x, y) ≅ (x', y')) ≃ (x ≅ x') × (y ≅ y') where
  toFun e := ((CategoryTheory.Prod.fst C D).mapIso e, (CategoryTheory.Prod.snd C D).mapIso e)
  invFun p := Iso.prod p.1 p.2
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

@[simp]
theorem isoEquiv_apply {x x' : C} {y y' : D} (e : (x, y) ≅ (x', y')) :
    isoEquiv e =
      ((CategoryTheory.Prod.fst C D).mapIso e, (CategoryTheory.Prod.snd C D).mapIso e) := (rfl)

@[simp]
theorem isoEquiv_symm_apply {x x' : C} {y y' : D} (p : (x ≅ x') × (y ≅ y')) :
    isoEquiv.symm p = Iso.prod p.1 p.2 := (rfl)

end CategoryTheory.Prod

namespace TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The automorphism group of a pair `(x, y)` has cardinality `#Aut x * #Aut y`. -/
@[simp]
theorem natCard_aut_prod (x : C) (y : D) :
    Nat.card (Aut (x, y)) = Nat.card (Aut x) * Nat.card (Aut y) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr <|
    Aut.isoEquiv.trans <| Prod.isoEquiv.trans (Aut.isoEquiv.prodCongr Aut.isoEquiv).symm

end TauCeti
