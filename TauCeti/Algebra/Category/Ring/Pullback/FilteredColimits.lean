/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Pullback

import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Fibre products of rings commute with filtered colimits

Let `F₁ ⟶ G ⟵ F₂` be a cospan of filtered diagrams of rings, not necessarily commutative. The
fibre products `F₁ j ×_{G j} F₂ j` form a filtered diagram, and its colimit is the fibre product of
the colimits: a pair over the colimits that agrees over `colim G` comes from a pair at some stage,
which agrees over `G` at a later stage.

The statement is about the explicit fibre products `RingHom.pullback`, on which Milnor squares are
built, and about arbitrary colimit cocones. So the filtered colimit of a system of Milnor squares is
the Milnor square of the colimits. The proof works with elements: the general theorem that filtered
colimits commute with finite limits concerns chosen limits and colimits, and comparing those with
the explicit rings here would be longer.

## Main definitions

* `RingCat.pullbackFunctor`: the diagram of fibre products, with transition maps
  `RingCat.pullbackTransitionHom`.
* `RingCat.pullbackCocone`: the cocone it inherits from cocones on `F₁`, `F₂` and `G`, with legs
  `RingCat.pullbackLegHom`.
* `RingCat.isColimitPullbackCocone`: this cocone is a colimit if the three given ones are.

## Main results

* `RingCat.coe_pullbackTransitionHom_apply` and `RingCat.coe_pullbackLegHom_apply`: the maps of the
  diagram and of the cocone act componentwise.
* `RingCat.surjective_or_surjective_of_isColimit`: if at every stage one of the two legs is
  surjective, then one of the two legs between the colimits is surjective.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace RingCat

section Cocone

variable {J : Type*} [Category* J] {F₁ F₂ G : J ⥤ RingCat.{w}} (α₁ : F₁ ⟶ G) (α₂ : F₂ ⟶ G)

/-- The homomorphism `F₁ i ×_{G i} F₂ i → F₁ j ×_{G j} F₂ j` of fibre products induced by a morphism
`i ⟶ j` of the index category. -/
def pullbackTransitionHom {i j : J} (f : i ⟶ j) :
    (α₁.app i).hom.pullback (α₂.app i).hom →+* (α₁.app j).hom.pullback (α₂.app j).hom :=
  (α₁.app i).hom.pullbackMap (α₂.app i).hom (α₁.app j).hom (α₂.app j).hom
    (F₁.map f).hom (F₂.map f).hom (G.map f).hom
    congr(($(α₁.naturality f)).hom) congr(($(α₂.naturality f)).hom)

/-- The transition maps between the fibre products are the maps `RingHom.pullbackMap` induced by
the transition maps of the three diagrams. -/
theorem pullbackTransitionHom_eq_pullbackMap {i j : J} (f : i ⟶ j) :
    pullbackTransitionHom α₁ α₂ f =
      (α₁.app i).hom.pullbackMap (α₂.app i).hom (α₁.app j).hom (α₂.app j).hom
        (F₁.map f).hom (F₂.map f).hom (G.map f).hom
        congr(($(α₁.naturality f)).hom) congr(($(α₂.naturality f)).hom) :=
  (rfl)

/-- The transition maps between the fibre products act componentwise. -/
@[simp]
theorem coe_pullbackTransitionHom_apply {i j : J} (f : i ⟶ j)
    (x : (α₁.app i).hom.pullback (α₂.app i).hom) :
    (pullbackTransitionHom α₁ α₂ f x : F₁.obj j × F₂.obj j) =
      (F₁.map f (x : F₁.obj i × F₂.obj i).1, F₂.map f (x : F₁.obj i × F₂.obj i).2) :=
  RingHom.coe_pullbackMap_apply ..

/-- The diagram `j ↦ F₁ j ×_{G j} F₂ j` of the fibre products of a cospan of diagrams of rings.

The body is exposed because its objects are the rings `(α₁.app j).hom.pullback (α₂.app j).hom`, and
its maps the homomorphisms `RingCat.pullbackTransitionHom`, only after unfolding. -/
@[expose, simps obj map]
def pullbackFunctor : J ⥤ RingCat.{w} where
  obj j := of ((α₁.app j).hom.pullback (α₂.app j).hom)
  map f := ofHom (pullbackTransitionHom α₁ α₂ f)
  map_id j := by ext x <;> simp
  map_comp f g := by ext x <;> simp

variable {α₁ α₂}

variable {c₁ : Cocone F₁} {c₂ : Cocone F₂} {c : Cocone G} {φ₁ : c₁.pt ⟶ c.pt}
  {φ₂ : c₂.pt ⟶ c.pt}

/-- The homomorphism from the fibre product at the stage `j` to the fibre product of the apices of
cocones on `F₁`, `F₂` and `G`, with compatible maps between the apices. -/
def pullbackLegHom (w₁ : ∀ j, c₁.ι.app j ≫ φ₁ = α₁.app j ≫ c.ι.app j)
    (w₂ : ∀ j, c₂.ι.app j ≫ φ₂ = α₂.app j ≫ c.ι.app j) (j : J) :
    (α₁.app j).hom.pullback (α₂.app j).hom →+* φ₁.hom.pullback φ₂.hom :=
  (α₁.app j).hom.pullbackMap (α₂.app j).hom φ₁.hom φ₂.hom
    (c₁.ι.app j).hom (c₂.ι.app j).hom (c.ι.app j).hom
    congr(($(w₁ j)).hom) congr(($(w₂ j)).hom)

variable (w₁ : ∀ j, c₁.ι.app j ≫ φ₁ = α₁.app j ≫ c.ι.app j)
  (w₂ : ∀ j, c₂.ι.app j ≫ φ₂ = α₂.app j ≫ c.ι.app j)

/-- The maps from the stages to the fibre product of the apices are the maps `RingHom.pullbackMap`
induced by the legs of the three cocones. -/
theorem pullbackLegHom_eq_pullbackMap (j : J) :
    pullbackLegHom w₁ w₂ j =
      (α₁.app j).hom.pullbackMap (α₂.app j).hom φ₁.hom φ₂.hom
        (c₁.ι.app j).hom (c₂.ι.app j).hom (c.ι.app j).hom
        congr(($(w₁ j)).hom) congr(($(w₂ j)).hom) :=
  (rfl)

/-- The maps from the stages to the fibre product of the apices act componentwise. -/
@[simp]
theorem coe_pullbackLegHom_apply (j : J) (x : (α₁.app j).hom.pullback (α₂.app j).hom) :
    (pullbackLegHom w₁ w₂ j x : c₁.pt × c₂.pt) =
      (c₁.ι.app j (x : F₁.obj j × F₂.obj j).1, c₂.ι.app j (x : F₁.obj j × F₂.obj j).2) :=
  RingHom.coe_pullbackMap_apply ..

/-- The maps from the stages to the fibre product of the apices are compatible with the transition
maps. -/
@[simp]
theorem pullbackLegHom_comp_pullbackTransitionHom {i j : J} (f : i ⟶ j) :
    (pullbackLegHom w₁ w₂ j).comp (pullbackTransitionHom α₁ α₂ f) = pullbackLegHom w₁ w₂ i :=
  RingHom.ext fun x ↦ Subtype.ext <| by
    rw [RingHom.comp_apply, coe_pullbackLegHom_apply, coe_pullbackLegHom_apply,
      coe_pullbackTransitionHom_apply]
    exact Prod.ext (ConcreteCategory.congr_hom (c₁.w f) _) (ConcreteCategory.congr_hom (c₂.w f) _)

/-- Cocones on `F₁`, `F₂` and `G`, with compatible maps between their apices, give a cocone on the
diagram of fibre products, whose apex is the fibre product of the apices. -/
@[expose, simps! pt ι_app]
def pullbackCocone : Cocone (pullbackFunctor α₁ α₂) where
  pt := of (φ₁.hom.pullback φ₂.hom)
  ι :=
    { app j := ofHom (pullbackLegHom w₁ w₂ j)
      naturality _ _ f :=
        (RingCat.hom_ext (pullbackLegHom_comp_pullbackTransitionHom w₁ w₂ f)).trans
          (Category.comp_id _).symm }

end Cocone

section Filtered

variable {J : Type v} [SmallCategory J] [IsFiltered J] {F₁ F₂ G : J ⥤ RingCat.{max v u}}
  {α₁ : F₁ ⟶ G} {α₂ : F₂ ⟶ G} {c₁ : Cocone F₁} {c₂ : Cocone F₂} {c : Cocone G}
  {φ₁ : c₁.pt ⟶ c.pt} {φ₂ : c₂.pt ⟶ c.pt}
  (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) (hc : IsColimit c)
  (w₁ : ∀ j, c₁.ι.app j ≫ φ₁ = α₁.app j ≫ c.ι.app j)
  (w₂ : ∀ j, c₂.ι.app j ≫ φ₂ = α₂.app j ≫ c.ι.app j)

omit [IsFiltered J] in
include w₁ w₂ in
/-- The fibre-product condition at a stage, seen in the colimit of `G`. -/
private theorem ι_app_eq_of_eq {i₁ i₂ j : J} (f₁ : i₁ ⟶ j) (f₂ : i₂ ⟶ j) (a₁ : F₁.obj i₁)
    (a₂ : F₂.obj i₂) (h : φ₁ (c₁.ι.app i₁ a₁) = φ₂ (c₂.ι.app i₂ a₂)) :
    c.ι.app j (α₁.app j (F₁.map f₁ a₁)) = c.ι.app j (α₂.app j (F₂.map f₂ a₂)) :=
  calc
    _ = φ₁ (c₁.ι.app j (F₁.map f₁ a₁)) := (ConcreteCategory.congr_hom (w₁ j) _).symm
    _ = φ₁ (c₁.ι.app i₁ a₁) := congr(φ₁ $(ConcreteCategory.congr_hom (c₁.w f₁) a₁))
    _ = φ₂ (c₂.ι.app i₂ a₂) := h
    _ = φ₂ (c₂.ι.app j (F₂.map f₂ a₂)) :=
      congr(φ₂ $(ConcreteCategory.congr_hom (c₂.w f₂) a₂)).symm
    _ = _ := ConcreteCategory.congr_hom (w₂ j) _

include hc₁ hc₂ hc

/-- Every pair in the fibre product of the colimits comes from a stage. -/
private theorem exists_pullbackLegHom_eq (x : φ₁.hom.pullback φ₂.hom) :
    ∃ (j : J) (y : (α₁.app j).hom.pullback (α₂.app j).hom),
      pullbackLegHom w₁ w₂ j y = x := by
  have : PreservesFilteredColimitsOfSize.{v, v} (forget RingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
  obtain ⟨i₁, a₁, rfl⟩ := Concrete.isColimit_exists_rep F₁ hc₁ x₁
  obtain ⟨i₂, a₂, rfl⟩ := Concrete.isColimit_exists_rep F₂ hc₂ x₂
  -- The two components, moved to a common stage, agree over `G` at a later stage.
  let f₁ := IsFiltered.leftToMax i₁ i₂
  let f₂ := IsFiltered.rightToMax i₁ i₂
  obtain ⟨k, g, hg⟩ := (hc.eq_iff' _ _).1 (ι_app_eq_of_eq w₁ w₂ f₁ f₂ a₁ a₂ hx)
  refine ⟨k, ⟨(F₁.map g (F₁.map f₁ a₁), F₂.map g (F₂.map f₂ a₂)), ?_⟩, Subtype.ext ?_⟩
  · exact ((ConcreteCategory.congr_hom (α₁.naturality g) _).trans hg).trans
      (ConcreteCategory.congr_hom (α₂.naturality g) _).symm
  · refine (coe_pullbackLegHom_apply w₁ w₂ k _).trans (Prod.ext ?_ ?_)
    · exact (ConcreteCategory.congr_hom (c₁.w g) _).trans (ConcreteCategory.congr_hom (c₁.w f₁) a₁)
    · exact (ConcreteCategory.congr_hom (c₂.w g) _).trans (ConcreteCategory.congr_hom (c₂.w f₂) a₂)

omit hc in
/-- Two elements of the fibre product at a stage that agree over the colimits agree at a later
stage. -/
private theorem exists_pullbackTransitionHom_eq {i : J}
    {x y : (α₁.app i).hom.pullback (α₂.app i).hom}
    (h : pullbackLegHom w₁ w₂ i x = pullbackLegHom w₁ w₂ i y) :
    ∃ (j : J) (f : i ⟶ j), pullbackTransitionHom α₁ α₂ f x = pullbackTransitionHom α₁ α₂ f y := by
  have : PreservesFilteredColimitsOfSize.{v, v} (forget RingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  have h' := congr(($h).val)
  rw [coe_pullbackLegHom_apply, coe_pullbackLegHom_apply] at h'
  obtain ⟨j₁, f₁, h₁⟩ := (hc₁.eq_iff' x.val.1 y.val.1).1 congr(($h').1)
  obtain ⟨j₂, f₂, h₂⟩ := (hc₂.eq_iff' x.val.2 y.val.2).1 congr(($h').2)
  obtain ⟨k, g₁, g₂, hg⟩ := IsFiltered.span f₁ f₂
  refine ⟨k, f₁ ≫ g₁, Subtype.ext ?_⟩
  rw [coe_pullbackTransitionHom_apply, coe_pullbackTransitionHom_apply]
  refine Prod.ext ?_ ?_
  · simpa using congr(F₁.map g₁ $h₁)
  · simpa [hg] using congr(F₂.map g₂ $h₂)

/-- **Fibre products of rings commute with filtered colimits.** If `c₁`, `c₂` and `c` are colimit
cocones on the filtered diagrams `F₁`, `F₂` and `G`, then the fibre product of the colimits is the
colimit of the fibre products `F₁ j ×_{G j} F₂ j`. -/
noncomputable def isColimitPullbackCocone : IsColimit (pullbackCocone w₁ w₂) := by
  have : PreservesFilteredColimitsOfSize.{v, v} (forget RingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  have : HasColimit (pullbackFunctor α₁ α₂) :=
    ⟨_, FilteredColimits.colimitCoconeIsColimit.{v, u} _⟩
  have := reflectsColimit_of_reflectsIsomorphisms (pullbackFunctor α₁ α₂) (forget RingCat)
  -- By definition, `forget RingCat` keeps the elements, and the maps of `pullbackFunctor` and the
  -- legs of `pullbackCocone` are the homomorphisms `pullbackTransitionHom` and `pullbackLegHom`.
  refine isColimitOfReflects (forget RingCat) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro x
    obtain ⟨j, y, hy⟩ := exists_pullbackLegHom_eq hc₁ hc₂ hc w₁ w₂ x
    exact ⟨j, y, hy.symm⟩
  · intro i x y h
    exact exists_pullbackTransitionHom_eq hc₁ hc₂ w₁ w₂ h

omit hc₁ hc₂ in
include w₁ w₂ in
/-- If at every stage one of the two legs `F₁ j ⟶ G j` and `F₂ j ⟶ G j` is surjective, then one
of the two legs between the filtered colimits is surjective. Which leg is surjective may depend on
the stage. -/
theorem surjective_or_surjective_of_isColimit
    (h : ∀ j, Function.Surjective (α₁.app j) ∨ Function.Surjective (α₂.app j)) :
    Function.Surjective φ₁ ∨ Function.Surjective φ₂ := by
  have : PreservesFilteredColimitsOfSize.{v, v} (forget RingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  by_contra! hφ
  simp only [Function.Surjective, not_forall] at hφ
  obtain ⟨⟨q₁, hq₁⟩, q₂, hq₂⟩ := hφ
  obtain ⟨i₁, a₁, rfl⟩ := Concrete.isColimit_exists_rep G hc q₁
  obtain ⟨i₂, a₂, rfl⟩ := Concrete.isColimit_exists_rep G hc q₂
  -- At a common stage of the two missed elements one of them has a preimage.
  rcases h (IsFiltered.max i₁ i₂) with h | h
  · obtain ⟨b, hb⟩ := h (G.map (IsFiltered.leftToMax i₁ i₂) a₁)
    exact hq₁ ⟨c₁.ι.app _ b, (ConcreteCategory.congr_hom (w₁ _) b).trans <|
      congr(c.ι.app _ $hb).trans (ConcreteCategory.congr_hom (c.w _) a₁)⟩
  · obtain ⟨b, hb⟩ := h (G.map (IsFiltered.rightToMax i₁ i₂) a₂)
    exact hq₂ ⟨c₂.ι.app _ b, (ConcreteCategory.congr_hom (w₂ _) b).trans <|
      congr(c.ι.app _ $hb).trans (ConcreteCategory.congr_hom (c.w _) a₂)⟩

end Filtered

end RingCat
