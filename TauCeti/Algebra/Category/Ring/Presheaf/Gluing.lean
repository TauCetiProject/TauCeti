/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Gluing sections and additive cocycles of a presheaf of rings

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. This file states the sheaf condition of `R` for `f`, its existence part, and the
vanishing of additive cocycles along `f`, in terms of elements of the rings `R(X i)`. All conditions
quantify over pairs of morphisms to members of the family instead of fibre products, so `C` need not
have fibre products.

An additive cocycle along `f` assigns to a pair of morphisms `u : Y ⟶ X i`, `v : Y ⟶ X j` with the
same composite to `S` an element `y u v` of `R(Y)`, naturally in `Y`, such that
`y u w = y u v + y v w`. It is a coboundary if `y u v = v^* z j - u^* z i` for a family of elements
`z i ∈ R(X i)`.

## Main definitions

* `TauCeti.HasScalarGluing`: compatible sections of `R` along `f` lift to `R(S)`.
* `TauCeti.IsAddCocycle`: additive cocycles along `f` with values in `R`.
* `TauCeti.SplitsCocycles`: every additive cocycle is a coboundary.

## References

* `TauCeti.IsAddCocycle` and `TauCeti.SplitsCocycles` are adapted from the W2 drafts in
  `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/Cocycle.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Opposite

universe u v w t

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {ι : Type t} {S : C}
  {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The sheaf condition of a presheaf of rings for a family of morphisms, in terms of compatible
sections. -/
theorem CommRingCat.isSheafFor_ofArrows_iff :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f) ↔
      ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
        u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
          ∃! a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i := by
  rw [Presieve.isSheafFor_arrows_iff]
  exact ⟨fun h c hc ↦ h c fun i j Y u v ↦ hc u v,
    fun h c hc ↦ h c fun Y i j u v ↦ hc i j Y u v⟩

/-- The restriction maps of a presheaf of rings to a family for which it satisfies the sheaf
condition are jointly injective. -/
theorem CategoryTheory.Presieve.IsSheafFor.injective_map
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    Function.Injective (fun a : R.obj (op S) ↦ fun i ↦ (R.map (f i).op).hom a) := fun _ _ hab ↦
  ((Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible _ _).mp h).1 (Subtype.ext hab)

namespace TauCeti

/-- Compatible sections of the presheaf of rings `R` over the members of the family `f` come from a
section over `S`. This is the existence part of the sheaf condition. -/
def HasScalarGluing (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
    u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
      ∃ a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i

/-- Scalar gluing in terms of compatible sections. -/
theorem hasScalarGluing_iff : HasScalarGluing R f ↔
    ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
        ∃ a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i := Iff.rfl

/-- The sheaf condition implies scalar gluing. -/
theorem _root_.CategoryTheory.Presieve.IsSheafFor.hasScalarGluing
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    HasScalarGluing R f :=
  fun c hc ↦ (CommRingCat.isSheafFor_ofArrows_iff.mp h c hc).exists

/-- An additive cocycle along a family `f i : X i ⟶ S` with values in the presheaf of rings `R`. -/
structure IsAddCocycle (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S)
    (y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y)) :
    Prop where
  comp ⦃Y Z : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (g : Z ⟶ Y) :
    y (g ≫ u) (g ≫ v) (by simp [h]) = (R.map g.op).hom (y u v h)
  add ⦃Y : C⦄ ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k) (h : u ≫ f i = v ≫ f j)
    (h' : v ≫ f j = w ≫ f k) : y u w (h.trans h') = y u v h + y v w h'

/-- Every additive cocycle along the family `f` with values in `R` is a coboundary. -/
def SplitsCocycles (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y),
    IsAddCocycle R f y → ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i)
      (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j),
        y u v h = (R.map v.op).hom (z j) - (R.map u.op).hom (z i)

/-- Splitting of additive cocycles in terms of coboundary equations. -/
theorem splitsCocycles_iff : SplitsCocycles R f ↔
  ∀ y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y),
    IsAddCocycle R f y → ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i)
      (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j),
        y u v h = (R.map v.op).hom (z j) - (R.map u.op).hom (z i) := Iff.rfl

end TauCeti
