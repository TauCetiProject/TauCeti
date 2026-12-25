/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
public import TauCeti.CategoryTheory.Semisimple.ObjectProperty
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# The transparent center of a braided monoidal category

The transparent center `C'` of a braided monoidal category `C`, also called its Müger center, is
the centralizer of the whole category: the objects whose double braiding with every object is
the identity. As a centralizer it is closed under tensor products, retracts and duals, and, as
appropriate, under finite products, subobjects and quotients, so its full subcategory inherits
the monoidal, rigid and abelian structures of `C`
(see `CategoryTheory.ObjectProperty.braidedCentralizer`). Its inherited braiding is symmetric,
and in a symmetric category it is everything.

In a finite semisimple category the centralizer of a property `P` closed under retracts is
determined by the simple objects of `P`: an object centralizes every object of `P` as soon as
it centralizes the simple ones. In particular an object is transparent if and only if it
centralizes the chosen representative of every simple class, and an object is transparent if
and only if all its simple subobjects are. So the transparent center is determined by its
transparent simple classes.

## Main declarations

* `TauCeti.transparentCenter`: the transparent center `C'`;
* `TauCeti.transparentCenter_iff`: an object is transparent if and only if its double braiding with
  every object is the identity;
* `CategoryTheory.ObjectProperty.braidedCentralizer_iff_of_simple`: in a finite semisimple
  category, centralizers are detected on simple objects;
* `TauCeti.transparentCenter_iff_forall_simpleClasses`,
  `TauCeti.transparentCenter_iff_forall_simple_mono`: the characterizations of the transparent
  center by transparent simple classes.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.20,
  Definition 8.20.1 and Definition 8.20.4
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The transparent center `C'` (or Müger center) of a braided monoidal category: the
centralizer of all of `C`, consisting of the objects whose double braiding with every object is
the identity. -/
abbrev transparentCenter : ObjectProperty C :=
  (⊤ : ObjectProperty C).braidedCentralizer

variable {C}

/-- An object is transparent if and only if its double braiding with every object is the
identity. -/
theorem transparentCenter_iff {X : C} :
    transparentCenter C X ↔ ∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  simp [ObjectProperty.braidedCentralizer_iff]

/-- A transparent object centralizes every object. -/
theorem transparentCenter_le_braidedCentralizer (A : C) :
    transparentCenter C ≤ braidedCentralizer A :=
  ObjectProperty.braidedCentralizer_le (P := ⊤) trivial

/-- The transparent center lies in the centralizer of every property of objects. -/
theorem transparentCenter_le (P : ObjectProperty C) :
    transparentCenter C ≤ P.braidedCentralizer :=
  ObjectProperty.braidedCentralizer_antitone le_top

/-- The braiding inherited by the transparent center is symmetric. -/
instance : SymmetricCategory (transparentCenter C).FullSubcategory where
  symmetry X Y := braidedCentralizer_iff.1 <| (transparentCenter C).ι.braidedCentralizer_obj_iff.1
    (transparentCenter_le_braidedCentralizer Y.obj X.obj X.property)

/-- Every object of a symmetric monoidal category is transparent. -/
@[simp]
theorem _root_.CategoryTheory.SymmetricCategory.transparentCenter_eq_top (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] : transparentCenter C = ⊤ :=
  top_le_iff.1 fun X _ ↦ transparentCenter_iff.2 fun Y ↦ SymmetricCategory.symmetry X Y

section Semisimple

variable [Abelian C] [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C]

/-- In a finite semisimple category, an object centralizes every object of a property `P` closed
under retracts if and only if it centralizes every simple object of `P`. -/
theorem _root_.CategoryTheory.ObjectProperty.braidedCentralizer_iff_of_simple
    {P : ObjectProperty C} [P.IsStableUnderRetracts] {X : C} :
    P.braidedCentralizer X ↔
      ∀ (Y : C) [Simple Y], P Y → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  refine ⟨fun hX Y _ hY ↦ ObjectProperty.braidedCentralizer_iff.1 hX Y hY,
    fun h ↦ ObjectProperty.braidedCentralizer_iff.2 fun A hA ↦ ?_⟩
  -- `X` centralizes `A` once it centralizes each simple subobject of `A`, all of which are
  -- retracts of `A` and so satisfy `P`
  rw [← braidedCentralizer_iff, braidedCentralizer_comm,
    (braidedCentralizer X).prop_iff_forall_simple_mono]
  intro S _ f _
  have := isSplitMono_of_mono f
  exact braidedCentralizer_comm.1 <| braidedCentralizer_iff.2 <|
    h S (P.prop_of_retract ⟨f, retraction f, IsSplitMono.id f⟩ hA)

/-- In a finite semisimple category, an object is transparent if and only if its double braiding
with every simple object is the identity. -/
theorem transparentCenter_iff_of_simple {X : C} :
    transparentCenter C X ↔
      ∀ (Y : C) [Simple Y], (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  simp [ObjectProperty.braidedCentralizer_iff_of_simple]

/-- **Transparency on simple classes.** In a finite semisimple category, an object is transparent
if and only if its double braiding with the chosen representative of every simple class is the
identity. -/
theorem transparentCenter_iff_forall_simpleClasses {X : C} :
    transparentCenter C X ↔ ∀ j : SimpleClasses C,
      (β_ X j.repr).hom ≫ (β_ j.repr X).hom = 𝟙 (X ⊗ j.repr) := by
  refine transparentCenter_iff_of_simple.trans ⟨fun h j ↦ h j.repr, fun h Y _ ↦ ?_⟩
  rw [← braidedCentralizer_iff, braidedCentralizer_comm]
  exact (braidedCentralizer X).prop_of_iso (SimpleClasses.classOfReprIso Y)
    (braidedCentralizer_comm.1 (braidedCentralizer_iff.2 (h (SimpleClasses.classOf Y))))

/-- **The transparent center is determined by its simple objects.** In a finite semisimple
category, an object is transparent if and only if all of its simple subobjects are. -/
theorem transparentCenter_iff_forall_simple_mono {X : C} :
    transparentCenter C X ↔
      ∀ (S : C) [Simple S] (f : S ⟶ X) [Mono f], transparentCenter C S :=
  (transparentCenter C).prop_iff_forall_simple_mono

end Semisimple

end TauCeti
