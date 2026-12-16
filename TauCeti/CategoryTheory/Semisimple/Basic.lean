/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Abelian.Injective.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Simple.Basic

/-!
# Finite semisimple categories

An object is semisimple when it is isomorphic to a finite biproduct of simple objects, and an
abelian category is finite semisimple when every object is semisimple. This file introduces both
properties; zero objects, simple objects and binary biproducts of semisimple objects are
semisimple, and finite semisimplicity is invariant under equivalence of categories. In a finite
semisimple category every object is injective, so every monomorphism splits: a monomorphism out of
a simple object splits by Schur's lemma, and a finite biproduct of injective objects is
injective.

The decomposition condition is independent of a choice of coefficient field. Linearity and
finite-dimensionality of morphism spaces are separate hypotheses when they are needed.

## Main results

* `CategoryTheory.IsSemisimpleObject`: the property of an object of being isomorphic to the
  biproduct of a finite family of simple objects.
* `TauCeti.IsFiniteSemisimpleCategory`: every object is semisimple
  (`TauCeti.IsFiniteSemisimpleCategory.iff_forall_isSemisimpleObject`).
* `TauCeti.IsFiniteSemisimpleCategory.SimpleDecomp`,
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleDecomp`,
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleIndex`,
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleFamily`, and
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleIso`: the chosen finite biproduct decomposition
  of an object into simple objects.
* `TauCeti.IsFiniteSemisimpleCategory.of_equivalence`: transport finite semisimplicity across an
  equivalence.
* `CategoryTheory.Limits.IsZero.isSemisimpleObject`, `CategoryTheory.IsSemisimpleObject.of_simple`
  and `CategoryTheory.IsSemisimpleObject.biprod`: zero objects and simple objects are semisimple,
  and so is the binary biproduct of two semisimple objects.
* `TauCeti.isSplitMono_of_nonzero_from_simple` and `TauCeti.isSplitEpi_of_nonzero_to_simple`: a
  nonzero morphism out of (resp. into) a simple object is a split monomorphism (resp. split
  epimorphism).
* `TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple`: a simple object maps
  nontrivially to an object exactly when the object maps nontrivially to it.
* `TauCeti.exists_simple_hom_ne_zero`: a nonzero object of a finite semisimple category receives
  a nonzero morphism from a simple object.
* `TauCeti.IsFiniteSemisimpleCategory.injective`: every object of a finite semisimple category is
  injective.
* `TauCeti.IsFiniteSemisimpleCategory.splitMonoCategory`: every monomorphism of a finite
  semisimple category splits.
* `CategoryTheory.Functor.hom_ext_of_simple`: a morphism out of the image of an object under an
  additive functor is determined by its composites with the images of morphisms from simple
  objects.
* `TauCeti.exists_simple_isSplitMono_comp_of_ne_zero`: a nonzero morphism is a split
  monomorphism after precomposition with some nonzero morphism from a simple object.
* `TauCeti.natTrans_ext_of_simple`: a natural transformation out of an additive functor is
  determined by its components at the simple objects.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

open scoped ZeroObject

/-- An object is semisimple if it is isomorphic to the biproduct of a finite family of simple
objects. A zero object is semisimple, as the biproduct of the empty family. -/
def IsSemisimpleObject : ObjectProperty C := fun X ↦
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → C) (_ : ∀ i, Simple (S i)) (_ : HasBiproduct S),
    Nonempty (X ≅ ⨁ S)

namespace IsSemisimpleObject

variable {X Y : C}

/-- An object is semisimple exactly when it admits a decomposition as the biproduct of a finite
family of simple objects. -/
theorem iff_exists_biproduct_simples : IsSemisimpleObject X ↔
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → C) (_ : ∀ i, Simple (S i)) (_ : HasBiproduct S),
      Nonempty (X ≅ ⨁ S) :=
  Iff.rfl

/-- A semisimple object is isomorphic to the biproduct of a finite family of simple objects. -/
theorem exists_biproduct_simples (h : IsSemisimpleObject X) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → C) (_ : ∀ i, Simple (S i)) (_ : HasBiproduct S),
      Nonempty (X ≅ ⨁ S) :=
  iff_exists_biproduct_simples.1 h

instance : (IsSemisimpleObject (C := C)).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨ι, hι, S, hS, hB, ⟨i⟩⟩ := h.exists_biproduct_simples
    exact iff_exists_biproduct_simples.2 ⟨ι, hι, S, hS, hB, ⟨e.symm ≪≫ i⟩⟩

/-- A zero object is semisimple: it is the biproduct of the empty family. -/
theorem _root_.CategoryTheory.Limits.IsZero.isSemisimpleObject (hX : IsZero X) :
    IsSemisimpleObject X := by
  -- The zero object `X` itself is a biproduct of the empty family.
  have : HasBiproduct (Empty.elim : Empty → C) := HasBiproduct.mk
    { bicone := { pt := X, π := fun i ↦ i.elim, ι := fun i ↦ i.elim, ι_π := fun i ↦ i.elim }
      isBilimit :=
        { isLimit := (isLimitEquivIsTerminalOfIsEmpty C _).symm hX.isTerminal
          isColimit := (isColimitEquivIsInitialOfIsEmpty C _).symm hX.isInitial } }
  exact iff_exists_biproduct_simples.2 ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, this,
    ⟨hX.iso (TauCeti.isZero_biproduct_of_isEmpty _)⟩⟩

/-- A simple object is semisimple: it is the biproduct of the family consisting of itself. -/
theorem of_simple (X : C) [Simple X] : IsSemisimpleObject X :=
  iff_exists_biproduct_simples.2 ⟨Unit, inferInstance, fun _ ↦ X, fun _ ↦ inferInstance,
    inferInstance, ⟨(biproductUniqueIso fun _ : Unit ↦ X).symm⟩⟩

instance [HasZeroObject C] : (IsSemisimpleObject (C := C)).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (isZero_zero C).isSemisimpleObject⟩

/-- The binary biproduct of two semisimple objects is semisimple: decompositions of `X` and `Y`
combine to one of `X ⊞ Y`. -/
theorem biprod [HasBinaryBiproduct X Y] (hX : IsSemisimpleObject X) (hY : IsSemisimpleObject Y) :
    IsSemisimpleObject (X ⊞ Y) := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := hX.exists_biproduct_simples
  obtain ⟨κ, hκ, g, hg, hbg, ⟨d⟩⟩ := hY.exists_biproduct_simples
  have : HasBinaryBiproduct (⨁ f) (⨁ g) := hasBinaryBiproduct_of_iso e d
  have : HasBiproduct (Sum.elim f g) := TauCeti.hasBiproduct_sum_elim f g
  exact iff_exists_biproduct_simples.2 ⟨ι ⊕ κ, inferInstance, Sum.elim f g,
    fun | .inl i => hf i | .inr j => hg j, inferInstance,
    ⟨biprod.mapIso e d ≪≫ (TauCeti.biproductSumIso f g).symm⟩⟩

end IsSemisimpleObject

end CategoryTheory

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

/-- An abelian category is finite semisimple if every object is isomorphic to a finite biproduct
of simple objects. -/
class IsFiniteSemisimpleCategory (C : Type u) [Category.{v} C] [Abelian C] : Prop where
  /-- Every object is semisimple: it is isomorphic to a finite biproduct of simple objects. -/
  isSemisimpleObject : ∀ X : C, IsSemisimpleObject X

namespace IsFiniteSemisimpleCategory

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Finite semisimplicity is preserved by an equivalence of abelian categories. -/
theorem of_equivalence (e : C ≌ D) [IsFiniteSemisimpleCategory C] :
    IsFiniteSemisimpleCategory D where
  isSemisimpleObject X := by
    obtain ⟨ι, _, f, _, _, ⟨i⟩⟩ := (isSemisimpleObject (e.inverse.obj X)).exists_biproduct_simples
    exact IsSemisimpleObject.iff_exists_biproduct_simples.2
      ⟨ι, inferInstance, fun j ↦ e.functor.obj (f j), fun j ↦ simple_obj e.functor (f j),
        inferInstance, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso i ≪≫ e.functor.mapBiproduct f⟩⟩

/-- An abelian category is finite semisimple exactly when each of its objects is semisimple. -/
theorem iff_forall_isSemisimpleObject :
    IsFiniteSemisimpleCategory C ↔ ∀ X : C, IsSemisimpleObject X :=
  ⟨fun _ ↦ isSemisimpleObject, fun h ↦ ⟨h⟩⟩

/-- Equivalent abelian categories are finite semisimple simultaneously. -/
theorem iff_of_equivalence (e : C ≌ D) :
    IsFiniteSemisimpleCategory C ↔ IsFiniteSemisimpleCategory D :=
  ⟨fun _ ↦ of_equivalence e, fun _ ↦ of_equivalence e.symm⟩

end Abelian

end IsFiniteSemisimpleCategory

/-- In a finite semisimple category, a nonzero morphism out of a simple object is a split
monomorphism. -/
theorem isSplitMono_of_nonzero_from_simple {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {S Z : C} [Simple S] {f : S ⟶ Z} (hf : f ≠ 0) :
    IsSplitMono f := by
  obtain ⟨ι, _, g, hg, hbg, ⟨e⟩⟩ :=
    (IsFiniteSemisimpleCategory.isSemisimpleObject Z).exists_biproduct_simples
  -- Some component of `f` in a decomposition of `Z` into simple objects is nonzero, hence an
  -- isomorphism by Schur's lemma.
  obtain ⟨i, hi⟩ : ∃ i, f ≫ e.hom ≫ biproduct.π g i ≠ 0 := by
    by_contra! h
    exact hf <| (cancel_mono e.hom).1 <| biproduct.hom_ext _ _ fun i ↦ by simpa using h i
  have := isIso_of_hom_simple hi
  exact IsSplitMono.mk' ⟨e.hom ≫ biproduct.π g i ≫ inv (f ≫ e.hom ≫ biproduct.π g i), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (f ≫ e.hom ≫ biproduct.π g i)⟩

/-- In a finite semisimple category, a nonzero morphism into a simple object is a split
epimorphism. -/
theorem isSplitEpi_of_nonzero_to_simple {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {S Y : C} [Simple S] {g : Y ⟶ S} (hg : g ≠ 0) :
    IsSplitEpi g := by
  obtain ⟨ι, _, a, ha, hba, ⟨e⟩⟩ :=
    (IsFiniteSemisimpleCategory.isSemisimpleObject Y).exists_biproduct_simples
  -- Some summand in a decomposition of `Y` into simple objects maps nontrivially to `S`, hence
  -- isomorphically by Schur's lemma.
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι a i ≫ e.inv ≫ g ≠ 0 := by
    by_contra! h
    exact hg <| (cancel_epi e.inv).1 <| biproduct.hom_ext' _ _ fun i ↦ by simpa using h i
  have := isIso_of_hom_simple hi
  exact IsSplitEpi.mk' ⟨inv (biproduct.ι a i ≫ e.inv ≫ g) ≫ biproduct.ι a i ≫ e.inv,
    by simp only [Category.assoc, IsIso.inv_hom_id]⟩

/-- In a finite semisimple category, a simple object maps nontrivially to an object exactly when
the object maps nontrivially to it. -/
theorem exists_nonzero_from_simple_iff_exists_nonzero_to_simple {C : Type u} [Category.{v} C]
    [Abelian C] [IsFiniteSemisimpleCategory C] {S Y : C} [Simple S] :
    (∃ f : S ⟶ Y, f ≠ 0) ↔ ∃ g : Y ⟶ S, g ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have := isSplitMono_of_nonzero_from_simple hf
    exact ⟨retraction f, fun h ↦ CategoryTheory.id_ne_zero S (by rw [← IsSplitMono.id f, h,
      comp_zero])⟩
  · rintro ⟨g, hg⟩
    have := isSplitEpi_of_nonzero_to_simple hg
    exact ⟨section_ g, fun h ↦ CategoryTheory.id_ne_zero S (by rw [← IsSplitEpi.id g, h,
      zero_comp])⟩

/-- In a finite semisimple category, a nonzero object receives a nonzero morphism from a simple
object: the inclusion of a summand of a decomposition into simple objects. -/
theorem exists_simple_hom_ne_zero {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {Y : C} (hY : ¬IsZero Y) :
    ∃ (S : C) (_ : Simple S) (f : S ⟶ Y), f ≠ 0 := by
  obtain ⟨ι, _, a, ha, _, ⟨e⟩⟩ :=
    (IsFiniteSemisimpleCategory.isSemisimpleObject Y).exists_biproduct_simples
  exact exists_simple_hom_ne_zero_of_iso_sigma hY ha (e ≪≫ biproduct.isoCoproduct a)

namespace IsFiniteSemisimpleCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

/-- Bundled finite biproduct decomposition of an object into simple objects. -/
structure SimpleDecomp (Y : C) where
  /-- Index type of the biproduct decomposition. -/
  index : Type
  /-- Finiteness witness for the index type. -/
  fintype : Fintype index
  /-- Family of objects indexing the biproduct summands. -/
  family : index → C
  /-- Simplicity witness for each summand in `family`. -/
  simple : ∀ i, Simple (family i)
  /-- Existence witness for the biproduct of `family`. -/
  hasBiproduct : HasBiproduct family
  /-- Isomorphism between `Y` and `⨁ family`. -/
  iso : Y ≅ ⨁ family

/-- Opaque chosen finite simple biproduct decomposition of `Y`. -/
def chosenSimpleDecomp (Y : C) : SimpleDecomp Y :=
  let h := (isSemisimpleObject Y).exists_biproduct_simples
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some⟩

/-- Index type of the chosen simple biproduct decomposition of `Y`. -/
@[expose] def chosenSimpleIndex (Y : C) : Type :=
  (chosenSimpleDecomp Y).index

instance (Y : C) : Fintype (chosenSimpleIndex Y) :=
  (chosenSimpleDecomp Y).fintype

/-- Family of simple objects in the chosen biproduct decomposition of `Y`. -/
def chosenSimpleFamily (Y : C) : chosenSimpleIndex Y → C :=
  (chosenSimpleDecomp Y).family

instance (Y : C) (i : chosenSimpleIndex Y) : Simple (chosenSimpleFamily Y i) :=
  (chosenSimpleDecomp Y).simple i

instance (Y : C) : HasBiproduct (chosenSimpleFamily Y) :=
  (chosenSimpleDecomp Y).hasBiproduct

/-- Isomorphism `Y ≅ ⨁ chosenSimpleFamily Y` of the chosen simple biproduct decomposition of
`Y`. -/
def chosenSimpleIso (Y : C) : Y ≅ ⨁ chosenSimpleFamily Y :=
  (chosenSimpleDecomp Y).iso

/-- Every object of a finite semisimple category is injective. -/
instance injective (X : C) : Injective X := by
  obtain ⟨ι, _, f, hf, hbf, ⟨e⟩⟩ := (isSemisimpleObject X).exists_biproduct_simples
  -- A monomorphism out of a simple object is nonzero, hence split.
  have (i : ι) : Injective (f i) := by
    have := hf i
    exact (injective_iff_forall_isSplitMono _).2 fun Y g _ ↦
      isSplitMono_of_nonzero_from_simple fun hg ↦
        Simple.not_isZero (f i) (IsZero.of_mono_eq_zero g hg)
  exact Injective.of_iso e.symm inferInstance

/-- Every monomorphism of a finite semisimple category splits. -/
instance splitMonoCategory : SplitMonoCategory C :=
  ⟨fun f _ ↦ (injective_iff_forall_isSplitMono _).1 inferInstance f⟩

end IsFiniteSemisimpleCategory

/-- In a finite semisimple category, the images under an additive functor of the morphisms from
simple objects into `X` are jointly epimorphic: two morphisms out of `F.obj X` agreeing after
precomposition with every `F.map s`, for `s : S ⟶ X` with `S` simple, are equal. -/
theorem _root_.CategoryTheory.Functor.hom_ext_of_simple {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {Z : D} {f g : F.obj X ⟶ Z}
    (h : ∀ (S : C) [Simple S] (s : S ⟶ X), F.map s ≫ f = F.map s ≫ g) : f = g := by
  obtain ⟨ι, hι, a, ha, hba, ⟨e⟩⟩ :=
    (IsFiniteSemisimpleCategory.isSemisimpleObject X).exists_biproduct_simples
  -- The identity of `X` is the sum of the composites through the summands of `⨁ a`.
  have hX : 𝟙 X = ∑ i, (e.hom ≫ biproduct.π a i) ≫ biproduct.ι a i ≫ e.inv :=
    calc 𝟙 X = e.hom ≫ (∑ i, biproduct.π a i ≫ biproduct.ι a i) ≫ e.inv := by
          rw [biproduct.total, Category.id_comp, e.hom_inv_id]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, hX, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.map_comp, Category.assoc, Category.assoc, h]

/-- In a finite semisimple category, a nonzero morphism `f : X ⟶ Y` stays nonzero on some simple
object mapping to `X`: there is a nonzero `a : S ⟶ X` with `S` simple and `a ≫ f` a split
monomorphism. -/
theorem exists_simple_isSplitMono_comp_of_ne_zero {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (a : S ⟶ X), a ≠ 0 ∧ IsSplitMono (a ≫ f) := by
  by_contra! h
  -- Otherwise `f` vanishes on every morphism from a simple object, hence is zero.
  refine hf <| (𝟭 C).hom_ext_of_simple fun S _ s ↦ ?_
  rw [Functor.id_map, comp_zero]
  by_contra hs
  exact h S inferInstance s (by rintro rfl; exact hs (zero_comp))
    (isSplitMono_of_nonzero_from_simple hs)

/-- In a finite semisimple category, a natural transformation out of an additive functor is
determined by its components at the simple objects. -/
theorem natTrans_ext_of_simple {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    {F G : C ⥤ D} [F.Additive] {α β : F ⟶ G} (h : ∀ (X : C) [Simple X], α.app X = β.app X) :
    α = β := by
  ext X
  refine F.hom_ext_of_simple fun S _ s ↦ ?_
  rw [α.naturality, β.naturality, h]

end TauCeti
