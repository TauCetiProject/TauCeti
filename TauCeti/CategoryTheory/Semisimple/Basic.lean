/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Abelian.Injective.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Iso
public import TauCeti.CategoryTheory.ObjectProperty.Biproducts
public import TauCeti.CategoryTheory.Simple.Basic
import TauCeti.CategoryTheory.IrreducibleMorphism
import TauCeti.CategoryTheory.Retract.Basic
import TauCeti.CategoryTheory.Simple.Biproduct

/-!
# Semisimple objects and finite semisimple categories

An object is semisimple when it is isomorphic to a finite biproduct of simple objects, and an
abelian category is finite semisimple when every object is semisimple. This file introduces both
properties. Zero objects, simple objects and finite biproducts of semisimple objects are
semisimple, and an equivalence of categories preserves and reflects semisimple objects. In a
preadditive category with kernels, a nonzero morphism between a simple object and a semisimple
object splits, by Schur's lemma. In a finite semisimple category every object is therefore
injective, since a finite biproduct of injective objects is injective, so every monomorphism splits.

The decomposition condition is independent of a choice of coefficient field. Linearity and
finite-dimensionality of morphism spaces are separate hypotheses when they are needed.

## Main results

* `CategoryTheory.IsSemisimpleObject`: the property of an object of being isomorphic to the
  biproduct of a finite family of simple objects;
  `CategoryTheory.IsSemisimpleObject.of_iso_biproduct` accepts a family indexed in any universe.
* `CategoryTheory.Limits.IsZero.isSemisimpleObject`, `CategoryTheory.IsSemisimpleObject.of_simple`,
  `CategoryTheory.IsSemisimpleObject.biproduct` and `CategoryTheory.IsSemisimpleObject.biprod`: zero
  objects and simple objects are semisimple, and so are finite and binary biproducts of semisimple
  objects.
* `CategoryTheory.Functor.isSemisimpleObject_obj_iff`: an equivalence preserves and reflects
  semisimple objects.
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
* `TauCeti.isSplitMono_of_nonzero_from_simple` and `TauCeti.isSplitEpi_of_nonzero_to_simple`: in a
  preadditive category with kernels, a nonzero morphism from a simple object to a semisimple one
  (resp. from a semisimple object to a simple one) is a split monomorphism (resp. split
  epimorphism).
* `TauCeti.nonempty_retract_of_nonzero_from_simple` and
  `TauCeti.nonempty_retract_of_nonzero_to_simple`: in a preadditive category with kernels, a simple
  object with a nonzero morphism to or from a semisimple object is a retract of it.
* `TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple`: in a preadditive category with
  kernels, a simple object maps nontrivially to a semisimple object exactly when the latter maps
  nontrivially to it.
* `TauCeti.exists_simple_hom_ne_zero`: a nonzero semisimple object receives a nonzero morphism from
  a simple object.
* `TauCeti.IsFiniteSemisimpleCategory.injective`: every object of a finite semisimple category is
  injective.
* `TauCeti.IsFiniteSemisimpleCategory.splitMonoCategory`: every monomorphism of a finite
  semisimple category splits.
* `CategoryTheory.Functor.hom_ext_of_simple`: a morphism out of the image of a semisimple object
  under a functor preserving finite coproducts is determined by its composites with the images of
  morphisms from simple objects.
* `CategoryTheory.Functor.essSurj_of_simple_mem_essImage`: a finite-product-closed essential
  image that contains all simple objects contains the whole finite semisimple target.
* `CategoryTheory.Functor.exists_simple_of_nonzero_to_obj`: a nonzero morphism into the image of a
  semisimple object under a functor preserving finite products gives a nonzero morphism into the
  image of one of its simple constituents.
* `TauCeti.exists_simple_isSplitMono_comp_of_ne_zero`: in a preadditive category with kernels, a
  nonzero morphism between semisimple objects is a split monomorphism after precomposition with some
  nonzero morphism from a simple object.
* `CategoryTheory.IsSemisimpleObject.hom_ext_of_forall_comp_eq`: in a preadditive category with
  kernels, a morphism between semisimple objects is determined by its composites with the morphisms
  back to its source.
* `TauCeti.natTrans_ext_of_simple`: a natural transformation out of a functor on a finite semisimple
  category which preserves finite coproducts is determined by its components at the simple objects.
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

/-- An object isomorphic to the biproduct of a finite family of simple objects is semisimple. The
family may be indexed by a type in any universe. -/
theorem of_iso_biproduct {ι : Type*} [Finite ι] {S : ι → C} [HasBiproduct S]
    (hS : ∀ i, Simple (S i)) (e : X ≅ ⨁ S) : IsSemisimpleObject X := by
  -- Reindex the family by `Fin n`, a type in the universe of the definition.
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  have : HasBiproduct (S ∘ σ.symm) := HasBiproduct.mk
    ⟨_, ((biproduct.bicone S).whiskerIsBilimitIff σ.symm).symm (biproduct.isBilimit S)⟩
  exact ⟨Fin n, inferInstance, S ∘ σ.symm, fun i ↦ hS (σ.symm i), inferInstance,
    ⟨e ≪≫ (biproduct.whiskerEquiv (f := S ∘ σ.symm) (g := S) σ.symm fun _ ↦ Iso.refl _).symm⟩⟩

instance : (IsSemisimpleObject (C := C)).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨ι, _, S, hS, _, ⟨i⟩⟩ := iff_exists_biproduct_simples.mp h
    exact of_iso_biproduct hS (e.symm ≪≫ i)

/-- A zero object is semisimple: it is the biproduct of the empty family. -/
theorem _root_.CategoryTheory.Limits.IsZero.isSemisimpleObject (hX : IsZero X) :
    IsSemisimpleObject X := by
  -- The zero object `X` itself is a biproduct of the empty family.
  have : HasBiproduct (Empty.elim : Empty → C) := HasBiproduct.mk
    { bicone := { pt := X, π := fun i ↦ i.elim, ι := fun i ↦ i.elim, ι_π := fun i ↦ i.elim }
      isBilimit :=
        { isLimit := (isLimitEquivIsTerminalOfIsEmpty C _).symm hX.isTerminal
          isColimit := (isColimitEquivIsInitialOfIsEmpty C _).symm hX.isInitial } }
  exact ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, this,
    ⟨hX.iso (TauCeti.isZero_biproduct_of_isEmpty _)⟩⟩

/-- The zero object is semisimple. -/
@[simp]
theorem zero [HasZeroObject C] : IsSemisimpleObject (0 : C) :=
  (isZero_zero C).isSemisimpleObject

/-- A simple object is semisimple: it is the biproduct of the family consisting of itself. -/
@[simp]
theorem of_simple (X : C) [Simple X] : IsSemisimpleObject X :=
  of_iso_biproduct (fun _ ↦ inferInstance) (biproductUniqueIso fun _ : Unit ↦ X).symm

instance [HasZeroObject C] : (IsSemisimpleObject (C := C)).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, zero⟩

/-- A finite biproduct of semisimple objects is semisimple. -/
theorem biproduct {ι : Type*} [Finite ι] (S : ι → C) [HasBiproduct S]
    (h : ∀ i, IsSemisimpleObject (S i)) : IsSemisimpleObject (⨁ S) := by
  classical
  choose J _ T hT _ hS using fun i ↦ iff_exists_biproduct_simples.mp (h i)
  let e (i : ι) : S i ≅ ⨁ T i := (hS i).some
  have : HasBiproduct fun i ↦ ⨁ T i := TauCeti.hasBiproduct_of_iso e
  exact of_iso_biproduct (S := fun i : Σ j, J j ↦ T i.1 i.2) (fun i ↦ hT i.1 i.2)
    (biproduct.mapIso e ≪≫ biproductBiproductIso J T)

/-- The binary biproduct of two semisimple objects is semisimple. -/
theorem biprod [HasBinaryBiproduct X Y] (hX : IsSemisimpleObject X) (hY : IsSemisimpleObject Y) :
    IsSemisimpleObject (X ⊞ Y) := by
  let b := (BinaryBiproduct.bicone X Y).toBicone
  have hb : b.IsBilimit :=
    (BinaryBicone.toBiconeIsBilimit _).symm (BinaryBiproduct.isBilimit X Y)
  have : HasBiproduct (pairFunction X Y) := HasBiproduct.mk ⟨b, hb⟩
  exact IsSemisimpleObject.prop_of_iso (biproduct.uniqueUpToIso _ hb).symm
    (biproduct _ fun | .left => hX | .right => hY)

instance [HasFiniteBiproducts C] : (IsSemisimpleObject (C := C)).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun _ _ S h ↦ biproduct S h

instance [HasFiniteBiproducts C] :
    (IsSemisimpleObject (C := C)).IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape _ _ := ⟨fun _ ⟨p⟩ ↦ IsSemisimpleObject.prop_of_iso
    ((biproduct.isColimit _).coconePointsIsoOfNatIso p.isColimit Discrete.natIsoFunctor.symm)
    (biproduct _ fun j ↦ p.prop_diag_obj ⟨j⟩)⟩

section Equivalence

variable {D : Type*} [Category* D] [HasZeroMorphisms D]

/-- An equivalence of categories sends semisimple objects to semisimple objects. -/
theorem obj (h : IsSemisimpleObject X) (F : C ⥤ D) [F.IsEquivalence] :
    IsSemisimpleObject (F.obj X) := by
  obtain ⟨ι, _, S, _, _, ⟨e⟩⟩ := iff_exists_biproduct_simples.mp h
  exact of_iso_biproduct (S := F.obj ∘ S) (fun i ↦ simple_obj F (S i))
    (F.mapIso e ≪≫ F.mapBiproduct S)

/-- An equivalence of categories preserves and reflects semisimple objects. -/
@[simp]
theorem _root_.CategoryTheory.Functor.isSemisimpleObject_obj_iff (F : C ⥤ D) [F.IsEquivalence] :
    IsSemisimpleObject (F.obj X) ↔ IsSemisimpleObject X :=
  ⟨fun h ↦ IsSemisimpleObject.prop_of_iso (F.asEquivalence.unitIso.app X).symm (h.obj F.inv),
    fun h ↦ h.obj F⟩

end Equivalence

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
  isSemisimpleObject _ := e.inverse.isSemisimpleObject_obj_iff.mp (isSemisimpleObject _)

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

section Schur

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C] {S X Y Z : C} [Simple S]

/-- A nonzero morphism from a simple object to a semisimple object is a split monomorphism. -/
theorem isSplitMono_of_nonzero_from_simple (hZ : IsSemisimpleObject Z) {f : S ⟶ Z} (hf : f ≠ 0) :
    IsSplitMono f := by
  obtain ⟨ι, _, g, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hZ
  -- Some component of `f` in a decomposition of `Z` into simple objects is nonzero, hence an
  -- isomorphism by Schur's lemma.
  obtain ⟨i, _⟩ := exists_isIso_comp_π_of_ne_zero (f := f ≫ e.hom) (by simpa using hf)
  have := isSplitMono_of_isSplitMono_comp (f ≫ e.hom) (biproduct.π g i)
  exact isSplitMono_of_isSplitMono_comp f e.hom

/-- A simple object with a nonzero morphism to a semisimple object is a retract of it. -/
theorem nonempty_retract_of_nonzero_from_simple (hZ : IsSemisimpleObject Z) {f : S ⟶ Z}
    (hf : f ≠ 0) : Nonempty (Retract S Z) :=
  have := isSplitMono_of_nonzero_from_simple hZ hf
  ⟨⟨f, retraction f, IsSplitMono.id f⟩⟩

/-- A nonzero morphism from a semisimple object to a simple object is a split epimorphism. -/
theorem isSplitEpi_of_nonzero_to_simple (hY : IsSemisimpleObject Y) {g : Y ⟶ S} (hg : g ≠ 0) :
    IsSplitEpi g := by
  obtain ⟨ι, _, a, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hY
  -- Some summand in a decomposition of `Y` into simple objects maps nontrivially to `S`, hence
  -- isomorphically by Schur's lemma.
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι a i ≫ e.inv ≫ g ≠ 0 := by
    by_contra! h
    exact hg <| (cancel_epi e.inv).1 <| biproduct.hom_ext' _ _ fun i ↦ by simpa using h i
  have := isIso_of_hom_simple hi
  exact IsSplitEpi.mk' ⟨inv (biproduct.ι a i ≫ e.inv ≫ g) ≫ biproduct.ι a i ≫ e.inv,
    by simp only [Category.assoc, IsIso.inv_hom_id]⟩

/-- A simple object with a nonzero morphism from a semisimple object is a retract of it. -/
theorem nonempty_retract_of_nonzero_to_simple (hY : IsSemisimpleObject Y) {g : Y ⟶ S}
    (hg : g ≠ 0) : Nonempty (Retract S Y) :=
  have := isSplitEpi_of_nonzero_to_simple hY hg
  ⟨⟨section_ g, g, IsSplitEpi.id g⟩⟩

/-- A simple object maps nontrivially to a semisimple object exactly when the semisimple object
maps nontrivially to it. -/
theorem exists_nonzero_from_simple_iff_exists_nonzero_to_simple (hY : IsSemisimpleObject Y) :
    (∃ f : S ⟶ Y, f ≠ 0) ↔ ∃ g : Y ⟶ S, g ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨r⟩ := nonempty_retract_of_nonzero_from_simple hY hf
    exact ⟨r.r, r.r_ne_zero (Simple.not_isZero S)⟩
  · rintro ⟨g, hg⟩
    obtain ⟨r⟩ := nonempty_retract_of_nonzero_to_simple hY hg
    exact ⟨r.i, r.i_ne_zero (Simple.not_isZero S)⟩

end Schur

/-- A nonzero semisimple object receives a nonzero morphism from a simple object: the inclusion of
a summand of a decomposition into simple objects. -/
theorem exists_simple_hom_ne_zero {C : Type*} [Category* C] [HasZeroMorphisms C] {Y : C}
    (h : IsSemisimpleObject Y) (hY : ¬IsZero Y) :
    ∃ (S : C) (_ : Simple S) (f : S ⟶ Y), f ≠ 0 := by
  obtain ⟨ι, _, a, ha, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp h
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
  let h := IsSemisimpleObject.iff_exists_biproduct_simples.mp (isSemisimpleObject Y)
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
  obtain ⟨ι, _, f, hf, _, ⟨e⟩⟩ :=
    IsSemisimpleObject.iff_exists_biproduct_simples.mp (isSemisimpleObject X)
  -- A monomorphism out of a simple object is nonzero, hence split.
  have (i : ι) : Injective (f i) := by
    have := hf i
    exact (injective_iff_forall_isSplitMono _).2 fun Y g _ ↦
      isSplitMono_of_nonzero_from_simple (isSemisimpleObject Y) fun hg ↦
        Simple.not_isZero (f i) (IsZero.of_mono_eq_zero g hg)
  exact Injective.of_iso e.symm inferInstance

/-- Every monomorphism of a finite semisimple category splits. -/
instance splitMonoCategory : SplitMonoCategory C :=
  ⟨fun f _ ↦ (injective_iff_forall_isSplitMono _).1 inferInstance f⟩

end IsFiniteSemisimpleCategory

/-- A functor into a category whose objects are semisimple is essentially surjective if every
simple object is in its essential image and that image is closed under finite products. The empty
product provides the zero object. -/
theorem _root_.CategoryTheory.Functor.essSurj_of_simple_mem_essImage
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.essImage.IsClosedUnderFiniteProducts]
    (hD : ∀ Y : D, IsSemisimpleObject Y)
    (h : ∀ Y : D, Simple Y → F.essImage Y) : F.EssSurj := by
  refine ⟨fun Y ↦ ?_⟩
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ :=
    IsSemisimpleObject.iff_exists_biproduct_simples.mp (hD Y)
  refine F.essImage.prop_of_iso e.symm ?_
  exact F.essImage.prop_of_isLimit_fan (biproduct.isLimit S) fun i ↦ h (S i) (hS i)

/-- The images under a functor preserving finite coproducts of the morphisms from simple objects
into a semisimple object `X` are jointly epimorphic: two morphisms out of `F.obj X` agreeing after
precomposition with every `F.map s`, for `s : S ⟶ X` with `S` simple, are equal. -/
theorem _root_.CategoryTheory.Functor.hom_ext_of_simple {C D : Type*} [Category* C]
    [HasZeroMorphisms C] [Category* D] (F : C ⥤ D) [PreservesFiniteCoproducts F] {X : C}
    (hX : IsSemisimpleObject X) {Z : D} {f g : F.obj X ⟶ Z}
    (h : ∀ (S : C) [Simple S] (s : S ⟶ X), F.map s ≫ f = F.map s ≫ g) : f = g := by
  obtain ⟨ι, _, a, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hX
  -- `F` preserves the coproduct `⨁ a`, so it suffices to compare on the summands.
  rw [← cancel_epi (F.map e.inv)]
  refine (isColimitOfPreserves F (biproduct.isColimit a)).hom_ext fun ⟨i⟩ ↦ ?_
  simpa using h (a i) (biproduct.ι a i ≫ e.inv)

/-- A nonzero morphism into the image `F.obj X` of a semisimple object under a functor preserving
finite products gives a nonzero morphism into `F.obj W` for some simple constituent `W` of `X`: a
summand of a decomposition of `X` into simple objects. -/
theorem _root_.CategoryTheory.Functor.exists_simple_of_nonzero_to_obj {C D : Type*} [Category* C]
    [HasZeroMorphisms C] [Category* D] [HasZeroMorphisms D] (F : C ⥤ D)
    [PreservesFiniteProducts F] {X : C} (hX : IsSemisimpleObject X) {U : D} {f : U ⟶ F.obj X}
    (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ F.obj W) (j : W ⟶ X), g ≠ 0 ∧ j ≠ 0 := by
  obtain ⟨ι, _, a, ha, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hX
  obtain ⟨i, hi⟩ : ∃ i, f ≫ F.map (e.hom ≫ biproduct.π a i) ≠ 0 := by
    by_contra! h
    -- `F` preserves the product `⨁ a`, so `f` vanishes if its components do.
    refine hf ((cancel_mono (F.map e.hom)).1 ?_)
    refine (isLimitOfPreserves F (biproduct.isLimit a)).hom_ext fun ⟨i⟩ ↦ ?_
    simpa using h i
  exact ⟨a i, ha i, _, biproduct.ι a i ≫ e.inv, hi,
    fun h ↦ Simple.not_isZero (a i) (.of_mono_eq_zero _ h)⟩

/-- A nonzero morphism `f : X ⟶ Y` of semisimple objects stays nonzero on some simple object
mapping to `X`: there is a nonzero `a : S ⟶ X` with `S` simple and `a ≫ f` a split
monomorphism. -/
theorem exists_simple_isSplitMono_comp_of_ne_zero {C : Type*} [Category* C] [Preadditive C]
    [HasKernels C] {X Y : C} (hX : IsSemisimpleObject X) (hY : IsSemisimpleObject Y)
    {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (a : S ⟶ X), a ≠ 0 ∧ IsSplitMono (a ≫ f) := by
  by_contra! h
  -- Otherwise `f` vanishes on every morphism from a simple object, hence is zero.
  refine hf <| (𝟭 C).hom_ext_of_simple hX fun S _ s ↦ ?_
  rw [Functor.id_map, comp_zero]
  by_contra hs
  exact h S inferInstance s (by rintro rfl; exact hs (zero_comp))
    (isSplitMono_of_nonzero_from_simple hY hs)

/-- A morphism `X ⟶ Z` of semisimple objects is determined by its composites with the morphisms
`Z ⟶ X`. -/
theorem _root_.CategoryTheory.IsSemisimpleObject.hom_ext_of_forall_comp_eq {C : Type*}
    [Category* C] [Preadditive C] [HasKernels C] {X Z : C} (hX : IsSemisimpleObject X)
    (hZ : IsSemisimpleObject Z) {a b : X ⟶ Z} (h : ∀ m : Z ⟶ X, a ≫ m = b ≫ m) : a = b := by
  rw [← sub_eq_zero]
  by_contra hab
  -- Some nonzero `p : S ⟶ X` from a simple object makes `p ≫ (a - b)` admit a retraction.
  obtain ⟨S, _, p, hp, _⟩ := exists_simple_isSplitMono_comp_of_ne_zero hX hZ hab
  refine hp ?_
  calc
    p = (p ≫ (a - b)) ≫ retraction (p ≫ (a - b)) ≫ p := by
      rw [← Category.assoc, IsSplitMono.id, Category.id_comp]
    _ = p ≫ (a - b) ≫ retraction (p ≫ (a - b)) ≫ p := Category.assoc _ _ _
    _ = 0 := by rw [Preadditive.sub_comp, h, sub_self, comp_zero]

/-- In a finite semisimple category, a natural transformation out of a functor preserving finite
coproducts is determined by its components at the simple objects. -/
theorem natTrans_ext_of_simple {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {D : Type u'} [Category.{v'} D]
    {F G : C ⥤ D} [PreservesFiniteCoproducts F] {α β : F ⟶ G}
    (h : ∀ (X : C) [Simple X], α.app X = β.app X) : α = β := by
  ext X
  refine F.hom_ext_of_simple (IsFiniteSemisimpleCategory.isSemisimpleObject X) fun S _ s ↦ ?_
  rw [α.naturality, β.naturality, h]

end TauCeti
