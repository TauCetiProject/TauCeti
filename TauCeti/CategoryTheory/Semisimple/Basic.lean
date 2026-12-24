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
public import TauCeti.CategoryTheory.Abelian.Injective.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Pi.NatTransSplitSimple
public import TauCeti.CategoryTheory.Simple.Basic
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# Finite semisimple categories

An abelian category is finite semisimple when every object is isomorphic to a finite biproduct of
simple objects. This file introduces that property and proves that it is invariant under
equivalence of categories. In a finite semisimple category every object is injective, so every
monomorphism splits: a monomorphism out of a simple object splits by Schur's lemma, and a finite
biproduct of injective objects is injective.

The decomposition condition is independent of a choice of coefficient field. Linearity and
finite-dimensionality of morphism spaces are separate hypotheses when they are needed.

## Main results

* `TauCeti.IsFiniteSemisimpleCategory`: every object is a finite biproduct of simple objects.
* `TauCeti.IsFiniteSemisimpleCategory.SimpleDecomp`,
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleDecomp`,
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleIndex`,
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleFamily`, and
  `TauCeti.IsFiniteSemisimpleCategory.chosenSimpleIso`: the chosen finite biproduct decomposition
  of an object into simple objects.
* `TauCeti.IsFiniteSemisimpleCategory.of_equivalence`: transport finite semisimplicity across an
  equivalence.
* `TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_of_isZero`,
  `TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_of_simple` and
  `TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_biprod`: zero objects and simple
  objects are finite biproducts of simple objects, and such decompositions combine along `⊞`.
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
* `TauCeti.natTrans_ext_of_simpleClasses`: it is enough to compare the components at the chosen
  representatives of simple classes.
* `TauCeti.natIsoOfSimpleClasses`: isomorphisms prescribed at those representatives extend to a
  natural isomorphism when they form a split simple family.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

/-- An abelian category is finite semisimple if every object is isomorphic to a finite biproduct
of simple objects. -/
class IsFiniteSemisimpleCategory (C : Type u) [Category.{v} C] [Abelian C] : Prop where
  /-- Every object is isomorphic to a finite biproduct of simple objects. -/
  exists_biproduct_simples : ∀ X : C, ∃ (ι : Type) (_ : Fintype ι) (f : ι → C)
    (_ : ∀ i, Simple (f i)) (_ : HasBiproduct f), Nonempty (X ≅ ⨁ f)

namespace IsFiniteSemisimpleCategory

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Finite semisimplicity is preserved by an equivalence of abelian categories. -/
theorem of_equivalence (e : C ≌ D) [IsFiniteSemisimpleCategory C] :
    IsFiniteSemisimpleCategory D where
  exists_biproduct_simples X := by
    obtain ⟨ι, _, f, _, _, ⟨i⟩⟩ := exists_biproduct_simples (e.inverse.obj X)
    exact ⟨ι, inferInstance, fun j ↦ e.functor.obj (f j), fun j ↦ simple_obj e.functor (f j),
      inferInstance, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso i ≪≫ e.functor.mapBiproduct f⟩⟩

/-- Equivalent abelian categories are finite semisimple simultaneously. -/
theorem iff_of_equivalence (e : C ≌ D) :
    IsFiniteSemisimpleCategory C ↔ IsFiniteSemisimpleCategory D :=
  ⟨fun _ ↦ of_equivalence e, fun _ ↦ of_equivalence e.symm⟩

end Abelian

section Biproducts

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A zero object is the biproduct of the empty family of simple objects. -/
theorem exists_biproduct_simples_of_isZero {X : C} (hX : IsZero X) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → C) (_ : ∀ i, Simple (f i)) (_ : HasBiproduct f),
      Nonempty (X ≅ ⨁ f) := by
  -- The zero object `X` itself is a biproduct of the empty family.
  have : HasBiproduct (Empty.elim : Empty → C) := HasBiproduct.mk
    { bicone := { pt := X, π := fun i ↦ i.elim, ι := fun i ↦ i.elim, ι_π := fun i ↦ i.elim }
      isBilimit :=
        { isLimit := (isLimitEquivIsTerminalOfIsEmpty C _).symm hX.isTerminal
          isColimit := (isColimitEquivIsInitialOfIsEmpty C _).symm hX.isInitial } }
  exact ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, this,
    ⟨hX.iso (isZero_biproduct_of_isEmpty _)⟩⟩

/-- A simple object is the biproduct of the family consisting of itself. -/
theorem exists_biproduct_simples_of_simple (X : C) [Simple X] :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → C) (_ : ∀ i, Simple (f i)) (_ : HasBiproduct f),
      Nonempty (X ≅ ⨁ f) :=
  ⟨Unit, inferInstance, fun _ ↦ X, fun _ ↦ inferInstance, inferInstance,
    ⟨(biproductUniqueIso fun _ : Unit ↦ X).symm⟩⟩

/-- Decompositions of `X` and `Y` into finite biproducts of simple objects combine to one of
`X ⊞ Y`. -/
theorem exists_biproduct_simples_biprod {X Y : C} [HasBinaryBiproduct X Y]
    (hX : ∃ (ι : Type) (_ : Fintype ι) (f : ι → C) (_ : ∀ i, Simple (f i)) (_ : HasBiproduct f),
      Nonempty (X ≅ ⨁ f))
    (hY : ∃ (ι : Type) (_ : Fintype ι) (f : ι → C) (_ : ∀ i, Simple (f i)) (_ : HasBiproduct f),
      Nonempty (Y ≅ ⨁ f)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → C) (_ : ∀ i, Simple (f i)) (_ : HasBiproduct f),
      Nonempty (X ⊞ Y ≅ ⨁ f) := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := hX
  obtain ⟨κ, hκ, g, hg, hbg, ⟨d⟩⟩ := hY
  have : HasBinaryBiproduct (⨁ f) (⨁ g) := hasBinaryBiproduct_of_iso e d
  have : HasBiproduct (Sum.elim f g) := hasBiproduct_sum_elim f g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim f g, fun | .inl i => hf i | .inr j => hg j,
    inferInstance, ⟨biprod.mapIso e d ≪≫ (biproductSumIso f g).symm⟩⟩

end Biproducts

end IsFiniteSemisimpleCategory

/-- In a finite semisimple category, a nonzero morphism out of a simple object is a split
monomorphism. -/
theorem isSplitMono_of_nonzero_from_simple {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {S Z : C} [Simple S] {f : S ⟶ Z} (hf : f ≠ 0) :
    IsSplitMono f := by
  obtain ⟨ι, _, g, hg, hbg, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z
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
  obtain ⟨ι, _, a, ha, hba, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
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
  obtain ⟨ι, _, a, ha, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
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
  let h := exists_biproduct_simples Y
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
  obtain ⟨ι, _, f, hf, hbf, ⟨e⟩⟩ := exists_biproduct_simples X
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
  obtain ⟨ι, hι, a, ha, hba, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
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

/-- In a finite semisimple category, natural transformations out of an additive functor
are determined by their components at the chosen representatives of simple classes. -/
theorem natTrans_ext_of_simpleClasses {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    {F G : C ⥤ D} [F.Additive] {α β : F ⟶ G}
    (h : ∀ S : SimpleClasses C, α.app S.repr = β.app S.repr) : α = β := by
  apply natTrans_ext_of_simple
  intro X hX
  let e := SimpleClasses.classOfReprIso X
  apply (cancel_epi (F.map e.hom)).1
  rw [α.naturality, h, ← β.naturality]

section NatIsoOfSimpleClasses

variable {k : Type*} [CommSemiring k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
variable {F G : C ⥤ D} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
variable (hS : IsSplitSimpleFamily k (fun S : SimpleClasses C ↦ S.repr))
variable (e : ∀ S : SimpleClasses C, F.obj S.repr ≅ G.obj S.repr)

private noncomputable def natIsoOfSimpleClassesPiHom :
    Pi.eval (fun _ : Unit ↦ C) () ⋙ F ⟶ Pi.eval (fun _ : Unit ↦ C) () ⋙ G :=
  (IsSplitSimpleFamily.natTransEquiv _ _ (fun _ : Unit ↦ hS)).symm
    (fun s ↦ (e (s ())).hom)

private noncomputable def natIsoOfSimpleClassesPiInv :
    Pi.eval (fun _ : Unit ↦ C) () ⋙ G ⟶ Pi.eval (fun _ : Unit ↦ C) () ⋙ F :=
  (IsSplitSimpleFamily.natTransEquiv _ _ (fun _ : Unit ↦ hS)).symm
    (fun s ↦ (e (s ())).inv)

private theorem natIsoOfSimpleClassesPiHom_app (s : Unit → SimpleClasses C) :
    (natIsoOfSimpleClassesPiHom hS e).app (fun t ↦ (s t).repr) = (e (s ())).hom :=
  IsSplitSimpleFamily.natTransEquiv_symm_apply_app_self
    (Φ := Pi.eval (fun _ : Unit ↦ C) () ⋙ F)
    (Ψ := Pi.eval (fun _ : Unit ↦ C) () ⋙ G)
    (fun _ : Unit ↦ hS) (fun s ↦ (e (s ())).hom) s

private theorem natIsoOfSimpleClassesPiInv_app (s : Unit → SimpleClasses C) :
    (natIsoOfSimpleClassesPiInv hS e).app (fun t ↦ (s t).repr) = (e (s ())).inv :=
  IsSplitSimpleFamily.natTransEquiv_symm_apply_app_self
    (Φ := Pi.eval (fun _ : Unit ↦ C) () ⋙ G)
    (Ψ := Pi.eval (fun _ : Unit ↦ C) () ⋙ F)
    (fun _ : Unit ↦ hS) (fun s ↦ (e (s ())).inv) s

private noncomputable def natIsoOfSimpleClassesPiIso :
    Pi.eval (fun _ : Unit ↦ C) () ⋙ F ≅ Pi.eval (fun _ : Unit ↦ C) () ⋙ G where
  hom := natIsoOfSimpleClassesPiHom hS e
  inv := natIsoOfSimpleClassesPiInv hS e
  hom_inv_id := by
    apply (IsSplitSimpleFamily.natTransEquiv _ _ (fun _ : Unit ↦ hS)).injective
    funext s
    simp only [IsSplitSimpleFamily.natTransEquiv_apply, NatTrans.comp_app, NatTrans.id_app]
    erw [natIsoOfSimpleClassesPiHom_app, natIsoOfSimpleClassesPiInv_app]
    exact (e (s ())).hom_inv_id
  inv_hom_id := by
    apply (IsSplitSimpleFamily.natTransEquiv _ _ (fun _ : Unit ↦ hS)).injective
    funext s
    simp only [IsSplitSimpleFamily.natTransEquiv_apply, NatTrans.comp_app, NatTrans.id_app]
    erw [natIsoOfSimpleClassesPiInv_app, natIsoOfSimpleClassesPiHom_app]
    exact (e (s ())).inv_hom_id

/-- Isomorphisms prescribed on a split family of representatives of simple classes extend to a
natural isomorphism between additive linear functors. -/
noncomputable def natIsoOfSimpleClasses : F ≅ G :=
  NatIso.ofComponents (fun X ↦ (natIsoOfSimpleClassesPiIso hS e).app (fun _ : Unit ↦ X))
    (fun f ↦ (natIsoOfSimpleClassesPiIso hS e).hom.naturality (fun _ : Unit ↦ f))

/-- The forward component of `natIsoOfSimpleClasses` at a chosen simple representative is the
prescribed forward isomorphism. -/
@[simp] theorem natIsoOfSimpleClasses_hom_app_repr (S : SimpleClasses C) :
    (natIsoOfSimpleClasses hS e).hom.app S.repr = (e S).hom := by
  simp only [natIsoOfSimpleClasses, NatIso.ofComponents_hom_app, Iso.app_hom,
    natIsoOfSimpleClassesPiIso]
  exact natIsoOfSimpleClassesPiHom_app hS e (fun _ ↦ S)

/-- The inverse component of `natIsoOfSimpleClasses` at a chosen simple representative is the
prescribed inverse isomorphism. -/
@[simp] theorem natIsoOfSimpleClasses_inv_app_repr (S : SimpleClasses C) :
    (natIsoOfSimpleClasses hS e).inv.app S.repr = (e S).inv := by
  simp only [natIsoOfSimpleClasses, NatIso.ofComponents_inv_app, Iso.app_inv,
    natIsoOfSimpleClassesPiIso]
  exact natIsoOfSimpleClassesPiInv_app hS e (fun _ ↦ S)

end NatIsoOfSimpleClasses

end TauCeti
