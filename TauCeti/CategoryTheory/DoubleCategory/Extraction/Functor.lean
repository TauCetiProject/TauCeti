/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Square

/-!
# Extraction of represented double functors

A represented implicit double functor induces a strict double functor between the extracted
double categories, provided both generator bicategories of each endpoint are strict. Objects
and edges use the original object and generator maps; squares use the original cell map with
its singleton boundaries identified. Preservation of the chosen comparisons ensures that
represented square identities and pastings are preserved.

Extraction respects identity and composition as equalities of double functors. Consequently
it also extracts represented double isomorphisms, with strict two-sided inverse laws.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Proposition 3.13.
* Geb's [strict double category formalization](https://github.com/anoma/geb/blob/main/geb-lean/GebLean/Utilities/DoubleCategory.lean)
  uses an internal-category-in-`Cat` presentation; extraction here uses the existing
  boundary-indexed presentation.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation} {R₃ : D₃.Representation}
  [Bicategory.Strict R₁.horizontal.GeneratorBicategory]
  [Bicategory.Strict R₁.vertical.GeneratorBicategory]
  [Bicategory.Strict R₂.horizontal.GeneratorBicategory]
  [Bicategory.Strict R₂.vertical.GeneratorBicategory]
  [Bicategory.Strict R₃.horizontal.GeneratorBicategory]
  [Bicategory.Strict R₃.vertical.GeneratorBicategory]

namespace RepresentedImplicitDoubleFunctor

/-- Extract a represented implicit double functor to the strict double categories on
its generators. The exposed body makes its boundary maps compute in square types. -/
@[expose]
def extract (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    StrictDoubleFunctor R₁.extract R₂.extract where
  obj := F.obj
  hMap := F.hGenerator
  hMap_id := F.horizontal.map_unit
  hMap_comp := F.horizontal.map_mul
  vMap := F.vGenerator
  vMap_id := F.vertical.map_unit
  vMap_comp := F.vertical.map_mul
  map := F.toImplicitDoubleFunctor.mapSquare
  map_hId l := by
    erw [R₂.extract_cast, R₁.extract_hId, R₂.extract_hId]
    exact F.horizontal.mapSquare_hId (S₁ := R₁) (S₂ := R₂) l
  map_vId p := by
    erw [R₂.extract_cast, R₁.extract_vId, R₂.extract_vId]
    exact ImplicitDoubleFunctor.PreservesHorizontalRepresentation.mapSquare_vId
      (S₁ := R₁) (S₂ := R₂) F.vertical p
  map_hComp α β := by
    erw [R₂.extract_cast, R₁.extract_hComp, R₂.extract_hComp]
    exact F.horizontal.mapSquare_hComp (S₁ := R₁) (S₂ := R₂) α β
  map_vComp α β := by
    erw [R₂.extract_cast, R₁.extract_vComp, R₂.extract_vComp]
    exact ImplicitDoubleFunctor.PreservesHorizontalRepresentation.mapSquare_vComp
      (S₁ := R₁) (S₂ := R₂) F.vertical α β

@[simp]
theorem extract_obj (F : RepresentedImplicitDoubleFunctor R₁ R₂) (a : O₁) :
    F.extract.obj a = F.obj a := (rfl)

@[simp]
theorem extract_hMap (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b : O₁}
    (p : @Quiver.Hom O₁ H₁ a b) : F.extract.hMap p = F.hGenerator p := (rfl)

@[simp]
theorem extract_vMap (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b : O₁}
    (l : @Quiver.Hom O₁ V₁ a b) : F.extract.vMap l = F.vGenerator l := (rfl)

/-- Extraction retains the square action of the original implicit double functor. -/
@[simp]
theorem extract_map (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c d : O₁}
    {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ c d}
    {l : @Quiver.Hom O₁ V₁ a c} {r : @Quiver.Hom O₁ V₁ b d}
    (α : D₁.Square p q l r) :
    F.extract.map α = F.toImplicitDoubleFunctor.mapSquare α := (rfl)

/-- Extraction takes the identity represented functor to the identity double functor. -/
@[simp]
theorem extract_id : (id R₁).extract = StrictDoubleFunctor.id R₁.extract := by
  refine StrictDoubleFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) ?_
  intro a b c d p q l r α
  exact heq_of_eq (ImplicitDoubleFunctor.id_mapSquare α)

/-- Extraction preserves composition as equality of full strict double functors. -/
@[simp]
theorem extract_comp (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (G : RepresentedImplicitDoubleFunctor R₂ R₃) :
    (F.comp G).extract = F.extract.comp G.extract := by
  refine StrictDoubleFunctor.hext (F := (F.comp G).extract)
    (G := F.extract.comp G.extract) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
      (fun _ ↦ HEq.rfl) ?_
  intro a b c d p q l r α
  apply heq_of_eq
  exact ImplicitDoubleFunctor.comp_mapSquare F.toImplicitDoubleFunctor G.toImplicitDoubleFunctor α

end RepresentedImplicitDoubleFunctor

namespace RepresentedImplicitDoubleIso

/-- Extract a represented double isomorphism. Its inverse is the extraction of the given
inverse, and its strict inverse laws follow from functoriality of extraction. The exposed body
lets its boundary maps compute in square types. -/
@[expose]
def extract (e : RepresentedImplicitDoubleIso R₁ R₂) : StrictDoubleIso R₁.extract R₂.extract where
  hom := e.hom.extract
  inv := e.inv.extract
  hom_inv_id := by
    rw [← RepresentedImplicitDoubleFunctor.extract_comp, e.hom_inv_id,
      RepresentedImplicitDoubleFunctor.extract_id]
  inv_hom_id := by
    rw [← RepresentedImplicitDoubleFunctor.extract_comp, e.inv_hom_id,
      RepresentedImplicitDoubleFunctor.extract_id]

@[simp]
theorem extract_hom (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.extract.hom = e.hom.extract := (rfl)

@[simp]
theorem extract_inv (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.extract.inv = e.inv.extract := (rfl)

/-- Extraction preserves identity double isomorphisms. -/
@[simp]
theorem extract_refl : (refl R₁).extract = StrictDoubleIso.refl R₁.extract := by
  apply StrictDoubleIso.ext
  simp

/-- Extraction commutes with taking the inverse double isomorphism. -/
@[simp]
theorem extract_symm (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.symm.extract = e.extract.symm := by
  apply StrictDoubleIso.ext
  simp

/-- Extraction preserves composition of double isomorphisms. -/
@[simp]
theorem extract_trans (e : RepresentedImplicitDoubleIso R₁ R₂)
    (e' : RepresentedImplicitDoubleIso R₂ R₃) :
    (e.trans e').extract = e.extract.trans e'.extract := by
  apply StrictDoubleIso.ext
  simp

end RepresentedImplicitDoubleIso

end TauCeti
