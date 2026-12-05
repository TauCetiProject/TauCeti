/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

/-!
# Yoneda extensions in an extension-closed full subcategory

Let `P` be an extension-closed property of an exact category `(C, E)`, and give
`P.FullSubcategory` the induced exact structure. For objects `Z` and `X` of the subcategory, the
middle term of every conflation `X ⟶ Y ⟶ Z` of `E` lies in `P`, and the inclusion is fully
faithful. So the inclusion identifies the Yoneda extensions of `Z` by `X` in the subcategory with
those in `C` (`TauCeti.ExactStructure.fullSubcategoryExt1Equiv`).

## Main definitions

* `TauCeti.ExactStructure.Extension.toAmbient` and `TauCeti.ExactStructure.Extension.ofAmbient`:
  extensions in the subcategory, and extensions in `C` of objects of the subcategory.
* `TauCeti.ExactStructure.fullSubcategoryExt1Equiv`: the bijection
  `Ext¹_P(Z, X) ≃ Ext¹_E(Z, X)`.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
  (hP : E.IsExtensionClosed P) {Z X : P.FullSubcategory}

namespace Extension

/-- An extension in the full subcategory, as an extension in `C`. -/
@[expose, simps]
def toAmbient (e : (E.fullSubcategory P hP).Extension Z X) : E.Extension Z.obj X.obj where
  obj := e.obj.obj
  f := e.f.hom
  g := e.g.hom
  zero := by rw [← ObjectProperty.FullSubcategory.comp_hom, e.zero]; rfl
  conflation := (fullSubcategory_conflation_iff hP _).1 e.conflation

/-- An extension in `C` of objects of the subcategory, as an extension in the subcategory: its
middle term lies in `P` since `P` is closed under extensions. -/
@[expose, simps]
def ofAmbient (e : E.Extension Z.obj X.obj) : (E.fullSubcategory P hP).Extension Z X where
  obj := ⟨e.obj, hP.prop_X₂ e.conflation X.property Z.property⟩
  f := ObjectProperty.homMk e.f
  g := ObjectProperty.homMk e.g
  zero := by ext; simp
  conflation := (fullSubcategory_conflation_iff hP _).2 e.conflation

variable {hP}

/-- Yoneda equivalent extensions in the subcategory are Yoneda equivalent in `C`. -/
theorem Rel.toAmbient {e e' : (E.fullSubcategory P hP).Extension Z X} (h : e.Rel e') :
    (e.toAmbient hP).Rel (e'.toAmbient hP) := by
  obtain ⟨φ, h₁, h₂⟩ := (rel_def _ _).1 h
  exact (rel_def _ _).2 ⟨φ.hom, congrArg (·.hom) h₁, congrArg (·.hom) h₂⟩

/-- Yoneda equivalent extensions in `C` are Yoneda equivalent in the subcategory, since the
inclusion is full. -/
theorem Rel.ofAmbient {e e' : E.Extension Z.obj X.obj} (h : e.Rel e') :
    (ofAmbient hP e).Rel (ofAmbient hP e') := by
  obtain ⟨φ, h₁, h₂⟩ := (rel_def _ _).1 h
  exact (rel_def _ _).2 ⟨ObjectProperty.homMk φ, by ext; exact h₁, by ext; exact h₂⟩

end Extension

variable (Z X) in
/-- **Yoneda extensions in an extension-closed full subcategory are those of the ambient exact
category.** -/
noncomputable def fullSubcategoryExt1Equiv :
    (E.fullSubcategory P hP).Ext1 Z X ≃ E.Ext1 Z.obj X.obj where
  toFun := Ext1.lift (fun e ↦ Ext1.mk (e.toAmbient hP)) fun _ _ h ↦
    (Ext1.mk_eq_mk_iff _ _).2 h.toAmbient
  invFun := Ext1.lift (fun e ↦ Ext1.mk (Extension.ofAmbient hP e)) fun _ _ h ↦
    (Ext1.mk_eq_mk_iff _ _).2 h.ofAmbient
  left_inv ξ := by
    induction ξ using Ext1.induction with
    | h e =>
      rw [Ext1.lift_mk, Ext1.lift_mk, Ext1.mk_eq_mk_iff]
      exact (Extension.rel_def _ _).2 ⟨𝟙 e.obj, Category.comp_id _, Category.id_comp _⟩
  right_inv ξ := by
    induction ξ using Ext1.induction with
    | h e =>
      rw [Ext1.lift_mk, Ext1.lift_mk]
      rfl

@[simp]
theorem fullSubcategoryExt1Equiv_mk (e : (E.fullSubcategory P hP).Extension Z X) :
    fullSubcategoryExt1Equiv hP Z X (Ext1.mk e) = Ext1.mk (e.toAmbient hP) :=
  Ext1.lift_mk _ _ _

@[simp]
theorem fullSubcategoryExt1Equiv_symm_mk (e : E.Extension Z.obj X.obj) :
    (fullSubcategoryExt1Equiv hP Z X).symm (Ext1.mk e) = Ext1.mk (Extension.ofAmbient hP e) :=
  Ext1.lift_mk _ _ _

end TauCeti.ExactStructure
