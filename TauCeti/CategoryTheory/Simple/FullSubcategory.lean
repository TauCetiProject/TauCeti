/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Simple.Classes
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Simple objects and simple classes of a full subcategory

Let `C` be a category with zero morphisms, and let `P` be a property of objects of `C` which is
closed under subobjects and whose inclusion `P.ι` preserves monomorphisms. Then the simple objects
of the full subcategory of `P` are the simple objects of `C` which satisfy `P`
(`CategoryTheory.ObjectProperty.simple_obj_iff`), so its simple classes are the simple classes of
`C` whose representatives satisfy `P`. In particular they are finite in number if those of `C` are.

If `C` is preadditive with kernels, `P.ι` preserves monomorphisms automatically
(`CategoryTheory.ObjectProperty.preservesMonomorphisms_ι`).

## Main declarations

* `CategoryTheory.ObjectProperty.simple_obj_iff`: an object of the full subcategory is simple
  exactly when it is simple in `C`. `CategoryTheory.ObjectProperty.simple_mk` and
  `CategoryTheory.ObjectProperty.simple_obj` are the two implications. The first needs no closure
  under subobjects, and the second does not need that the inclusion preserves monomorphisms.
* `CategoryTheory.ObjectProperty.simpleClassesEquiv`: the simple classes of the full subcategory
  are those of `C` with a representative satisfying `P`.
* `CategoryTheory.ObjectProperty.simpleClassesEquivReprIso`: the chosen representatives of
  corresponding classes are isomorphic in `C`.
* `CategoryTheory.ObjectProperty.finite_simpleClasses_fullSubcategory_iff`: the full subcategory has
  finitely many simple classes exactly when `P` holds for finitely many simple classes of `C`.
-/

public section

noncomputable section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

section Simple

variable {P : ObjectProperty C}

/-- Let the inclusion of the full subcategory of `P` preserve monomorphisms. An object satisfying
`P` which is simple in the ambient category is simple in the full subcategory. This is not an
instance, because it would compete with `CategoryTheory.ObjectProperty.simple_obj`. -/
theorem simple_mk [P.ι.PreservesMonomorphisms] {X : C} [h : Simple X] (hX : P X) :
    Simple (⟨X, hX⟩ : P.FullSubcategory) :=
  have : Simple (P.ι.obj ⟨X, hX⟩) := by rwa [ι_obj]
  P.ι.simple_of_simple_obj _

/-- Let `P` be closed under subobjects. A simple object of the full subcategory of `P` is simple in
the ambient category. -/
instance simple_obj [P.IsClosedUnderSubobjects] (X : P.FullSubcategory) [Simple X] :
    Simple X.obj where
  mono_isIso_iff_nonzero {Y} f _ := by
    -- The subobject `f` of `X.obj` is a subobject `g` of `X` in the full subcategory.
    let g : (⟨Y, P.prop_of_mono f X.property⟩ : P.FullSubcategory) ⟶ X := homMk f
    have hgf : P.ι.map g = f := by simp [g]
    rw [← hgf, isIso_iff_of_reflects_iso g P.ι, Simple.mono_isIso_iff_nonzero g, ne_eq, ne_eq,
      P.ι.map_eq_zero_iff]

/-- Let `P` be closed under subobjects, and let the inclusion of its full subcategory preserve
monomorphisms. **An object of the full subcategory is simple exactly when it is simple in the
ambient category.** -/
theorem simple_obj_iff [P.ι.PreservesMonomorphisms] [P.IsClosedUnderSubobjects]
    (X : P.FullSubcategory) : Simple X.obj ↔ Simple X :=
  ⟨fun _ ↦ simple_mk X.property, fun _ ↦ inferInstance⟩

end Simple

variable (P : ObjectProperty C) [P.ι.PreservesMonomorphisms] [P.IsClosedUnderSubobjects]

/-- **The simple classes of a full subcategory.** Let `P` be closed under subobjects, and let the
inclusion of its full subcategory preserve monomorphisms. The simple classes of the full subcategory
are the simple classes of `C` whose representatives satisfy `P`. -/
def simpleClassesEquiv : SimpleClasses P.FullSubcategory ≃ {S : SimpleClasses C // P S.repr} :=
  .ofBijective (fun S ↦ ⟨.classOf S.repr.obj,
    P.prop_of_iso (SimpleClasses.classOfReprIso S.repr.obj).symm S.repr.property⟩) <| by
  refine ⟨fun S T h ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).1 (congrArg Subtype.val h)
    exact (SimpleClasses.eq_iff_nonempty_iso S T).2 ⟨P.isoMk e⟩
  · let X : P.FullSubcategory := ⟨T.val.repr, T.property⟩
    have : Simple X := simple_mk T.property
    -- `P.ι.obj Y` is `Y.obj` by definition, so `P.ι.mapIso` gives an isomorphism in `C`.
    exact ⟨.classOf X, Subtype.ext <|
      ((SimpleClasses.classOf_eq_iff_nonempty_iso (SimpleClasses.classOf X).repr.obj T.val.repr).2
        ⟨P.ι.mapIso (SimpleClasses.classOfReprIso X)⟩).trans (SimpleClasses.classOf_repr T.val)⟩

/-- The simple class of `C` which corresponds to a simple class `S` of the full subcategory is the
class of the representative of `S`. -/
theorem coe_simpleClassesEquiv_apply (S : SimpleClasses P.FullSubcategory) :
    (P.simpleClassesEquiv S : SimpleClasses C) = .classOf S.repr.obj := (rfl)

/-- The chosen representatives of corresponding simple classes are isomorphic in `C`. -/
def simpleClassesEquivReprIso (S : SimpleClasses P.FullSubcategory) :
    (P.simpleClassesEquiv S : SimpleClasses C).repr ≅ S.repr.obj :=
  eqToIso (congrArg SimpleClasses.repr (P.coe_simpleClassesEquiv_apply S)) ≪≫
    SimpleClasses.classOfReprIso S.repr.obj

/-- The class of a simple object `X` of the full subcategory corresponds to the class of `X` in
`C`. -/
@[simp]
theorem coe_simpleClassesEquiv_classOf (X : P.FullSubcategory) [Simple X] :
    (P.simpleClassesEquiv (.classOf X) : SimpleClasses C) = .classOf X.obj := by
  rw [coe_simpleClassesEquiv_apply, SimpleClasses.classOf_eq_iff_nonempty_iso]
  -- `P.ι.obj Y` is `Y.obj` by definition.
  exact ⟨P.ι.mapIso (SimpleClasses.classOfReprIso X)⟩

/-- A simple class of `C` whose representative satisfies `P` corresponds to the class of this
representative in the full subcategory. -/
theorem simpleClassesEquiv_symm_apply (T : {S : SimpleClasses C // P S.repr}) :
    P.simpleClassesEquiv.symm T =
      @SimpleClasses.classOf _ _ _ ⟨T.val.repr, T.property⟩ (simple_mk T.property) := by
  have := simple_mk T.property
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, coe_simpleClassesEquiv_classOf,
    SimpleClasses.classOf_repr]

/-- Let `P` be closed under subobjects, and let the inclusion of its full subcategory preserve
monomorphisms. The full subcategory has finitely many simple classes if
and only if `P` holds for the representatives of only finitely many simple classes of `C`. -/
theorem finite_simpleClasses_fullSubcategory_iff :
    Finite (SimpleClasses P.FullSubcategory) ↔ {S : SimpleClasses C | P S.repr}.Finite := by
  rw [P.simpleClassesEquiv.finite_iff, ← Set.coe_ofPred, Set.finite_coe_iff]

/-- If `C` has finitely many simple classes, so has the full subcategory of a property which is
closed under subobjects and whose inclusion preserves monomorphisms. -/
instance finite_simpleClasses_fullSubcategory [Finite (SimpleClasses C)] :
    Finite (SimpleClasses P.FullSubcategory) :=
  P.finite_simpleClasses_fullSubcategory_iff.2 (Set.toFinite _)

end CategoryTheory.ObjectProperty
