/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Isomorphisms modulo the Serre class of zero objects

For the Serre class of zero objects of an abelian category, an isomorphism modulo the class is an
isomorphism (`CategoryTheory.ObjectProperty.isoModSerre_isZero_iff`). This recovers statements
about isomorphisms as the zero-object case of their versions modulo a Serre class.

A monomorphism modulo a Serre class `P` into an object of `P` has its source in `P`
(`CategoryTheory.ObjectProperty.prop_of_monoModSerre`): the source is an extension of a subobject
of the target by the kernel. Dually, the target of an epimorphism modulo `P` from an object of `P`
is in `P` (`CategoryTheory.ObjectProperty.prop_of_epiModSerre`), so that `P` is invariant under
isomorphisms modulo `P` (`CategoryTheory.ObjectProperty.prop_iff_of_isoModSerre`).

Whether a morphism is an epimorphism modulo `P` depends only on its image
(`CategoryTheory.ObjectProperty.epiModSerre_iff_of_imageSubobject_eq`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- A morphism is an isomorphism modulo the Serre class of zero objects if and only if it is an
isomorphism. -/
lemma isoModSerre_isZero_iff {X Y : C} (f : X ⟶ Y) :
    isoModSerre IsZero f ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isoModSerre_of_isIso _ f⟩
  have := Preadditive.mono_of_isZero_kernel _ h.1
  have := Preadditive.epi_of_isZero_cokernel _ h.2
  exact isIso_of_mono_of_epi f

/-- An isomorphism modulo a Serre class is a monomorphism modulo that class. -/
lemma isoModSerre_le_monoModSerre (P : ObjectProperty C) [P.IsSerreClass] :
    P.isoModSerre ≤ P.monoModSerre :=
  fun _ _ _ hf ↦ hf.1

/-- If `f : X ⟶ Y` is a monomorphism modulo a Serre class `P` and `Y` lies in `P`, then so does
`X`. -/
lemma prop_of_monoModSerre (P : ObjectProperty C) [P.IsSerreClass] {X Y : C} {f : X ⟶ Y}
    (hf : P.monoModSerre f) (hY : P Y) : P X :=
  P.prop_X₂_of_exact (ShortComplex.exact_kernel f) hf hY

/-- If `f : X ⟶ Y` is an epimorphism modulo a Serre class `P` and `X` lies in `P`, then so does
`Y`. -/
lemma prop_of_epiModSerre (P : ObjectProperty C) [P.IsSerreClass] {X Y : C} {f : X ⟶ Y}
    (hf : P.epiModSerre f) (hX : P X) : P Y :=
  P.prop_X₂_of_exact (ShortComplex.exact_cokernel f) hX hf

/-- If `f : X ⟶ Y` is an isomorphism modulo a Serre class `P`, then `X` lies in `P` if and only if
`Y` does. -/
lemma prop_iff_of_isoModSerre (P : ObjectProperty C) [P.IsSerreClass] {X Y : C} {f : X ⟶ Y}
    (hf : P.isoModSerre f) : P X ↔ P Y :=
  ⟨P.prop_of_epiModSerre hf.2, P.prop_of_monoModSerre hf.1⟩

/-- A morphism is an epimorphism modulo a Serre class `P` if and only if the inclusion of its image
is. -/
lemma epiModSerre_imageSubobject_arrow_iff (P : ObjectProperty C) [P.IsSerreClass] {X Y : C}
    (f : X ⟶ Y) : P.epiModSerre (imageSubobject f).arrow ↔ P.epiModSerre f := by
  rw [epiModSerre_iff, epiModSerre_iff]
  exact P.prop_iff_of_iso ((cokernelEpiComp _ (factorThruImageSubobject f)).symm ≪≫
    cokernelIsoOfEq (imageSubobject_arrow_comp f))

/-- Of two morphisms with the same image, one is an epimorphism modulo a Serre class `P` if and only
if the other is. -/
lemma epiModSerre_iff_of_imageSubobject_eq (P : ObjectProperty C) [P.IsSerreClass] {X X' Y : C}
    {f : X ⟶ Y} {g : X' ⟶ Y} (h : imageSubobject f = imageSubobject g) :
    P.epiModSerre f ↔ P.epiModSerre g := by
  rw [← P.epiModSerre_imageSubobject_arrow_iff f, h, P.epiModSerre_imageSubobject_arrow_iff]

end CategoryTheory.ObjectProperty
