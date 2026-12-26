/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocalObjects
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Locality depends only on the saturation of a marking

If a representable takes the marked edges to equivalences, its homotopy
presheaf factors through the localization of the homotopy category, hence
it also takes every edge inverted by the localization to an equivalence.
-/

public section

open CategoryTheory Simplicial TauCeti

universe u

namespace SSet

open HomotopyCategory rightMappingSpace

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
  {W : Set (X _⦋1⦌)} {F : X ⟶ Y}

private theorem isIso_map_of_isLocalization {A B E : Type*}
    [Category* A] [Category* B] [Category* E] {P : MorphismProperty A}
    (L : A ⥤ B) [L.IsLocalization P] (T : A ⥤ E) (hT : P.IsInvertedBy T)
    {x y : A} (f : x ⟶ y) (h : IsIso (L.map f)) : IsIso (T.map f) := by
  rw [← NatIso.isIso_map_iff (Localization.fac T hT L), CategoryTheory.Functor.comp_map]
  infer_instance

/-- A local object tests every edge inverted by the localization, without
any requirement of a right adjoint. -/
theorem IsLocalization.isLocalObject_iff (h : IsLocalization F W) (z : X _⦋0⦌) :
    IsLocalObject W z ↔ IsLocalObject (invertedEdges F) z := by
  refine ⟨fun hz x y e he ↦ ?_, fun hz ↦ hz.mono (fun w hw ↦ ?_)⟩
  · let P := MorphismProperty.ofHoms fun w : W ↦ homMk (Edge.mk' (w : X _⦋1⦌))
    let T := ((bifunctor X).flip.obj (HomotopyCategory.mk z)).rightOp
    have hT : P.IsInvertedBy T := by
      rintro _ _ _ ⟨w⟩
      have := (isIso_precompClass_iff z (Edge.mk' w.val)).2 (hz _ w.property)
      change IsIso (precompClass z (homMk (Edge.mk' w.val))).op
      infer_instance
    have hl : (mapHomotopyCategory F).IsLocalization P := h.isLocalization_mapHomotopyCategory
    have hi : IsIso ((mapHomotopyCategory F).map (homMk e)) := by
      rw [mapHomotopyCategory_map_homMk]
      exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
        ((e.mem_invertedEdges_iff F).1 he)
    have ho : IsIso (precompClass z (homMk e)).op :=
      isIso_map_of_isLocalization (mapHomotopyCategory F) T hT (homMk e) hi
    exact (isIso_precompClass_iff z e).1 (isIso_of_op _)
  · exact ((Edge.mk' w).mem_invertedEdges_iff F).2
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
        (h.isIso_homotopyCategoryHomMk_map w hw))


/-- The full subquasicategory of objects local for a marking. -/
@[expose]
def localObjects (W : Set (X _⦋1⦌)) : X.Subcomplex :=
  X.fullEnhancedSubcategory (IsLocalObject W)

@[simp]
lemma mem_localObjects_obj_zero_iff (x : X _⦋0⦌) :
    x ∈ (localObjects W).obj (.op ⦋0⦌) ↔ IsLocalObject W x :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ x

instance : Quasicategory (localObjects W : SSet) :=
  inferInstanceAs (Quasicategory (X.fullEnhancedSubcategory _ : SSet))

instance : IsFullyFaithful (localObjects W).ι :=
  inferInstanceAs (IsFullyFaithful (X.fullEnhancedSubcategory _).ι)

/-- Enlarging the class of test edges shrinks the full subcategory. -/
theorem localObjects_antitone {W' : Set (X _⦋1⦌)} (h : W ⊆ W') :
    localObjects W' ≤ localObjects W :=
  fullEnhancedSubcategory_mono fun _ (hx : IsLocalObject W' _) ↦ hx.mono h

/-- Localizing and then taking all inverted edges gives exactly the same
full subquasicategory of local objects. -/
theorem IsLocalization.localObjects_eq (h : IsLocalization F W) :
    localObjects W = localObjects (invertedEdges F) :=
  congrArg X.fullEnhancedSubcategory (funext fun z ↦ propext (h.isLocalObject_iff z))

end SSet
