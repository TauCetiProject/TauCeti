/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import TauCeti.CategoryTheory.ObjectProperty.Small

/-!
# Triangulated envelopes and essentially small thick subcategories

For a class `P` of objects of a pretriangulated category, `P.triangEnvelope` is the triangulated
envelope of `P`: the retracts of the objects that finitely many extensions build from shifts of
objects of `P`. If the category is triangulated, the envelope is closed under cones. If moreover `P`
is not empty, the envelope is the thick subcategory that `P` generates. The envelope of the empty
class is empty. So it is not a thick subcategory, because a thick subcategory contains the zero
objects.

This file proves that an exact functor respects triangulated envelopes. It also proves, for a
triangulated target category, that the images of the objects of a generating class have the same
envelope as the image of the functor.

If the category is locally small and `P` is essentially small, then `P` is contained in an
essentially small thick subcategory, since up to isomorphism an extension is determined by its
connecting morphism. This holds in every pretriangulated category.

## Main results

* `CategoryTheory.ObjectProperty.triangEnvelope_bot`: the empty class has empty envelope.
* `CategoryTheory.Functor.triangEnvelope_map_triangEnvelope`: taking the envelope before mapping
  does not change the envelope of the image.
* `CategoryTheory.ObjectProperty.essentiallySmall_extensionProduct`: the extensions of objects of
  two essentially small classes form an essentially small class.
* `CategoryTheory.ObjectProperty.EssentiallySmall.exists_isTriangulated_ge`: an essentially small
  class is contained in an essentially small thick subcategory.
* `CategoryTheory.Functor.triangEnvelope_essImage_eq_map`: if the target category is triangulated
  and `P` is a classical generator of `C`, then the images of the objects of `P` have the same
  triangulated envelope as the image of the functor.
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

namespace ObjectProperty

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The triangulated envelope of the empty class of objects is empty. It does not contain the zero
objects, so it is not a triangulated subcategory. -/
@[simp]
theorem triangEnvelope_bot : (⊥ : ObjectProperty C).triangEnvelope = ⊥ := by
  simp [triangEnvelope, triangEnvelopeIter]

/-- In a locally small pretriangulated category, the extensions of the objects of an essentially
small class by the objects of another one form an essentially small class: up to isomorphism, an
extension is determined by its connecting morphism. -/
instance essentiallySmall_extensionProduct [LocallySmall.{w} C] (P Q : ObjectProperty C)
    [ObjectProperty.EssentiallySmall.{w} P] [ObjectProperty.EssentiallySmall.{w} Q] :
    ObjectProperty.EssentiallySmall.{w} (P.extensionProduct Q) := by
  obtain ⟨P', _, _, hP'⟩ := EssentiallySmall.exists_small_le.{w} P
  obtain ⟨Q', _, _, hQ'⟩ := EssentiallySmall.exists_small_le.{w} Q
  -- Choose one extension `Z j` for each connecting morphism `j` between representatives.
  have hc (j : Σ (X : Subtype P') (Y : Subtype Q'), Shrink.{w} (Y.val ⟶ X.val⟦(1 : ℤ)⟧)) :=
    distinguished_cocone_triangle₂ ((equivShrink _).symm j.2.2)
  choose Z f g hT using hc
  refine ⟨.ofObj Z, inferInstance, fun W hW ↦ ?_⟩
  replace hW := monotone_extensionProduct_right _ hQ' _ (monotone_extensionProduct_left _ hP' _ hW)
  rw [extensionProduct_isoClosure_left, extensionProduct_isoClosure_right] at hW
  obtain ⟨X, Y, a, b, c, hT', hX, hY⟩ := hW
  let j : Σ (X : Subtype P') (Y : Subtype Q'), Shrink.{w} (Y.val ⟶ X.val⟦(1 : ℤ)⟧) :=
    ⟨⟨X, hX⟩, ⟨Y, hY⟩, equivShrink _ c⟩
  exact ⟨Z j, ⟨j⟩, ⟨Triangle.π₂.mapIso (isoTriangleOfIso₁₃ _ _ hT' (hT j) (Iso.refl _) (Iso.refl _)
    (by simp [j]))⟩⟩

/-- **An essentially small class of objects lies in an essentially small thick subcategory.** In a
locally small pretriangulated category, each essentially small class of objects is contained in an
essentially small triangulated subcategory that is closed under retracts. The octahedral axiom is
not assumed. -/
theorem EssentiallySmall.exists_isTriangulated_ge [LocallySmall.{w} C] (P : ObjectProperty C)
    [ObjectProperty.EssentiallySmall.{w} P] :
    ∃ Q : ObjectProperty C, P ≤ Q ∧ Q.IsTriangulated ∧ Q.IsStableUnderRetracts ∧
      ObjectProperty.EssentiallySmall.{w} Q := by
  -- Start with the shifts of `P` and of a zero object. In each step, add all extensions of the
  -- objects obtained so far, and the retracts of these extensions.
  let P₀ : ObjectProperty C := (P ⊔ .singleton 0).shiftClosure ℤ
  let Q (n : ℕ) : ObjectProperty C := (fun R ↦ (R.extensionProduct R).retractClosure)^[n] P₀
  have hQ (n : ℕ) : Q (n + 1) = ((Q n).extensionProduct (Q n)).retractClosure :=
    Function.iterate_succ_apply' ..
  have hP₀ : P ⊔ .singleton 0 ≤ P₀ := le_shiftClosure _
  have hQ' (n : ℕ) : (Q n).ContainsZero ∧ (Q n).IsStableUnderShift ℤ ∧
      ObjectProperty.EssentiallySmall.{w} (Q n) := by
    induction n with
    | zero =>
      exact ⟨⟨0, isZero_zero C, hP₀ _ (Or.inr (by simp))⟩,
        inferInstanceAs (P₀.IsStableUnderShift ℤ),
        inferInstanceAs (ObjectProperty.EssentiallySmall.{w} P₀)⟩
    | succ n ih =>
      obtain ⟨_, _, _⟩ := ih
      obtain ⟨Z, hZ, h⟩ := (Q n).exists_prop_of_containsZero
      rw [hQ]
      exact ⟨⟨Z, hZ, le_retractClosure _ _ (le_extensionProduct_left _ _ h)⟩, inferInstance,
        inferInstance⟩
  have (n : ℕ) := (hQ' n).1
  have (n : ℕ) := (hQ' n).2.1
  have (n : ℕ) := (hQ' n).2.2
  have hmono : Monotone Q := monotone_nat_of_le_succ fun n ↦
    hQ n ▸ (le_extensionProduct_left _).trans (le_retractClosure _)
  have hsup {X : C} : (⨆ n, Q n) X ↔ ∃ n, Q n X := prop_iSup_iff _ _
  have hretract : (⨆ n, Q n).IsStableUnderRetracts := ⟨fun r h ↦ by
    obtain ⟨n, hn⟩ := hsup.1 h
    exact hsup.2 ⟨n + 1, hQ n ▸ prop_retractClosure (le_extensionProduct_left _ _ hn) r⟩⟩
  obtain ⟨Z, hZ, h⟩ := (Q 0).exists_prop_of_containsZero
  refine ⟨⨆ n, Q n, (le_sup_left.trans hP₀).trans (le_iSup Q 0),
    { exists_zero := ⟨Z, hZ, hsup.2 ⟨0, h⟩⟩
      isStableUnderShiftBy a := ⟨fun X hX ↦ ?_⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ ?_ }, hretract, inferInstance⟩
  · obtain ⟨n, hn⟩ := hsup.1 hX
    exact hsup.2 ⟨n, (Q n).le_shift a _ hn⟩
  · obtain ⟨n, hn⟩ := hsup.1 h₁
    obtain ⟨m, hm⟩ := hsup.1 h₃
    exact hsup.2 ⟨max n m + 1, hQ _ ▸ le_retractClosure _ _
      ⟨_, _, _, _, _, hT, hmono (le_max_left n m) _ hn, hmono (le_max_right n m) _ hm⟩⟩

end ObjectProperty

namespace Functor

open ObjectProperty

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
  [F.IsTriangulated]

/-- For an exact functor into a triangulated category, taking the triangulated envelope
before applying the functor does not change the triangulated envelope of the image. -/
theorem triangEnvelope_map_triangEnvelope [CategoryTheory.IsTriangulated D]
    (P : ObjectProperty C) :
    (P.triangEnvelope.map F).triangEnvelope = (P.map F).triangEnvelope := by
  by_cases h : P.Nonempty
  · refine le_antisymm ?_ (monotone_triangEnvelope (map_monotone P.le_triangEnvelope F))
    rw [triangEnvelope_le_iff, map_le_iff, triangEnvelope_le_iff, ← map_le_iff]
    exact (P.map F).le_triangEnvelope
  · rw [P.not_nonempty_iff_eq_bot.mp h, triangEnvelope_bot]

/-- If the triangulated envelope of `P` is all of `C`, then the images of the objects of `P` under
an exact functor have the same triangulated envelope as the image of the functor. -/
theorem triangEnvelope_essImage_eq_map [CategoryTheory.IsTriangulated D] {P : ObjectProperty C}
    (hP : P.IsClassicalTriangulatedGenerator) :
    F.essImage.triangEnvelope = (P.map F).triangEnvelope := by
  rw [← map_top F, ← P.isClassicalTriangulatedGenerator_iff.mp hP,
    F.triangEnvelope_map_triangEnvelope]

end Functor

end CategoryTheory
