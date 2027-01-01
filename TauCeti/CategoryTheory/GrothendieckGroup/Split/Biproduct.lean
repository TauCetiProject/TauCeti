/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split

/-!
# Additive invariants and biproducts in an ambient category

An additive invariant of a category with binary biproducts respects isomorphisms of
finite sums in an ambient category when the invariant agrees on isomorphic images
and the object assignment preserves binary sums up to isomorphism. This applies to formal
sums in the matrix category, even when the original category has no zero object.
-/

public section

namespace TauCeti.SplitK0.AdditiveInvariant

open CategoryTheory Limits

variable {C D : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [Category* D] [HasZeroMorphisms D] [HasFiniteBiproducts D]
  {G : Type*} [AddCommGroup G] (v : AdditiveInvariant C G)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (F : C → D) (hF : ∀ X Y, Nonempty (F (X ⊞ Y) ≅ F X ⊞ F Y))

include hF

/-- With a fixed extra summand, every finite sum of images is represented by an
object of the source whose invariant is the corresponding sum. -/
theorem exists_iso_biprod_biproduct {J : Type*} [Fintype J] (f : J → C) (X : C) :
    ∃ Y : C, Nonempty (F Y ≅ F X ⊞ ⨁ (F ∘ f)) ∧
      v.obj Y = v.obj X + ∑ j, v.obj (f j) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun J _ ↦ ∀ (f : J → C) (X : C),
      ∃ Y : C, Nonempty (F Y ≅ F X ⊞ ⨁ (F ∘ f)) ∧
        v.obj Y = v.obj X + ∑ j, v.obj (f j)) ?_ ?_ ?_ J f X
  · intro α β _ e ih f X
    let : Fintype α := .ofEquiv β e.symm
    obtain ⟨Y, ⟨a⟩, h⟩ := ih (f ∘ e) X
    refine ⟨Y, ⟨a ≪≫ biprod.mapIso (Iso.refl _)
      (biproduct.whiskerEquiv (g := F ∘ f) e fun _ ↦ Iso.refl _)⟩, ?_⟩
    exact h.trans (congrArg _ (e.sum_comp fun j ↦ v.obj (f j)))
  · intro f X
    exact ⟨X, ⟨isoBiprodZero (isZero_biproduct_of_isEmpty _)⟩, by simp⟩
  · intro α _ ih f X
    obtain ⟨Y, ⟨a⟩, h⟩ := ih (f ∘ some) (X ⊞ f none)
    refine ⟨Y, ⟨a ≪≫ biprod.mapIso (hF X (f none)).some (Iso.refl _) ≪≫
      biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _)
        (biproductOptionIso (F ∘ f)).symm⟩, ?_⟩
    rw [h, v.map_biprod, add_assoc, Fintype.sum_option]
    rfl

/-- An isomorphism of finite sums in the ambient category implies equality
of the sums of an additive invariant which agrees on isomorphic images. -/
theorem sum_eq_of_iso_biproduct (hiso : ∀ ⦃X Y⦄, (F X ≅ F Y) → v.obj X = v.obj Y)
    {J K : Type*} [Fintype J] [Fintype K]
    (f : J → C) (g : K → C) (e : (⨁ (F ∘ f)) ≅ ⨁ (F ∘ g)) :
    ∑ j, v.obj (f j) = ∑ k, v.obj (g k) := by
  cases isEmpty_or_nonempty C with
  | inl h =>
    have : IsEmpty J := Function.isEmpty f
    have : IsEmpty K := Function.isEmpty g
    simp
  | inr h =>
    obtain ⟨X⟩ := h
    obtain ⟨Y, ⟨a⟩, ha⟩ := v.exists_iso_biprod_biproduct F hF f X
    obtain ⟨Z, ⟨b⟩, hb⟩ := v.exists_iso_biprod_biproduct F hF g X
    apply add_left_cancel (a := v.obj X)
    rw [← ha, ← hb]
    exact hiso (a ≪≫ biprod.mapIso (Iso.refl _) e ≪≫ b.symm)

end TauCeti.SplitK0.AdditiveInvariant
