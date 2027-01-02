/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Simple objects: non-simplicity witnesses and simple summands

Mathlib's `CategoryTheory.Simple X` says that a monomorphism into `X` is an isomorphism exactly
when it is nonzero. This file records the contrapositive used to split a non-simple object: a
nonzero object which is not simple receives a nonzero monomorphism that is not an isomorphism,
that is, it has a nonzero proper subobject. It also shows that a nonzero object decomposed as a
coproduct of simple objects receives a nonzero morphism from one of the summands, and that a
monomorphism into a simple object is an isomorphism as soon as its source is the target of a
nonzero morphism. That last criterion gives in turn that an idempotent endomorphism of a simple
object in an idempotent-complete category is zero or the identity. Finally, the image subobject of
a morphism from a simple object is an atom exactly when the morphism is nonzero.

## Main results

* `TauCeti.exists_mono_ne_zero_not_isIso_of_not_simple`: a nonzero object which is not simple is
  the target of a nonzero monomorphism which is not an isomorphism.
* `TauCeti.exists_simple_hom_ne_zero_of_iso_sigma`: a nonzero object that decomposes as a
  coproduct of simple objects receives a nonzero morphism from a simple object.
* `TauCeti.idempotent_eq_zero_or_id_of_simple`: in an idempotent-complete category with zero
  morphisms, an idempotent endomorphism of a simple object is zero or the identity.
* `TauCeti.isAtom_imageSubobject_iff_ne_zero_from_simple`: the image of a morphism from a simple
  object is an atom of the subobject lattice exactly when the morphism is nonzero.
* `TauCeti.isIso_of_mono_of_ne_zero_to_source`: a monomorphism into a simple object is an
  isomorphism if its source receives a nonzero morphism.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A nonzero object which is not simple has a nonzero proper subobject: it is the target of a
nonzero monomorphism which is not an isomorphism. -/
theorem exists_mono_ne_zero_not_isIso_of_not_simple {X : C} (hX : ¬IsZero X) (hs : ¬Simple X) :
    ∃ (Y : C) (f : Y ⟶ X), Mono f ∧ f ≠ 0 ∧ ¬IsIso f := by
  by_contra! h
  -- A zero isomorphism into `X` is a zero epimorphism, which forces `X` to be a zero object.
  exact hs ⟨fun f _ => ⟨fun _ hf => hX (.of_epi_eq_zero f hf), h _ f inferInstance⟩⟩

/-- A monomorphism to a simple object is an isomorphism if its source receives a nonzero
morphism. -/
theorem isIso_of_mono_of_ne_zero_to_source {X Y Z : C} [Simple X] {a : Z ⟶ Y} (ha : a ≠ 0)
    (m : Y ⟶ X) [Mono m] : IsIso m :=
  isIso_of_mono_of_ne_zero fun h ↦ ha (by rw [← cancel_mono m, h, comp_zero, comp_zero])

/-- A nonzero object isomorphic to a coproduct of simple objects receives a nonzero morphism from
a simple object: the inclusion of a summand. -/
theorem exists_simple_hom_ne_zero_of_iso_sigma {Y : C} (hY : ¬IsZero Y) {ι : Type*}
    {a : ι → C} [HasCoproduct a] (ha : ∀ i, Simple (a i)) (e : Y ≅ ∐ a) :
    ∃ (S : C) (_ : Simple S) (f : S ⟶ Y), f ≠ 0 := by
  classical
  -- The decomposition of `Y` has a summand, since a coproduct over an empty type is zero.
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra! h
    exact hY (((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ isEmptyElim)).of_iso e)
  -- The inclusion of a summand is nonzero: the projection `Sigma.π a i` is a retraction of it.
  refine ⟨a i, ha i, Sigma.ι a i ≫ e.inv, fun h ↦ CategoryTheory.id_ne_zero (a i) ?_⟩
  simpa using h =≫ (e.hom ≫ Sigma.π a i)

/-- **An idempotent on a simple object is zero or the identity.** In an idempotent-complete
category with zero morphisms, an idempotent `e : X ⟶ X` on a simple `X` splits as `e = r ≫ i`
with `i` a split monomorphism. A nonzero `e` makes its retraction `r` nonzero, so
`isIso_of_mono_of_ne_zero_to_source` applies to `i` and makes it an isomorphism, forcing
`e = 𝟙 X`. -/
theorem idempotent_eq_zero_or_id_of_simple [IsIdempotentComplete C] {X : C} [Simple X]
    {e : X ⟶ X} (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 X := by
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X e he
  let _ : IsSplitMono i := ⟨⟨r, hir⟩⟩
  rcases eq_or_ne e 0 with he₀ | he₀
  · exact Or.inl he₀
  · -- `e = r ≫ i` is nonzero, so `r` is, and the criterion applies to the split mono `i`.
    have hr : r ≠ 0 := fun h ↦ he₀ (by rw [← hri, h, zero_comp])
    let _ : IsIso i := isIso_of_mono_of_ne_zero_to_source hr i
    right
    rw [← hri, ← cancel_epi i]
    simp only [← Category.assoc, hir, Category.id_comp, Category.comp_id]

section Preadditive

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]

/-- The image of a morphism from a simple object is a simple subobject exactly when the morphism
is nonzero. -/
@[simp]
theorem isAtom_imageSubobject_iff_ne_zero_from_simple {X Y : D} [Simple X] (f : X ⟶ Y)
    [HasKernel f] [HasImage f] :
    IsAtom (imageSubobject f) ↔ f ≠ 0 := by
  refine ⟨fun h hf ↦ h.1 (by subst hf; exact imageSubobject_zero), fun hf ↦ ?_⟩
  have : Mono f := Preadditive.mono_of_kernel_zero (kernel_zero_of_ne_zero_from_simple hf)
  rw [imageSubobject_mono]
  exact (subobject_simple_iff_isAtom _).1 (Simple.of_iso (Subobject.underlyingIso f))

end Preadditive

end TauCeti
