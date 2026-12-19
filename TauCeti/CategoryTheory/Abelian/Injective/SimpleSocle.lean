/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Injective.Envelope
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Endomorphisms of a simple socle

If a simple object embeds essentially in an object of an abelian category, every map
from a simple object into that object factors through the embedding. Restriction therefore
gives a ring homomorphism on endomorphisms. When every endomorphism of the socle extends,
the action is faithful exactly when every nonzero endomorphism is invertible.

This is the socle counterpart of `TauCeti.IsEssentialEpi.simpleHeadEndHom`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.IsEssentialMono

variable {C : Type*} [Category* C] [Abelian C] {M S : C} [Simple S] {ι : S ⟶ M}

/-- Every map from a simple object to an essential extension of a simple object
vanishes upon passage to the quotient by its socle. -/
theorem comp_cokernel_π_eq_zero_of_simple (hι : IsEssentialMono ι) {T : C} [Simple T]
    (g : T ⟶ M) : g ≫ cokernel.π ι = 0 := by
  by_cases hg : g = 0
  · rw [hg, zero_comp]
  have := mono_of_ne_zero_from_simple hg
  obtain ⟨p, hp, hp'⟩ := hι.exists_comp_eq_of_mono g hg
  have := hp'.mono
  have hp0 : p ≠ 0 := fun h ↦ id_ne_zero S
    ((comp_eq_zero_iff_of_mono p).mp (by rwa [Category.id_comp]))
  have := isIso_of_mono_of_ne_zero hp0
  rw [← cancel_epi p, ← Category.assoc, hp, cokernel.condition, comp_zero]

/-- Endomorphisms act on the essential simple socle by restriction. -/
noncomputable def simpleSocleEndHom (hι : IsEssentialMono ι) : End M →+* End S :=
  letI := hι.mono
  { toFun f := End.of (Abelian.monoLift ι (ι ≫ f.asHom) (hι.comp_cokernel_π_eq_zero_of_simple _))
    map_zero' := End.ext ((cancel_mono ι).1 (by simp))
    map_one' := End.ext ((cancel_mono ι).1 (by simp))
    map_add' f g :=
      End.ext ((cancel_mono ι).1 (by simp [Preadditive.comp_add, Preadditive.add_comp]))
    map_mul' f g := End.ext ((cancel_mono ι).1 (by simp)) }

/-- The socle inclusion intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem simpleSocleEndHom_comp (hι : IsEssentialMono ι) (f : End M) :
    (hι.simpleSocleEndHom f).asHom ≫ ι = ι ≫ f.asHom := by
  have := hι.mono
  exact Abelian.monoLift_comp ι _ _

/-- The action is surjective if every endomorphism of the socle extends. -/
theorem simpleSocleEndHom_surjective_of_extension (hι : IsEssentialMono ι)
    (hext : ∀ g : End S, ∃ f : End M, ι ≫ f.asHom = g.asHom ≫ ι) :
    Function.Surjective hι.simpleSocleEndHom := by
  have := hι.mono
  intro g
  obtain ⟨f, hf⟩ := hext g
  exact ⟨f, End.ext ((cancel_mono ι).1 ((hι.simpleSocleEndHom_comp f).trans hf))⟩

/-- An endomorphism acts trivially on the socle exactly when it kills the inclusion. -/
theorem simpleSocleEndHom_eq_zero_iff_comp_eq_zero (hι : IsEssentialMono ι) (f : End M) :
    hι.simpleSocleEndHom f = 0 ↔ ι ≫ f.asHom = 0 := by
  have := hι.mono
  rw [End.ext_iff, End.zero_asHom, ← comp_eq_zero_iff_of_mono ι, hι.simpleSocleEndHom_comp]

/-- A surjective action on an essential simple socle is faithful exactly when every
nonzero endomorphism of the ambient object is invertible. -/
theorem simpleSocleEndHom_injective_iff (hι : IsEssentialMono ι)
    (hsurj : Function.Surjective hι.simpleSocleEndHom) :
    Function.Injective hι.simpleSocleEndHom ↔ ∀ f : M ⟶ M, f ≠ 0 → IsIso f := by
  constructor
  · intro hinj f hf
    let e := RingEquiv.ofBijective hι.simpleSocleEndHom ⟨hinj, hsurj⟩
    have hne : End.of f ≠ 0 := fun h ↦ hf (End.ext_iff.mp h)
    apply (isUnit_iff_isIso (End.of f)).mp
    rwa [← isUnit_map_iff e, isUnit_iff_ne_zero, map_ne_zero_iff e e.injective]
  · rw [injective_iff_map_eq_zero]
    intro h f hf
    by_contra hn
    have := h f.asHom (fun he ↦ hn (End.ext he))
    exact (((isUnit_iff_isIso f).mpr this).map hι.simpleSocleEndHom).ne_zero hf

end TauCeti.IsEssentialMono
