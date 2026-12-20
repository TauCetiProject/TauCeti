/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Injective.Envelope
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Restriction to a simple socle

If a simple object embeds essentially in an object of an abelian category, every map
from a simple object into that object factors through the embedding. Such a map vanishes
if the two simple objects are not isomorphic. Restriction gives
an additive map on morphisms and a ring homomorphism on endomorphisms.
When every endomorphism of the socle extends,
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

section

variable {N T : C} [Simple T] {κ : T ⟶ N}

/-- Restriction to a simple socle along a map from a simple object.
Only the target inclusion needs to be essential. -/
noncomputable def simpleSocleHom (hκ : IsEssentialMono κ) (ι : S ⟶ M) :
    (M ⟶ N) →+ (S ⟶ T) :=
  letI := hκ.mono
  { toFun f := Abelian.monoLift κ (ι ≫ f) (hκ.comp_cokernel_π_eq_zero_of_simple _)
    map_zero' := (cancel_mono κ).mp (by simp)
    map_add' f g := (cancel_mono κ).mp (by simp [Preadditive.comp_add, Preadditive.add_comp]) }

/-- Restriction makes the square with the distinguished maps commute. -/
@[reassoc (attr := simp)]
theorem simpleSocleHom_comp (hκ : IsEssentialMono κ) (ι : S ⟶ M) (f : M ⟶ N) :
    hκ.simpleSocleHom ι f ≫ κ = ι ≫ f := by
  have := hκ.mono
  exact Abelian.monoLift_comp κ _ _

/-- A morphism restricts to zero precisely when it annihilates the source map. -/
theorem simpleSocleHom_eq_zero_iff_comp_eq_zero (hκ : IsEssentialMono κ)
    (ι : S ⟶ M) (f : M ⟶ N) : hκ.simpleSocleHom ι f = 0 ↔ ι ≫ f = 0 := by
  have := hκ.mono
  rw [← comp_eq_zero_iff_of_mono κ, hκ.simpleSocleHom_comp]

/-- A simple object has no nonzero map into an essential extension of a
nonisomorphic simple object. -/
theorem hom_eq_zero_of_not_iso (hκ : IsEssentialMono κ) (hne : ¬Nonempty (S ≅ T))
    (f : S ⟶ N) : f = 0 := by
  by_contra hf
  have ha : hκ.simpleSocleHom (𝟙 S) f ≠ 0 := by
    rwa [Ne, simpleSocleHom_eq_zero_iff_comp_eq_zero, Category.id_comp]
  have := isIso_of_hom_simple ha
  exact hne ⟨asIso (hκ.simpleSocleHom (𝟙 S) f)⟩

/-- Restriction is surjective if every map between the simple objects extends. -/
theorem simpleSocleHom_surjective_of_extension (hκ : IsEssentialMono κ) (ι : S ⟶ M)
    (hext : ∀ a : S ⟶ T, ∃ f : M ⟶ N, ι ≫ f = a ≫ κ) :
    Function.Surjective (hκ.simpleSocleHom ι) := by
  have := hκ.mono
  intro a
  obtain ⟨f, hf⟩ := hext a
  exact ⟨f, (cancel_mono κ).mp ((hκ.simpleSocleHom_comp ι f).trans hf)⟩

end

/-- Endomorphisms act on the essential simple socle by restriction. -/
noncomputable def simpleSocleEndHom (hι : IsEssentialMono ι) : End M →+* End S :=
  letI := hι.mono
  { toFun f := End.of (hι.simpleSocleHom ι f.asHom)
    map_zero' := End.ext (map_zero _)
    map_one' := End.ext ((cancel_mono ι).1 (by simp))
    map_add' f g := End.ext (map_add _ _ _)
    map_mul' f g := End.ext ((cancel_mono ι).1 (by simp)) }

/-- The socle inclusion intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem simpleSocleEndHom_comp (hι : IsEssentialMono ι) (f : End M) :
    (hι.simpleSocleEndHom f).asHom ≫ ι = ι ≫ f.asHom :=
  hι.simpleSocleHom_comp ι f.asHom

/-- The action is surjective if every endomorphism of the socle extends. -/
theorem simpleSocleEndHom_surjective_of_extension (hι : IsEssentialMono ι)
    (hext : ∀ g : End S, ∃ f : End M, ι ≫ f.asHom = g.asHom ≫ ι) :
    Function.Surjective hι.simpleSocleEndHom := by
  intro g
  obtain ⟨f, hf⟩ := hι.simpleSocleHom_surjective_of_extension ι (fun a ↦ by
    obtain ⟨f, hf⟩ := hext (End.of a)
    exact ⟨f.asHom, hf⟩) g.asHom
  exact ⟨End.of f, End.ext hf⟩

/-- An endomorphism acts trivially on the socle exactly when it kills the inclusion. -/
theorem simpleSocleEndHom_eq_zero_iff_comp_eq_zero (hι : IsEssentialMono ι) (f : End M) :
    hι.simpleSocleEndHom f = 0 ↔ ι ≫ f.asHom = 0 := by
  rw [End.ext_iff, End.zero_asHom]
  exact hι.simpleSocleHom_eq_zero_iff_comp_eq_zero ι f.asHom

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
