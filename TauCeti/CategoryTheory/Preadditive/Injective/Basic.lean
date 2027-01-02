/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Detecting monomorphisms and epimorphisms by maps to injective objects

In a category with enough injective objects, the injective objects detect monomorphisms and
epimorphisms through the maps `g ↦ f ≫ g` that precompose with a morphism `f : X ⟶ Y`:

* `f` is a monomorphism exactly when, for every injective object `I`, every morphism `X ⟶ I`
  extends along `f`, that is, `g ↦ f ≫ g` from `Y ⟶ I` to `X ⟶ I` is surjective
  (`CategoryTheory.Injective.mono_iff_forall_surjective_comp`);
* the injective objects are coseparating (`CategoryTheory.Injective.isCoseparating_isInjective`):
  two morphisms `Y ⟶ Z` agree once they agree after the embedding of `Z` into an injective object.
  So, by Mathlib's `CategoryTheory.ObjectProperty.IsCoseparating.epi_iff`, `f` is an epimorphism
  exactly when, for every injective object `I`, a morphism `Y ⟶ I` is determined by its composite
  with `f`.

This is how a map of modules is shown bijective from the bijectivity of its transposes with
injective coefficients, for instance through the universal coefficient theorem with injective
coefficients.

In a category with enough injectives, every object embeds in an object of any class containing
all injectives. In the opposite category the injective object property becomes the projective one.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C]

/-- The injective object property becomes the projective object property in the opposite
category. -/
theorem op_isInjective : (isInjective C).op = isProjective Cᵒᵖ := by
  ext X
  exact Injective.injective_iff_projective_op (J := X.unop)

/-- In a category with enough injectives, a property containing every injective object provides
a monomorphism from every object. -/
theorem ObjectProperty.exists_mono_of_contains_injectives (P : ObjectProperty C)
    [EnoughInjectives C] (h : ∀ (X : C) [Injective X], P X) (X : C) :
    ∃ (Y : C) (f : X ⟶ Y), P Y ∧ Mono f := by
  obtain ⟨p⟩ := EnoughInjectives.presentation X
  exact ⟨p.J, p.f, h p.J, p.mono⟩

namespace Injective

variable [EnoughInjectives C]

/-- **The injective objects are coseparating**: in a category with enough injectives, two morphisms
with the same composites with every morphism to an injective object are equal. -/
theorem isCoseparating_isInjective : (isInjective C).IsCoseparating :=
  fun _ Y _ _ h ↦ (cancel_mono (ι Y)).1 (h (under Y) inferInstance (ι Y))

/-- **Monomorphisms are detected by injective objects**: in a category with enough injectives, a
morphism `f : X ⟶ Y` is a monomorphism exactly when, for every injective object `I`, every morphism
`X ⟶ I` is the composite of `f` with a morphism `Y ⟶ I`. -/
theorem mono_iff_forall_surjective_comp {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ ∀ (I : C) [Injective I], Function.Surjective fun g : Y ⟶ I ↦ f ≫ g := by
  refine ⟨fun _ I _ g ↦ ⟨factorThru g f, comp_factorThru g f⟩, fun h ↦ ?_⟩
  -- Extend the embedding of `X` into an injective object along `f`.
  obtain ⟨g, hg : f ≫ g = ι X⟩ := h (under X) (ι X)
  exact mono_of_mono_fac hg

end Injective

variable {C : Type*} [Category* C]

/-- Every object of a split-monomorphism category is injective. -/
theorem injective_of_splitMonoCategory [SplitMonoCategory C] (X : C) : Injective X where
  factors g f _ := by
    have : IsSplitMono f := SplitMonoCategory.isSplitMono_of_mono f
    exact ⟨retraction f ≫ g, by simp⟩

/-- A category in which every object is injective has enough injectives. -/
theorem enoughInjectives_of_forall_injective [∀ X : C, Injective X] : EnoughInjectives C where
  presentation X := ⟨{ J := X, f := 𝟙 X }⟩

end CategoryTheory
