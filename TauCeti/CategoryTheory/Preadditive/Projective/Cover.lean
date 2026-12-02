/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.CategoryTheory.Projective.Cover

/-!
# Projective covers and local endomorphism rings

A nonzero epimorphism from a projective object with local endomorphism ring is
essential. For an epimorphism onto a simple object the converse also holds.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Lemmas 3.4 and 3.6.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] {P M : C} {π : P ⟶ M}

/-- A nonzero epimorphism from a projective object with local endomorphism ring is essential. -/
theorem isEssentialEpi_of_isLocalRing_end [Projective P] [IsLocalRing (End P)] [Epi π]
    (hπ : π ≠ 0) : IsEssentialEpi π := by
  refine (isEssentialEpi_iff_right_minimal π).2 fun u hu ↦ ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of u) with h | h
  · exact (isUnit_iff_isIso _).1 h
  · have : IsIso (𝟙 P - u) := (isUnit_iff_isIso _).1 h
    exact (hπ ((cancel_epi (𝟙 P - u)).1 (by simp [Preadditive.sub_comp, hu]))).elim

/-- An epimorphic endomorphism of the source of a projective cover of a simple object is
invertible. -/
theorem IsEssentialEpi.isIso_of_epi_end [HasEqualizers C] [HasImages C]
    [Projective P] [Simple M] (hπ : IsEssentialEpi π) (u : P ⟶ P) [Epi u] : IsIso u := by
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) u
  have := hπ.epi
  have hne : π ≠ 0 := fun h ↦ (Simple.not_isZero M) (IsZero.of_epi_eq_zero π h)
  -- The projection complementary to the section annihilates `u`.
  have hcomp : (𝟙 P - u ≫ s) ≫ π = 0 := by
    by_contra h
    have := hπ.epi_of_epi_comp _ (epi_of_ne_zero_to_simple h)
    have hu : (𝟙 P - u ≫ s) ≫ u = 0 := by
      simp [Preadditive.sub_comp, Category.assoc, hs]
    have : u = 0 := (cancel_epi (𝟙 P - u ≫ s)).1 (by simpa using hu)
    exact hne ((cancel_epi u).1 (by simp [this]))
  have he : (u ≫ s) ≫ π = π := by
    exact (sub_eq_zero.mp (by simpa [Preadditive.sub_comp] using hcomp)).symm
  have := hπ.isIso_of_comp_eq hπ he
  have : Mono u := mono_of_mono u s
  have : IsSplitEpi u := .mk' ⟨s, hs⟩
  exact isIso_of_mono_of_isSplitEpi u

/-- The source of a projective cover of a simple object has local endomorphism ring. -/
theorem IsEssentialEpi.isLocalRing_end_of_simple [HasEqualizers C] [HasImages C]
    [Projective P] [Simple M] (hπ : IsEssentialEpi π) : IsLocalRing (End P) := by
  have := hπ.epi
  have hne : π ≠ 0 := fun h ↦ (Simple.not_isZero M) (IsZero.of_epi_eq_zero π h)
  have : Nontrivial (End P) := nontrivial_of_ne 1 0 fun h ↦
    hne (by simpa using congrArg (fun a : End P ↦ a.asHom ≫ π) h)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun u ↦ ?_
  by_cases h : u.asHom ≫ π = 0
  · have h' : (1 - u).asHom ≫ π ≠ 0 := by simpa [Preadditive.sub_comp, h] using hne
    have := hπ.epi_of_epi_comp _ (epi_of_ne_zero_to_simple h')
    exact Or.inr ((isUnit_iff_isIso _).2 (hπ.isIso_of_epi_end _))
  · have := hπ.epi_of_epi_comp _ (epi_of_ne_zero_to_simple h)
    exact Or.inl ((isUnit_iff_isIso _).2 (hπ.isIso_of_epi_end _))

end TauCeti
