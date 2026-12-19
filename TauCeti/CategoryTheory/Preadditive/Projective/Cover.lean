/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.CategoryTheory.Projective.Cover
import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import TauCeti.CategoryTheory.Preadditive.Radical.Basic

/-!
# Projective covers and local endomorphism rings

A nonzero epimorphism from a projective object with local endomorphism ring is
essential. In a preadditive category with equalizers and images, the converse holds
for an essential epimorphism from a projective object onto a simple object. In this
case an endomorphism of the projective cover is invertible exactly when its composite
with the cover is nonzero.

A finite biproduct of projective covers is a projective cover
(`TauCeti.isEssentialEpi_biproduct_map`): an endomorphism of the biproduct fixing the biproduct of
the covers differs from the identity by a matrix whose entries are killed by the covers, and such
entries lie in the radical of the category.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Lemmas 3.2, 3.4 and 3.6 (Lemma 3.2 is the statement on biproducts of essential
  epimorphisms in an abelian category).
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

/-- In a preadditive category with equalizers and images, every epimorphic endomorphism of the
source of a projective cover of a simple object is invertible. -/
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

/-- In a preadditive category with equalizers and images, an endomorphism of the source of a
projective cover of a simple object is invertible exactly when its composite with the cover
is nonzero. -/
theorem IsEssentialEpi.isIso_iff_comp_ne_zero [HasEqualizers C] [HasImages C]
    [Projective P] [Simple M] (hπ : IsEssentialEpi π) (f : P ⟶ P) :
    IsIso f ↔ f ≫ π ≠ 0 := by
  constructor
  · intro _ h
    have := hπ.epi
    exact Simple.not_isZero M (IsZero.of_epi_eq_zero _ h)
  · intro h
    have := hπ.epi_of_epi_comp f (epi_of_ne_zero_to_simple h)
    exact hπ.isIso_of_epi_end f

/-- In a preadditive category with equalizers and images, the source of a projective cover of a
simple object has local endomorphism ring. -/
theorem IsEssentialEpi.isLocalRing_end_of_simple [HasEqualizers C] [HasImages C]
    [Projective P] [Simple M] (hπ : IsEssentialEpi π) : IsLocalRing (End P) := by
  have := hπ.epi
  have hne : π ≠ 0 := fun h ↦ (Simple.not_isZero M) (IsZero.of_epi_eq_zero π h)
  have : Nontrivial (End P) := nontrivial_of_ne 1 0 fun h ↦
    hne (by simpa using congrArg (fun a : End P ↦ a.asHom ≫ π) h)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun u ↦ ?_
  simp only [isUnit_iff_isIso, hπ.isIso_iff_comp_ne_zero]
  by_cases h : u.asHom ≫ π = 0
  · right
    simpa [Preadditive.sub_comp, h] using hne
  · exact Or.inl h

/-- **A finite biproduct of projective covers is a projective cover.** If every `h j : P j ⟶ T j`
is an essential epimorphism from a projective object, then so is `biproduct.map h`. -/
theorem isEssentialEpi_biproduct_map {J : Type*} [Finite J] {P T : J → C} [HasBiproduct P]
    [HasBiproduct T] [∀ j, Projective (P j)] {h : ∀ j, P j ⟶ T j}
    (hh : ∀ j, IsEssentialEpi (h j)) : IsEssentialEpi (biproduct.map h) := by
  have := fun j ↦ (hh j).epi
  have : Projective (⨁ P) := Projective.of_isColimit_cofan (biproduct.isColimit P)
  refine (isEssentialEpi_iff_right_minimal _).2 fun u hu ↦ ?_
  have h0 : (𝟙 (⨁ P) - u) ≫ biproduct.map h = 0 := by simp [Preadditive.sub_comp, hu]
  -- Every component of `𝟙 - u` is killed by the corresponding cover, hence lies in the radical.
  have hrad : 𝟙 (⨁ P) - u ∈ jacobsonRadical (⨁ P) (⨁ P) := by
    rw [← jacobsonRadicalIdeal_hom, (jacobsonRadicalIdeal C).mem_biproduct_iff P P]
    intro i j
    rw [jacobsonRadicalIdeal_hom, mem_jacobsonRadical_iff_isIso_id_sub_comp_left]
    intro g
    have hc : (biproduct.ι P i ≫ (𝟙 (⨁ P) - u) ≫ biproduct.π P j) ≫ h j = 0 := by
      simp only [Category.assoc, ← biproduct.map_π, reassoc_of% h0, zero_comp, comp_zero]
    exact (hh j).isIso_of_comp_eq (hh j) (by rw [Preadditive.sub_comp, Category.assoc g, hc]; simp)
  simpa using mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 hrad (𝟙 _)

end TauCeti
