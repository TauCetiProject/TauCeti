/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Isogenies in a preadditive category

A morphism `f : X ⟶ Y` of a preadditive category is an *isogeny* if it is invertible up to a nonzero
integer: there are a natural number `N ≠ 0` and a morphism `g : Y ⟶ X` with `f ≫ g = N • 𝟙 X` and
`g ≫ f = N • 𝟙 Y`. Isogenies are the morphisms which one inverts to work up to bounded torsion.
They contain the isomorphisms, satisfy the two-out-of-three property and are preserved by additive
functors. In an abelian category they are the morphisms whose kernel and cokernel are killed by a
nonzero integer; see `TauCeti.CategoryTheory.Abelian.SerreClass.Isogeny`.

Antieau, Mathew, Morrow and Nikolaus use this notion to compare spectra, and cyclotomic spectra,
through their homotopy objects. It differs in form from the definition of an isogeny of abelian
varieties as a surjective homomorphism with finite kernel, for which the existence of an inverse up
to a nonzero integer is a theorem.

## Main definitions and results

* `CategoryTheory.Preadditive.isogenies C`: the isogenies, as a `MorphismProperty C`, with
  instances for composition and for the two-out-of-three property.
* `CategoryTheory.Preadditive.nsmul_eq_zero_of_comp_right_eq_zero` and
  `CategoryTheory.Preadditive.nsmul_eq_zero_of_comp_left_eq_zero`: if `f` is invertible up to `N`,
  then `N` annihilates the morphisms whose composite with `f` is zero.
* `CategoryTheory.Preadditive.isomorphisms_le_isogenies`: isomorphisms are isogenies.
* `CategoryTheory.Preadditive.isogenies_le_inverseImage`: additive functors preserve isogenies.

## References

* B. Antieau, A. Mathew, M. Morrow and T. Nikolaus, *On the Beilinson fiber square*, Duke Math. J.
  171 (2022), Definition 2.18.
-/

public section

namespace CategoryTheory.Preadditive

variable (C : Type*) [Category* C] [Preadditive C]

/-- A morphism `f : X ⟶ Y` of a preadditive category is an *isogeny* if there are a natural number
`N ≠ 0` and a morphism `g : Y ⟶ X` such that both composites of `f` and `g` are multiplication
by `N`. -/
def isogenies : MorphismProperty C := fun X Y f ↦
  ∃ N : ℕ, N ≠ 0 ∧ ∃ g : Y ⟶ X, f ≫ g = N • 𝟙 X ∧ g ≫ f = N • 𝟙 Y

variable {C}

lemma isogenies_iff {X Y : C} (f : X ⟶ Y) :
    isogenies C f ↔ ∃ N : ℕ, N ≠ 0 ∧ ∃ g : Y ⟶ X, f ≫ g = N • 𝟙 X ∧ g ≫ f = N • 𝟙 Y :=
  Iff.rfl

/-- If `f` has a right inverse up to `N`, then `N` annihilates every morphism `i` with `i ≫ f = 0`,
for instance the inclusion of the kernel of `f`. -/
lemma nsmul_eq_zero_of_comp_right_eq_zero {W X Y : C} {i : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ X} {N : ℕ}
    (h : i ≫ f = 0) (hfg : f ≫ g = N • 𝟙 X) : N • i = 0 := by
  simpa [comp_nsmul, reassoc_of% h] using (i ≫= hfg).symm

/-- If `f` has a left inverse up to `N`, then `N` annihilates every morphism `q` with `f ≫ q = 0`,
for instance the projection to the cokernel of `f`. -/
lemma nsmul_eq_zero_of_comp_left_eq_zero {X Y Z : C} {f : X ⟶ Y} {q : Y ⟶ Z} {g : Y ⟶ X} {N : ℕ}
    (h : f ≫ q = 0) (hgf : g ≫ f = N • 𝟙 Y) : N • q = 0 := by
  simpa [nsmul_comp, h] using (hgf =≫ q).symm

variable (C) in
/-- Isomorphisms are isogenies. -/
lemma isomorphisms_le_isogenies : MorphismProperty.isomorphisms C ≤ isogenies C :=
  fun _ _ f (_ : IsIso f) ↦ ⟨1, one_ne_zero, inv f, by simp, by simp⟩

instance : (isogenies C).IsMultiplicative where
  id_mem X := isomorphisms_le_isogenies C _ (.infer_property (𝟙 X))
  comp_mem f f' := by
    rintro ⟨N, hN, g, hfg, hgf⟩ ⟨N', hN', g', hfg', hgf'⟩
    refine ⟨N * N', mul_ne_zero hN hN', g' ≫ g, ?_, ?_⟩
    · simp [reassoc_of% hfg', hfg, nsmul_comp, comp_nsmul, mul_nsmul]
    · simp [reassoc_of% hgf, hgf', nsmul_comp, comp_nsmul, mul_nsmul']

instance : (isogenies C).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition (isomorphisms_le_isogenies C)

/-- If two of `f`, `f'` and `f ≫ f'` are isogenies, then so is the third. -/
instance : (isogenies C).HasTwoOutOfThreeProperty where
  of_postcomp f f' := by
    rintro ⟨N', hN', g', hfg', _⟩ ⟨N, hN, h, hfh, hhf⟩
    -- The inverse of `f` up to `N * N'` is `N' • (f' ≫ h)`; the second composite is computed by
    -- inserting `f' ≫ g' = N' • 𝟙`.
    have key : N' • ((f' ≫ h) ≫ f) = (N * N') • 𝟙 _ := by
      simpa [hfg', nsmul_comp, comp_nsmul, mul_nsmul'] using f' ≫= hhf =≫ g'
    refine ⟨N * N', mul_ne_zero hN hN', N' • (f' ≫ h), ?_, ?_⟩
    · rw [comp_nsmul, ← Category.assoc, hfh, mul_nsmul]
    · rw [nsmul_comp, key]
  of_precomp f f' := by
    rintro ⟨N', hN', g', _, hgf'⟩ ⟨N, hN, h, hfh, hhf⟩
    -- The inverse of `f'` up to `N * N'` is `N' • (h ≫ f)`.
    have key : N' • (f' ≫ h ≫ f) = (N * N') • 𝟙 _ := by
      simpa [hgf', reassoc_of% hgf', nsmul_comp, comp_nsmul, mul_nsmul'] using g' ≫= hfh =≫ f
    refine ⟨N * N', mul_ne_zero hN hN', N' • (h ≫ f), ?_, ?_⟩
    · rw [comp_nsmul, key]
    · rw [nsmul_comp, Category.assoc, hhf, mul_nsmul]

/-- An additive functor sends isogenies to isogenies. -/
lemma isogenies_le_inverseImage {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] : isogenies C ≤ (isogenies D).inverseImage F := by
  rintro X Y f ⟨N, hN, g, hfg, hgf⟩
  refine ⟨N, hN, F.map g, ?_, ?_⟩
  · rw [← F.map_comp, hfg, F.map_nsmul, F.map_id]
  · rw [← F.map_comp, hgf, F.map_nsmul, F.map_id]

end CategoryTheory.Preadditive
