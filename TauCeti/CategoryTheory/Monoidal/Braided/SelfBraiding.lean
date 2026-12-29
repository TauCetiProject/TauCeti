/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# The self-braiding scalar is multiplicative

The self-braiding of an invertible object `X` of a braided monoidal category is the action of a
scalar `CategoryTheory.MonoidalCategory.selfBraidingScalar X`. This scalar depends only on the
isomorphism class of `X`. In a symmetric monoidal category it is multiplicative in `X`. So it is a
homomorphism from the group of isomorphism classes of invertible objects to the scalars of
square `1`.

## Main results

* `CategoryTheory.MonoidalCategory.selfBraidingScalar_eq_of_iso`: isomorphic invertible objects have
  the same scalar;
* `CategoryTheory.MonoidalCategory.selfBraidingScalar_tensorObj`: in a symmetric monoidal category
  the scalar of `X ⊗ Y` is the product of those of `X` and `Y`.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Remark 2.7.
-/

public section

namespace CategoryTheory.MonoidalCategory

open TauCeti

/-- Isomorphic invertible objects have the same self-braiding scalar. -/
theorem selfBraidingScalar_eq_of_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] {X Y : C} [IsInvertible X] [IsInvertible Y] (e : X ≅ Y) :
    selfBraidingScalar X = selfBraidingScalar Y := by
  rw [eq_selfBraidingScalar_iff, ← cancel_epi (e.hom ⊗ₘ e.hom),
    BraidedCategory.braiding_naturality, braiding_eq_selfBraidingScalar X]
  have h := End.scalarRightHom_naturality (.of (selfBraidingScalar X)) (e.hom ⊗ₘ e.hom)
  simpa only [scalarRightHom_apply_asHom] using h

/-- In a symmetric monoidal category, the self-braiding scalar is multiplicative. This fails in a
braided category, where the double braiding of `X` and `Y` also contributes. -/
theorem selfBraidingScalar_tensorObj {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y : C) [IsInvertible X] [IsInvertible Y] :
    selfBraidingScalar (X ⊗ Y) = selfBraidingScalar X ≫ selfBraidingScalar Y := by
  symm
  have hβ (Z : C) [IsInvertible Z] :
      (β_ Z Z).hom = (scalarRightHom (Z ⊗ Z) (.of (selfBraidingScalar Z))).asHom := by
    rw [scalarRightHom_apply_asHom, braiding_eq_selfBraidingScalar Z]
  have : IsIso (tensorμ X X Y Y) := ⟨tensorδ X X Y Y, by simp, by simp⟩
  -- The middle interchange takes the product of the two self-braidings to the one of `X ⊗ Y`.
  rw [eq_selfBraidingScalar_iff, ← cancel_epi (tensorμ X X Y Y),
    SymmetricCategory.tensorμ_braid_swap, hβ X, hβ Y, tensorHom_def',
    End.scalarRightHom_whiskerRight, End.whiskerLeft_scalarRightHom, Category.assoc,
    End.scalarRightHom_naturality, Category.assoc, End.scalarRightHom_naturality_assoc]
  simp [scalarRightHom_apply_asHom]
end CategoryTheory.MonoidalCategory
