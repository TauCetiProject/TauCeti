/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Shifts of a single object in the derived category

An object placed in degree `a` and shifted by `n` has homology only in degree `a - n`.
For a nonzero object, this degree determines the shift. In particular, if an invertible
complex is pointwise a shift of a nonzero coefficient ring, the shift at each point is
well defined.

## Main results

* `DerivedCategory.singleFunctorShiftCompHomologyFunctorIso` identifies the homology in
  degree `i` with the input object, naturally in that object, when `n + i = a`.
* `DerivedCategory.isZero_homologyFunctor_obj_shift_singleFunctor_obj` gives vanishing elsewhere.
* `DerivedCategory.nonempty_iso_shift_singleFunctor_obj_iff` compares two shifts.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4 (2026), Definition 23.8.
  The invertible dualizing complex of a cohomologically smooth map motivates this application.
-/

public section

open CategoryTheory Limits

namespace DerivedCategory

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Placing an object in degree `a`, shifting by `n` and taking homology in degree `i`
recovers the object naturally when `n + i = a`. -/
noncomputable def singleFunctorShiftCompHomologyFunctorIso (n i a : ℤ) (h : n + i = a) :
    (singleFunctor C a ⋙ shiftFunctor _ n) ⋙ homologyFunctor C i ≅ 𝟭 C :=
  Functor.isoWhiskerRight ((singleFunctors C).shiftIso n i a h) (homologyFunctor C i) ≪≫
    singleFunctorCompHomologyFunctorIso C i

variable {C}

/-- The forward map uses the shift comparison followed by the unshifted homology comparison. -/
@[simp]
lemma singleFunctorShiftCompHomologyFunctorIso_hom_app (X : C) (n i a : ℤ) (h : n + i = a) :
    (singleFunctorShiftCompHomologyFunctorIso C n i a h).hom.app X =
      (homologyFunctor C i).map (((singleFunctors C).shiftIso n i a h).hom.app X) ≫
        (singleFunctorCompHomologyFunctorIso C i).hom.app X :=
  (rfl)

/-- The inverse map first uses the inverse of the unshifted homology comparison. -/
@[simp]
lemma singleFunctorShiftCompHomologyFunctorIso_inv_app (X : C) (n i a : ℤ) (h : n + i = a) :
    (singleFunctorShiftCompHomologyFunctorIso C n i a h).inv.app X =
      (singleFunctorCompHomologyFunctorIso C i).inv.app X ≫
        (homologyFunctor C i).map (((singleFunctors C).shiftIso n i a h).inv.app X) :=
  (rfl)

/-- The shift by `n` of an object placed in degree `a` has zero homology in every degree
`i` other than `a - n`. -/
theorem isZero_homologyFunctor_obj_shift_singleFunctor_obj (X : C) {n i a : ℤ} (h : n + i ≠ a) :
    IsZero ((homologyFunctor C i).obj (((singleFunctor C a).obj X)⟦n⟧)) :=
  (isZero_homologyFunctor_obj_singleFunctor_obj X (n := a - n) (m := i) (by omega)).of_iso
    ((homologyFunctor C i).mapIso
      (((singleFunctors C).shiftIso n (a - n) a (by omega)).app X))

/-- Two shifts of an object placed in degree `a` are isomorphic exactly when their indices
agree or the object is zero. -/
@[simp]
theorem nonempty_iso_shift_singleFunctor_obj_iff (X : C) (a m n : ℤ) :
    Nonempty (((singleFunctor C a).obj X)⟦m⟧ ≅ ((singleFunctor C a).obj X)⟦n⟧) ↔
      m = n ∨ IsZero X := by
  constructor
  · rintro ⟨e⟩
    by_cases h : m = n
    · exact Or.inl h
    let u := (singleFunctorShiftCompHomologyFunctorIso C m (a - m) a (by omega)).app X
    have hz := isZero_homologyFunctor_obj_shift_singleFunctor_obj X
      (n := n) (i := a - m) (a := a) (by omega)
    exact Or.inr (hz.of_iso (u.symm ≪≫ (homologyFunctor C (a - m)).mapIso e))
  · rintro (rfl | h)
    · exact ⟨Iso.refl _⟩
    have hz := (singleFunctor C a).map_isZero h
    exact ⟨(((shiftFunctor _ m).isZero_obj_iff_of_isEquivalence _).2 hz).iso
      (((shiftFunctor _ n).isZero_obj_iff_of_isEquivalence _).2 hz)⟩

end DerivedCategory
