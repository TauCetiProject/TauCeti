/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# Retracts as images of idempotents

A retract `Y` of `X`, with inclusion `i` and projection `r`, splits the idempotent `r ≫ i`.
In any category the factorisation `r ≫ i` is an image of `e` whenever `r ≫ i = e`: a morphism
`Y ⟶ I` through any monomorphic factorisation of `e` is given by `i` followed by its first factor.
Two retracts splitting the same idempotent are therefore canonically isomorphic, through Mathlib's
`CategoryTheory.Limits.IsImage.isoExt`. The isomorphism is `i ≫ r'` with inverse `i' ≫ r`, and it
is the unique morphism compatible with the inclusions.

## Main declarations

* `CategoryTheory.Retract.monoFactorisation`: the monomorphic factorisation `e = r ≫ i`.
* `CategoryTheory.Retract.isImage`: this factorisation is an image of `e`.
* `CategoryTheory.Retract.isoOfIdempotent`: the comparison of two retracts splitting `e`, with
  its compatibility and uniqueness lemmas.

## References

* Emily Riehl, *Category Theory in Context*, Dover, 2016, p. 97 (retracts and split
  idempotents) and Exercise 3.4.vi.
-/

public section

namespace CategoryTheory.Retract

open Limits

variable {C : Type*} [Category* C] {X Y Z : C} {e : X ⟶ X}

/-- A retract whose projection followed by inclusion is `e` gives the monomorphic factorisation
`e = r ≫ i`. -/
@[expose, simps I m e]
def monoFactorisation (s : Retract Y X) (hs : s.r ≫ s.i = e) : MonoFactorisation e where
  I := Y
  m := s.i
  m_mono := have := s.splitMono.mono; inferInstance
  e := s.r
  fac := hs

/-- The factorisation of an idempotent through a retract splitting it is an image: the lift
to another monomorphic factorisation `F` is `i ≫ F.e`. -/
def isImage (s : Retract Y X) (hs : s.r ≫ s.i = e) : IsImage (s.monoFactorisation hs) where
  lift F := s.i ≫ F.e
  lift_fac F := by
    dsimp only [monoFactorisation]
    rw [Category.assoc, F.fac, ← hs, s.retract_assoc]

/-- The lift of the retract image to a monomorphic factorisation `F` is `i ≫ F.e`. -/
theorem isImage_lift (s : Retract Y X) (hs : s.r ≫ s.i = e) (F : MonoFactorisation e) :
    (s.isImage hs).lift F = s.i ≫ F.e :=
  (rfl)

/-- Two retracts splitting the same idempotent are canonically isomorphic. -/
def isoOfIdempotent (s : Retract Y X) (t : Retract Z X) (hs : s.r ≫ s.i = e)
    (ht : t.r ≫ t.i = e) : Y ≅ Z :=
  (s.isImage hs).isoExt (t.isImage ht)

variable (s : Retract Y X) (t : Retract Z X) (hs : s.r ≫ s.i = e) (ht : t.r ≫ t.i = e)

/-- The comparison is the first inclusion followed by the second projection. -/
theorem isoOfIdempotent_hom : (s.isoOfIdempotent t hs ht).hom = s.i ≫ t.r :=
  (rfl)

/-- The inverse comparison is the comparison with the two retracts exchanged. -/
theorem isoOfIdempotent_inv :
    (s.isoOfIdempotent t hs ht).inv = (t.isoOfIdempotent s ht hs).hom :=
  (rfl)

/-- The comparison is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem isoOfIdempotent_hom_comp_i : (s.isoOfIdempotent t hs ht).hom ≫ t.i = s.i :=
  IsImage.isoExt_hom_m _ _

/-- The inverse comparison is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem isoOfIdempotent_inv_comp_i : (s.isoOfIdempotent t hs ht).inv ≫ s.i = t.i :=
  IsImage.isoExt_inv_m _ _

/-- The comparison is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem r_comp_isoOfIdempotent_hom : s.r ≫ (s.isoOfIdempotent t hs ht).hom = t.r := by
  rw [isoOfIdempotent_hom, ← Category.assoc, hs, ← ht, Category.assoc, t.retract,
    Category.comp_id]

/-- The inverse comparison is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem r_comp_isoOfIdempotent_inv : t.r ≫ (s.isoOfIdempotent t hs ht).inv = s.r :=
  t.r_comp_isoOfIdempotent_hom s ht hs

/-- A morphism compatible with the inclusions is the comparison. -/
theorem eq_isoOfIdempotent_hom {f : Y ⟶ Z} (hf : f ≫ t.i = s.i) :
    f = (s.isoOfIdempotent t hs ht).hom := by
  have := t.splitMono.mono
  rw [← cancel_mono t.i, hf, isoOfIdempotent_hom_comp_i]

/-- An isomorphism compatible with the inclusions is the comparison. -/
theorem eq_isoOfIdempotent {f : Y ≅ Z} (hf : f.hom ≫ t.i = s.i) :
    f = s.isoOfIdempotent t hs ht :=
  Iso.ext (s.eq_isoOfIdempotent_hom t hs ht hf)

end CategoryTheory.Retract
