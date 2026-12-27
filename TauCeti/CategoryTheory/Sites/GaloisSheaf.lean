/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.CategoryTheory.Sites.ContinuousMap

/-!
# Galois-valued sections on the v-site

The absolute Galois group of a field gives a v-sheaf of continuous maps on a test
category with an underlying space functor satisfying the hypotheses of
`ContinuousMap.isSheaf_vTopology_yonedaPresheaf`.

## Main results

* `TauCeti.PreAdic.galoisSheaf` is this sheaf, with sections described by
  `galoisSheaf_obj` and restriction by `galoisSheaf_restriction`.
* `galoisSheaf_empty` gives uniqueness on an empty test space.
* `galoisSheaf_distinct_constants` distinguishes constants at a specified point.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry* (2020),
  Lecture 18, Lemma 18.1.2, for the Galois group in the integral quotient.
* P. Scholze, *Étale cohomology of diamonds* (2017), §10, before Definition 10.12.
* `ContinuousMap.isSheaf_vTopology_yonedaPresheaf` for descent.
-/

public section

open CategoryTheory Topology

namespace TauCeti.PreAdic

universe u v w a

variable {D : Type u} [Category.{v} D] (F : D ⥤ TopCat.{w})
  [F.vPrecoverage.HasPullbacks] [F.vPrecoverage.IsStableUnderBaseChange]
  (hF : ∀ X, IsLocallySpectralSpace (F.obj X))
  (hmap : ∀ ⦃X Y : D⦄ (f : Y ⟶ X), IsLocallySpectralMap (F.map f))
  (hgen : ∀ ⦃X Y : D⦄ (f : Y ⟶ X), GeneralizingMap (F.map f))
  (hlift : ∀ ⦃X Y Z : D⦄ (f : Y ⟶ X) (g : Z ⟶ X) (y : F.obj Y) (z : F.obj Z),
    F.map f y = F.map g z → ∃ (W : D) (p : W ⟶ Y) (q : W ⟶ Z) (t : F.obj W),
      p ≫ f = q ≫ g ∧ F.map p t = y ∧ F.map q t = z)
  (K : Type a) [Field K]

/-- The v-sheaf of continuous maps to the absolute Galois group of `K`. The underlying
spaces are locally spectral, the maps locally spectral and generalizing, and pairs of
points over a common image lift to a common object. V-covers admit pullbacks and are
stable under base change. The body is exposed so sections can be used as continuous maps. -/
@[expose]
noncomputable def galoisSheaf : Sheaf F.vTopology (Type (max w a)) :=
  ⟨ContinuousMap.yonedaPresheaf F (Field.absoluteGaloisGroup K),
    ContinuousMap.isSheaf_vTopology_yonedaPresheaf hF hmap hgen hlift _⟩

/-- Sections on `X` are continuous maps from its underlying space to the Galois group. -/
theorem galoisSheaf_obj (X : D) :
    (galoisSheaf F hF hmap hgen hlift K).obj.obj (Opposite.op X) =
      C(F.obj X, Field.absoluteGaloisGroup K) :=
  (rfl)

/-- Restriction is precomposition with the underlying continuous map. -/
@[simp]
theorem galoisSheaf_restriction {X Y : D} (f : X ⟶ Y)
    (s : C(F.obj Y, Field.absoluteGaloisGroup K)) :
    (galoisSheaf F hF hmap hgen hlift K).obj.map f.op s = s.comp (F.map f).hom :=
  (rfl)

/-- An empty test space has exactly one section. -/
theorem galoisSheaf_empty (X : D) [IsEmpty (F.obj X)] :
    ∃! _ : (galoisSheaf F hF hmap hgen hlift K).obj.obj (Opposite.op X), True :=
  ⟨ContinuousMap.const _ 1, trivial, fun _ _ ↦ ContinuousMap.ext fun x ↦ isEmptyElim x⟩

/-- At a specified point of a test space, distinct Galois elements give distinct
constant sections. -/
theorem galoisSheaf_distinct_constants {X : D} (x : F.obj X)
    {g h : Field.absoluteGaloisGroup K} (hne : g ≠ h) :
    @Ne ((galoisSheaf F hF hmap hgen hlift K).obj.obj (Opposite.op X))
      (ContinuousMap.const (F.obj X) g) (ContinuousMap.const (F.obj X) h) :=
  fun he ↦ hne (congrArg (fun s : C(F.obj X, Field.absoluteGaloisGroup K) ↦ s x) he)

end TauCeti.PreAdic

