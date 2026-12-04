/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Canonical line bundles of smooth schemes

The sheaf of top differential forms on a smooth scheme of constant relative dimension
over an affine base is a line bundle. A map over the base between smooth schemes of
the same relative dimension pulls back top forms and hence induces a map of these
line bundles.

Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Canonical.lean
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- The canonical line bundle of a smooth scheme of relative dimension `n` over `Spec R` is
its sheaf of differential `n`-forms. -/
def _root_.AlgebraicGeometry.Scheme.canonicalBundle (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] : InvertibleSheaf X :=
  ⟨differentialForms R (X ↘ Spec (.of R)) n, isInvertible_differentialForms R X n⟩

/-- The underlying module of the canonical line bundle is the sheaf of top forms. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.canonicalBundle_obj (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    (X.canonicalBundle R n).obj = differentialForms R (X ↘ Spec (.of R)) n :=
  (rfl)

variable {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (n : ℕ)
  [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]

/-- Pullback of top differential forms, as a morphism between canonical line bundles. -/
def _root_.AlgebraicGeometry.Scheme.Hom.canonicalBundleMap :
    (InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n) ⟶ X.canonicalBundle R n :=
  ObjectProperty.homMk <|
    eqToHom (by rw [InvertibleSheaf.pullback_obj_obj, Scheme.canonicalBundle_obj]) ≫
      differentialFormsPullbackHom R f n ≫ eqToHom (X.canonicalBundle_obj R n).symm

/-- On the underlying modules, the canonical bundle morphism is pullback of differential
forms in top degree. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.canonicalBundleMap_hom :
    (f.canonicalBundleMap R n).hom =
      eqToHom (by rw [InvertibleSheaf.pullback_obj_obj, Scheme.canonicalBundle_obj]) ≫
        differentialFormsPullbackHom R f n ≫ eqToHom (X.canonicalBundle_obj R n).symm :=
  (rfl)

end TauCeti.AlgebraicGeometry
