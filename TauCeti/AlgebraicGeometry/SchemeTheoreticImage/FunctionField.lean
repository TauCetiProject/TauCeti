/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Rational functions on a scheme-theoretic image

Let `f : X ⟶ Y` be a morphism from an integral scheme, and let `Z` be its
scheme-theoretic image, an integral closed subscheme of `Y`. The generic point of `Z` is the image
of that of `X`, and `X ⟶ Z` is dominant, so the rational functions on `Z` pull back to rational
functions on `X`. This file computes the pullback in two cases: on the restriction to `Z` of a
function on `Y`, it is the pullback of the function along `f`; on the pullback to `Z` of a rational
function `r` along a dominant composite `Z ⟶ Y ⟶ S`, it is the pullback of `r` along `X ⟶ S`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.imageι_genericPoint`: the generic point of the image;
* `AlgebraicGeometry.Scheme.Hom.residueDegree_imageι_genericPoint`: the generic point of the image
  of a section `Spec K(X) ⟶ Y` over `X` has residue degree one over `X`;
* `AlgebraicGeometry.Scheme.Hom.isDominant_imageι_comp`: `Z ⟶ S` is dominant if `X ⟶ S` is;
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_toImage_germToFunctionField`: the pullback to `X`
  of the restriction to `Z` of a function on `Y`;
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_imageι_comp_toImage`: the pullback to `X` of a
  rational function pulled back to `Z`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X]

/-- The generic point of the scheme-theoretic image is the image of the generic point. -/
@[simp]
lemma imageι_genericPoint : f.imageι (genericPoint f.image) = f (genericPoint X) := by
  rw [← f.toImage.genericPoint_eq_of_isDominant, ← Scheme.Hom.comp_apply, f.toImage_imageι]

/-- Let `s : Spec K(X) ⟶ Y` be a rational section of `p : Y ⟶ X`, that is, a section over the
generic point. The generic point of its closure in `Y` has residue degree one over `X`. -/
lemma residueDegree_imageι_genericPoint (s : Spec X.functionField ⟶ Y) (p : Y ⟶ X)
    (hsp : s ≫ p = X.fromSpecStalk (genericPoint X)) :
    p.residueDegree (s.imageι (genericPoint s.image)) = 1 := by
  have h := residueDegree_comp s p (genericPoint _)
  rw [hsp, residueDegree_eq_one_of_surjectiveOnStalks] at h
  rw [imageι_genericPoint]
  exact Nat.eq_one_of_mul_eq_one_right h.symm

omit [IsIntegral X] in
/-- If the composite `X ⟶ Y ⟶ S` is dominant, so is its restriction to the scheme-theoretic image of
`X ⟶ Y`. -/
theorem isDominant_imageι_comp (p : Y ⟶ S) [IsDominant (f ≫ p)] :
    IsDominant (f.imageι ≫ p) := by
  have : IsDominant (f.toImage ≫ f.imageι ≫ p) := by rwa [f.toImage_imageι_assoc]
  exact .of_comp f.toImage _

/-- The pullback to `X` of the restriction of a function `h` on `Y` to the scheme-theoretic image of
`f : X ⟶ Y` is the pullback of `h` along `f`. -/
lemma functionFieldMap_toImage_germToFunctionField (h : Γ(Y, ⊤)) :
    f.toImage.functionFieldMap (f.image.germToFunctionField ⊤ (f.imageι.appTop h)) =
      X.germToFunctionField ⊤ (f.appTop h) := by
  have hf : f.toImage.appTop (f.imageι.appTop h) = f.appTop h := by
    rw [← CommRingCat.comp_apply, ← comp_appTop, f.toImage_imageι]
  exact (congr($(f.toImage.germToFunctionField_functionFieldMap ⊤) (f.imageι.appTop h))).trans
    (congrArg (X.germToFunctionField ⊤) hf)

/-- For a dominant composite `f ≫ p : X ⟶ S`, the pullback of rational functions to `X` is the
pullback to the scheme-theoretic image of `f` followed by the pullback from there to `X`. -/
lemma functionFieldMap_imageι_comp_toImage [IrreducibleSpace S] (p : Y ⟶ S) {q : X ⟶ S}
    [IsDominant (f.imageι ≫ p)] [IsDominant q] (hq : f ≫ p = q) :
    (f.imageι ≫ p).functionFieldMap ≫ f.toImage.functionFieldMap = q.functionFieldMap := by
  obtain rfl : f.toImage ≫ f.imageι ≫ p = q := by rw [f.toImage_imageι_assoc, hq]
  exact (functionFieldMap_comp _ _).symm

end AlgebraicGeometry.Scheme.Hom
