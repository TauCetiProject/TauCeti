/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Rational functions on a scheme-theoretic image

Let `f : X ⟶ Y` be a morphism from an integral scheme, and let `Z` be its
scheme-theoretic image, an integral closed subscheme of `Y`. The generic point of `Z` is the image
of that of `X`, and `X ⟶ Z` is dominant, so the rational functions on `Z` pull back to rational
functions on `X`. This file computes the pullback in two cases: on the restriction to `Z` of a
function on an open of `Y`, it is the pullback of the function along `f`; on the pullback to `Z` of a rational
function `r` along a dominant composite `Z ⟶ Y ⟶ S`, it is the pullback of `r` along `X ⟶ S`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.residueDegree_imageι_genericPoint_eq_one_of_comp_eq_fromSpecStalk`:
  the generic point of the image
  of a section `Spec K(X) ⟶ Y` over `X` has residue degree one over `X`;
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

/-- Let `s : Spec K(X) ⟶ Y` be a rational section of `p : Y ⟶ X`, that is, a section over the
generic point. The generic point of its closure in `Y` has residue degree one over `X`. -/
lemma residueDegree_imageι_genericPoint_eq_one_of_comp_eq_fromSpecStalk
    (s : Spec X.functionField ⟶ Y) (p : Y ⟶ X)
    (hsp : s ≫ p = X.fromSpecStalk (genericPoint X)) :
    p.residueDegree (s.imageι (genericPoint s.image)) = 1 := by
  have h := residueDegree_comp s p (genericPoint _)
  rw [hsp, residueDegree_eq_one_of_surjectiveOnStalks] at h
  rw [imageι_genericPoint]
  exact Nat.eq_one_of_mul_eq_one_right h.symm

/-- The pullback to `X` of the restriction of a function `h` on an open `V` of `Y` to the
scheme-theoretic image of `f : X ⟶ Y` is the pullback of `h` along `f`. -/
lemma functionFieldMap_toImage_germToFunctionField (V : Y.Opens) [Nonempty (f.imageι ⁻¹ᵁ V)]
    [Nonempty (f ⁻¹ᵁ V)] (h : Γ(Y, V)) :
    f.toImage.functionFieldMap
        (f.image.germToFunctionField (f.imageι ⁻¹ᵁ V) (f.imageι.app V h)) =
      X.germToFunctionField (f ⁻¹ᵁ V) (f.app V h) := by
  have key (g : X ⟶ Y) (hg : f.toImage ≫ f.imageι = g) [Nonempty (g ⁻¹ᵁ V)] :
      f.toImage.functionFieldMap
          (f.image.germToFunctionField (f.imageι ⁻¹ᵁ V) (f.imageι.app V h)) =
        X.germToFunctionField (g ⁻¹ᵁ V) (g.app V h) := by
    subst hg
    exact congr($(f.toImage.germToFunctionField_functionFieldMap (f.imageι ⁻¹ᵁ V))
      (f.imageι.app V h))
  exact key f f.toImage_imageι

/-- For a dominant composite `f ≫ p : X ⟶ S`, the pullback of rational functions to `X` is the
pullback to the scheme-theoretic image of `f` followed by the pullback from there to `X`. -/
lemma functionFieldMap_imageι_comp_toImage [IrreducibleSpace S] (p : Y ⟶ S) {q : X ⟶ S}
    [IsDominant (f.imageι ≫ p)] [IsDominant q] (hq : f ≫ p = q) :
    (f.imageι ≫ p).functionFieldMap ≫ f.toImage.functionFieldMap = q.functionFieldMap := by
  obtain rfl : f.toImage ≫ f.imageι ≫ p = q := by rw [f.toImage_imageι_assoc, hq]
  exact (functionFieldMap_comp _ _).symm

end AlgebraicGeometry.Scheme.Hom
