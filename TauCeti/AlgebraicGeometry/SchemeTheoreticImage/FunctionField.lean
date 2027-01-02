/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Rational functions on a scheme-theoretic image

Let `f : X ⟶ Y` be a morphism from an integral scheme, and let `Z` be its
scheme-theoretic image, an integral closed subscheme of `Y`. The generic point of `Z` is the image
of that of `X`, and `X ⟶ Z` is dominant, so the rational functions on `Z` pull back to rational
functions on `X`. This file computes the pullback in two cases: on the restriction to `Z` of a
function on an open of `Y`, it is the pullback of the function along `f`; on the pullback to `Z` of
a rational function `r` along a dominant composite `Z ⟶ Y ⟶ S`, it is the pullback of `r` along
`X ⟶ S`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.residueDegree_imageι_genericPoint_eq_one`: the generic point of `Z`
  has residue degree one over `S` if `X ⟶ S` is surjective on stalks;
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_toImage_germToFunctionField`: the pullback to `X`
  of the restriction to `Z` of a function on `Y`;
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_imageι_comp_toImage`: the pullback to `X` of a
  rational function pulled back to `Z`.
* `AlgebraicGeometry.Scheme.Hom.finrank_fieldRange_functionFieldMap_toImage`: a morphism from an
  integral scheme whose map of local rings at the generic point is surjective has degree one over
  its scheme-theoretic image.
* `AlgebraicGeometry.Scheme.Hom.fieldRange_functionFieldMap_toImage_of_comp_eq`: composing a
  dominant morphism to an integral scheme with a closed immersion does not change the rational
  functions pulled back from the image.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X]

/-- If the composite `f ≫ p : X ⟶ S` is surjective on stalks, the generic point of the
scheme-theoretic image of `f` has residue degree one over `S`. For a rational section `f` of `p`,
defined at the generic point of `S`, this is the generic point of the closure of the section. -/
lemma residueDegree_imageι_genericPoint_eq_one (p : Y ⟶ S) [SurjectiveOnStalks (f ≫ p)] :
    p.residueDegree (f.imageι (genericPoint f.image)) = 1 := by
  have h := residueDegree_comp f p (genericPoint X)
  rw [residueDegree_eq_one_of_surjectiveOnStalks] at h
  rw [imageι_genericPoint]
  exact Nat.eq_one_of_mul_eq_one_right h.symm

/-- The pullback to `X` of the restriction of a function `h` on an open `V` of `Y` to the
scheme-theoretic image of `f : X ⟶ Y` is the pullback of `h` along `f`. -/
lemma functionFieldMap_toImage_germToFunctionField (V : Y.Opens) [Nonempty (f.imageι ⁻¹ᵁ V)]
    [Nonempty (f ⁻¹ᵁ V)] (h : Γ(Y, V)) :
    f.toImage.functionFieldMap
        (f.image.germToFunctionField (f.imageι ⁻¹ᵁ V) (f.imageι.app V h)) =
      X.germToFunctionField (f ⁻¹ᵁ V) (f.app V h) := by
  -- the open `f ⁻¹ᵁ V` occurs in the types of the sections, so `f` cannot be rewritten in place
  have key (g : X ⟶ Y) (hg : f.toImage ≫ f.imageι = g) [Nonempty (g ⁻¹ᵁ V)] :
      f.toImage.functionFieldMap
          (f.image.germToFunctionField (f.imageι ⁻¹ᵁ V) (f.imageι.app V h)) =
        X.germToFunctionField (g ⁻¹ᵁ V) (g.app V h) := by
    subst hg
    -- for a composite, the preimage of `V` is by definition the iterated preimage, and the action
    -- on sections is the composite of the actions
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

/-- Let `f : X ⟶ Y` be a morphism from an integral scheme whose map of local rings at the generic
point of `X` is surjective. Then `f` has degree one over its scheme-theoretic image: the function
field of `X` has degree one over the function field of the image. -/
@[simp]
theorem finrank_fieldRange_functionFieldMap_toImage {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (hf : Function.Surjective (f.stalkMap (genericPoint X))) :
    Module.finrank f.toImage.functionFieldMap.hom.fieldRange X.functionField = 1 := by
  have := f.isIso_stalkMap_toImage_of_surjective hf
  rw [← Hom.topologicalDegree_toRationalMap, RationalMap.topologicalDegree_eq_one_iff_isIso,
    Hom.functionFieldMap_toRationalMap]
  infer_instance

/-- **A closed immersion does not change the rational functions pulled back from the image**: if
`g = f ≫ i` for a dominant morphism `f : X ⟶ Y` to an integral scheme and a closed immersion `i`,
the scheme-theoretic image of `g` is `Y`, and the rational functions on it pull back along
`X ⟶ g.image` to those pulled back along `f`. -/
theorem fieldRange_functionFieldMap_toImage_of_comp_eq [IsIntegral Y] [IsDominant f]
    {Z : Scheme.{u}} (i : Y ⟶ Z) [IsClosedImmersion i] (g : X ⟶ Z) (hg : f ≫ i = g) :
    g.toImage.functionFieldMap.hom.fieldRange = f.functionFieldMap.hom.fieldRange := by
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  -- `g.toImage` is `f` followed by the isomorphisms `Y ≅ f.image ≅ g.image`
  have hcomp : (inv f.imageι ≫ (f.imageCompIso i g hg).hom).functionFieldMap ≫
      f.functionFieldMap = g.toImage.functionFieldMap := by
    rw [← functionFieldMap_comp]
    congr 1
    rw [← f.toImage_imageCompIso_hom i g hg, ← Category.assoc, cancel_mono, IsIso.comp_inv_eq,
      f.toImage_imageι]
  rw [← hcomp, CommRingCat.hom_comp, ← RingHom.map_fieldRange, RingHom.fieldRange_eq_top_iff.mpr
    (ConcreteCategory.bijective_of_isIso
      (inv f.imageι ≫ (f.imageCompIso i g hg).hom).functionFieldMap).2,
    Subfield.map_top]

end AlgebraicGeometry.Scheme.Hom
