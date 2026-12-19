/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Image.Basic
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.CategoryTheory.Comma.Over.OverClass
import TauCeti.AlgebraicGeometry.Curves.Morphism

/-!
# Morphisms from regular curves factor through the normalization of their image

Let `X` be a regular curve over a field `k` (an integral scheme, proper of dimension one over `k`,
whose codimension-one local rings are discrete valuation rings), `Z` a `k`-scheme separated and
locally of finite type over `k`, and `g : X ⟶ Z` a `k`-morphism. Write `C` for the
scheme-theoretic image of `g`, `g' : X ⟶ C` for the factorization of `g` through it
(`AlgebraicGeometry.Scheme.Hom.toImage`) and `ν : C^ν ⟶ C` for the normalization of `C` in its
function field. Since `C` is integral and locally of finite type over `k`, the normalization `ν` is
finite and birational, so it is a modification.

Every local ring of `X` is a valuation ring, so `g'` lifts uniquely along `ν`: there is exactly one
morphism `h : X ⟶ C^ν` with `ν ∘ h = g'`
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_fromNormalization_eq_toImage`). It is a dominant
`k`-morphism whose pullback of rational functions is `g'^*`, read through the identification
`k(C^ν) = k(C)` (`TauCeti.AlgebraicGeometry.IsModification.functionFieldMap_lift`). When `g` is
nonconstant, that is when `C` has more than one point, `C` and `C^ν` are curves over `k`, `C^ν` is
regular (`AlgebraicGeometry.Scheme.IsCurveOver.isRegular_normalization`), and `h` is finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_comp_fromNormalization_eq_toImage`). The factor `h`
need not be birational: a map from the projective line onto a nodal plane cubic can factor through
a degree-two cover of the normalization.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_fromNormalization_eq_toImage`: a morphism from a
  regular curve factors uniquely through the normalization of its scheme-theoretic image.
* `AlgebraicGeometry.Scheme.Hom.isOver_of_comp_fromNormalization_eq_toImage`: the factor is a
  morphism over `k`.
* `AlgebraicGeometry.Scheme.Hom.isFinite_of_comp_fromNormalization_eq_toImage`: for a nonconstant
  morphism, the factor is finite.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition I.6.8, Exercise II.3.8
  (the universal property of the normalization) and Proposition II.6.8.
* [Stacks Project, Lemma 0BXZ](https://stacks.math.columbia.edu/tag/0BXZ) (extending morphisms
  from normal curves).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable (k : Type u) [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] (g : X ⟶ Z)

omit [X.Over (Spec (.of k))] in
include k in
/-- The normalization of the scheme-theoretic image of `g` in its function field is a
modification: it is finite, as the image is integral and locally of finite type over `k`. -/
private theorem isModification_fromNormalization_image [IsIntegral X]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] :
    IsModification (g.image.fromSpecStalk (genericPoint g.image)).fromNormalization := by
  have : LocallyOfFiniteType (g.image ↘ Spec (.of k)) := by
    rw [IdealSheafData.over_eq_subschemeι_comp]
    infer_instance
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (g.image ↘ Spec (.of k))
  infer_instance

/-- **The factor through the normalization of the image is a `k`-morphism**: for a `k`-morphism
`g` from an integral scheme, a morphism `h : X ⟶ C^ν` with `ν ∘ h = g.toImage` lies over `k`. -/
theorem isOver_of_comp_fromNormalization_eq_toImage [IsIntegral X] [g.IsOver (Spec (.of k))]
    {h : X ⟶ (g.image.fromSpecStalk (genericPoint g.image)).normalization}
    (hh : h ≫ (g.image.fromSpecStalk (genericPoint g.image)).fromNormalization = g.toImage) :
    h.IsOver (Spec (.of k)) :=
  homIsOver_of_comp_eq _ hh

variable [X.IsCurveOver k] [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- **For a nonconstant morphism, the factor through the normalization of the image is finite**:
for a `k`-morphism `g` into a scheme separated over `k`, if the scheme-theoretic image `C` of `g`
has more than one point, a morphism `h : X ⟶ C^ν` with `ν ∘ h = g.toImage` is a finite morphism of
curves over `k`. -/
theorem isFinite_of_comp_fromNormalization_eq_toImage [IsSeparated (Z ↘ Spec (.of k))]
    [g.IsOver (Spec (.of k))] (hg : ¬ Subsingleton g.image)
    {h : X ⟶ (g.image.fromSpecStalk (genericPoint g.image)).normalization}
    (hh : h ≫ (g.image.fromSpecStalk (genericPoint g.image)).fromNormalization = g.toImage) :
    IsFinite h := by
  have : g.image.IsCurveOver k := g.isCurveOver_image_of_not_subsingleton hg
  have := isModification_fromNormalization_image k g
  have := isOver_of_comp_fromNormalization_eq_toImage k g hh
  have : IsDominant (h ≫ (g.image.fromSpecStalk (genericPoint g.image)).fromNormalization) := by
    rw [hh]
    infer_instance
  have := IsModification.isDominant_of_isDominant_comp
    (g.image.fromSpecStalk (genericPoint g.image)).fromNormalization h
  have := IsCurveOver.isCurveOver_normalization k (X := g.image)
  exact h.isFinite_of_isDominant_of_isCurveOver (k := k)

include k in
/-- **A morphism from a regular curve factors uniquely through the normalization of its image**:
for a regular curve `X` over `k` and a morphism `g : X ⟶ Z` into a `k`-scheme locally of finite
type over `k`, with scheme-theoretic image `C` and normalization `ν : C^ν ⟶ C` of `C` in its
function field, there is exactly one morphism `h : X ⟶ C^ν` with `ν ∘ h = g.toImage`. -/
theorem existsUnique_comp_fromNormalization_eq_toImage
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] :
    ∃! h : X ⟶ (g.image.fromSpecStalk (genericPoint g.image)).normalization,
      h ≫ (g.image.fromSpecStalk (genericPoint g.image)).fromNormalization = g.toImage := by
  have := isModification_fromNormalization_image k g
  exact IsModification.existsUnique_comp_eq _ (IsCurveOver.valuationRing_stalk k X) g.toImage

end AlgebraicGeometry.Scheme.Hom
