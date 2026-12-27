/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant.Constant
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

/-!
# Constant morphisms of curves

A constant morphism from a curve `X` over a field `k` to a curve `Y` over `k` is a morphism
`X ⟶ Spec k ⟶ Y` through a `k`-rational point of `Y`, for instance `X ⟶ ℙ¹_k` with value a point
`a ∈ k` of an affine chart of the projective line. Its image is a closed point, so it is not
dominant (`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`); it induces no
homomorphism `k(Y) ⟶ k(X)` of function fields compatible with the pullback of sections
(`AlgebraicGeometry.Scheme.Hom.not_exists_germToFunctionField_comp_eq_of_section`); and it is not
a morphism of the category `TauCeti.AlgebraicGeometry.RegularProperCurveCat k` of regular proper
curves, whose morphisms are the dominant `k`-morphisms
(`TauCeti.AlgebraicGeometry.RegularProperCurveCat.hom_ne_comp_of_section`). Conversely, a
universally closed morphism between irreducible schemes of dimension at most one is dominant as
soon as its image has more than one point
(`AlgebraicGeometry.Scheme.Hom.isDominant_iff_nontrivial_range`). A `k`-morphism of regular proper
curves is proper, so the `k`-morphisms this category leaves out are exactly those whose image is a
single point.

On the projective line, the point with coordinate `a` in either affine chart is a `k`-rational
point (`TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_id_comp_over`), and the constant
morphisms with these values are not dominant
(`TauCeti.AlgebraicGeometry.projectiveLine.not_isDominant_comp_polynomialPoint`).

## Main results

* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.hom_ne_comp_of_section`: no morphism of regular
  proper curves factors through a rational point.
* `TauCeti.AlgebraicGeometry.projectiveLine.not_isDominant_comp_polynomialPoint`: a constant
  morphism to the projective line is not dominant.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6 and Corollary I.6.12.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k]

/-- **A constant morphism is not a morphism of regular proper curves**: no morphism `g : X ⟶ Y`
of regular proper curves over `k` factors through a `k`-rational point `p` of `Y`, since the
morphisms of `RegularProperCurveCat k` are dominant and a morphism through a rational point is
not. -/
theorem RegularProperCurveCat.hom_ne_comp_of_section {X Y : RegularProperCurveCat k}
    {p : Spec (.of k) ⟶ Y.toScheme} (hp : p ≫ (Y.toScheme ↘ Spec (.of k)) = 𝟙 _) (g : X ⟶ Y)
    (c : X.toScheme ⟶ Spec (.of k)) : g.hom ≠ c ≫ p := fun h ↦ by
  have := Scheme.IsCurveOver.nontrivial k Y.toScheme
  exact Scheme.Hom.not_isDominant_comp_of_section hp c (h ▸ g.isDominant)

namespace projectiveLine

variable (k) in
/-- Over a field `k`, the point with coordinate `a ∈ k` in an affine chart of the projective line
is a `k`-rational point: a section of the structure morphism `ℙ¹_k ⟶ Spec k`. -/
@[reassoc (attr := simp)]
lemma polynomialPoint_id_comp_over (i : Fin 2) (a : k) :
    polynomialPoint k (RingHom.id k) i a ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 _ := by
  rw [polynomialPoint_over, CommRingCat.ofHom_id, Spec.map_id]

/-- **A constant morphism to the projective line is not dominant**: a morphism `X ⟶ Spec k ⟶ ℙ¹_k`
with value the point with coordinate `a ∈ k` in an affine chart is not dominant. -/
theorem not_isDominant_comp_polynomialPoint {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) (i : Fin 2)
    (a : k) : ¬ IsDominant (c ≫ polynomialPoint k (RingHom.id k) i a) := by
  have := Scheme.IsCurveOver.nontrivial k (projectiveLine k)
  exact Scheme.Hom.not_isDominant_comp_of_section (polynomialPoint_id_comp_over k i a) c

end projectiveLine

end TauCeti.AlgebraicGeometry
