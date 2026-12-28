/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant.Constant

/-!
# Constant morphisms of curves

Let `X` and `Y` be curves over a field `k`. A constant morphism `X ⟶ Y` with `k`-rational value is
a morphism `X ⟶ Spec k ⟶ Y` factoring through a `k`-rational point of `Y`, for instance
`X ⟶ ℙ¹_k` with value a point `a ∈ k` of an affine chart of the projective line
(`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_polynomialPoint` in
`TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Constant`). (A morphism whose image
is a single point need not be of this form, since that point need not be `k`-rational.) Its image
is contained in a closed point, so it is not dominant
(`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`); it induces no homomorphism
`k(Y) ⟶ k(X)` of function fields compatible with the pullback of sections
(`AlgebraicGeometry.Scheme.Hom.not_exists_germToFunctionField_comp_eq_of_section`); and it is not
a morphism of the category `TauCeti.AlgebraicGeometry.RegularProperCurveCat k` of regular proper
curves, whose morphisms are the dominant `k`-morphisms
(`TauCeti.AlgebraicGeometry.RegularProperCurveCat.hom_ne_comp_of_section`). Conversely, a
universally closed morphism between irreducible schemes of dimension at most one is dominant as
soon as its image has more than one point
(`AlgebraicGeometry.Scheme.Hom.isDominant_iff_nontrivial_range`). A `k`-morphism of regular proper
curves is proper, so the `k`-morphisms this category leaves out are exactly those whose image is a
single point.

## Main results

* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.hom_ne_comp_of_section`: no morphism of regular
  proper curves factors through a rational point.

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

end TauCeti.AlgebraicGeometry
