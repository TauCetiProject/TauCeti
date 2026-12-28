/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.PlaneCurve
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient

/-!
# The arithmetic genus of a Weierstrass curve

The projective model `W.projModel` of a Weierstrass curve `W` over a field `k` is the plane cubic
`Proj (k[X, Y, Z] ⧸ (W(X, Y, Z)))`. By the cohomology of plane curves
(`HomogeneousIdeal.two_mul_genus_proj_quotientGrading`), every plane cubic has arithmetic genus
`p_a = dim_k H¹(𝒪) = 1`, whether or not it is smooth. So `W.projModel` has genus one for every
Weierstrass curve `W`, elliptic or not. For example the nodal cubic `y² = x³ + x²` has arithmetic
genus one, although its normalization is the projective line.

## Main results

* `WeierstrassCurve.genus_projModel`: the projective model of every Weierstrass curve over a field,
  singular or not, has arithmetic genus one.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise III.5.3 (the arithmetic genus) and Example V.1.5.1
  (the arithmetic genus of a plane curve).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace WeierstrassCurve

variable {k : Type u} [Field k] (W : WeierstrassCurve k)

/-- The Weierstrass polynomial does not vanish: it takes the value `-1` at `[1 : 0 : 0]`. -/
private theorem polynomial_ne_zero : W.toProjective.polynomial ≠ 0 := fun h ↦ by
  simpa [Projective.eval_polynomial] using congrArg (MvPolynomial.eval ![1, 0, 0]) h

/-- **The arithmetic genus of a Weierstrass curve is one.** The projective model of a Weierstrass
curve over a field, smooth or singular, has `dim_k H¹(𝒪) = 1`, as for every plane cubic. -/
theorem genus_projModel : W.projModel.genus k = 1 := by
  -- The projective model is by definition `Proj (k[X, Y, Z] ⧸ (W(X, Y, Z)))`.
  let f : W.projModel ⟶ Proj W.toProjective.homogeneousIdeal.quotientGrading := 𝟙 _
  have : IsIso f := inferInstanceAs (IsIso (𝟙 _))
  have : f.IsOver (Spec (.of k)) := ⟨(Category.id_comp _).trans
    ((HomogeneousIdeal.over_proj_quotientGrading _).trans W.projModelOver_eq_toSpecCoeff.symm)⟩
  have h := W.toProjective.homogeneousIdeal.two_mul_genus_proj_quotientGrading
    W.toProjective.toIdeal_homogeneousIdeal W.toProjective.isHomogeneous_polynomial
    W.polynomial_ne_zero three_pos
  rw [genus_eq_of_isIso k f]
  push_cast at h
  omega

end WeierstrassCurve
