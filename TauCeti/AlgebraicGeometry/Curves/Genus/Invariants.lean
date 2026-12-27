/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.Variety.Invariants

/-!
# The invariants of a smooth proper curve

On a smooth proper geometrically connected curve `X` over a field `k`, the three invariants read
off from differential forms and from `𝒪_X` coincide with the genus `g = dim_k H¹(X, 𝒪_X)`:
`h^{1,0}(X) = p_g(X) = q(X) = g`. The equality `h^{1,0} = q` is the curve case of the Hodge
symmetry `h^{1,0} = h^{0,1}`; unlike its higher-dimensional analogue it holds in every
characteristic, since it comes from Serre duality on the curve
(`TauCeti.AlgebraicGeometry.finrank_cohomology_zero_relativeDifferentials_of_smooth`) rather than
from Hodge theory. The equality `h^{1,0} = p_g` is the case `n = 1` of `h^{n,0} = p_g`.

## Main declarations

* `AlgebraicGeometry.Scheme.hodgeNumberZero_one_eq_irregularity`: `h^{1,0} = q` on a curve;
* `AlgebraicGeometry.Scheme.geometricGenus_eq_irregularity`: `p_g = q` on a curve.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Remark III.7.12.2 (the arithmetic
  and geometric genus of a curve agree).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- **`h^{1,0} = q` on a curve.** On a smooth proper geometrically connected curve over `k`, the
global `1`-forms have dimension the irregularity `dim_k H¹(X, 𝒪_X)`, in every characteristic. -/
theorem hodgeNumberZero_one_eq_irregularity : X.hodgeNumberZero k 1 = X.irregularity k := by
  rw [hodgeNumberZero_one, finrank_cohomology_zero_relativeDifferentials_of_smooth,
    irregularity_eq_genus]

/-- **`p_g = q` on a curve.** On a smooth proper geometrically connected curve over `k`, the
geometric genus is the irregularity `dim_k H¹(X, 𝒪_X)`, the genus of the curve. -/
theorem geometricGenus_eq_irregularity :
    haveI := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
    X.geometricGenus k = X.irregularity k := by
  rw [← hodgeNumberZero_eq_geometricGenus k X 1, hodgeNumberZero_one_eq_irregularity]

end AlgebraicGeometry.Scheme
