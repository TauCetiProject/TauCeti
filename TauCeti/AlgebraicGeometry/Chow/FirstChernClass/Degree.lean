/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Degree
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ChowGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Numerical
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison

/-!
# The degree of the first Chern class on a curve

For a line bundle `L` on a curve `X` over a field `k` (an integral scheme, proper over `k`, of
dimension one, possibly singular), the degree of the zero-cycle class `c₁(L) ∩ [X]` is the degree
of `L`, defined by Euler characteristics as `χ(L) - χ(𝒪_X)`
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree`). This identifies the
intersection-theoretic degree with the degree of line bundles used for Riemann–Roch on curves.

It is the case of dimension one of the comparison of numerical intersection numbers with degrees of
products of first Chern classes (`TauCeti.AlgebraicGeometry.Chow.degree_c1Prod_fundamentalClass`):
the numerical intersection number of one line bundle on a curve is its Euler-characteristic degree
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_eq_eulerDegree`).

## Main declarations

* `Chow.degree_c1_fundamentalClass`: `deg (c₁(L) ∩ [X]) = χ(L) - χ(𝒪_X)`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.5.
* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ): degrees of
  invertible modules on proper curves.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [X.Over (Spec (.of κ))] [X.IsCurveOver κ]
  [IsLocallyNoetherian X]

/-- **The first Chern class on a curve computes the degree**: for a line bundle `L` on a curve `X`
over a field `k`, possibly singular, the degree of the zero-cycle class `c₁(L) ∩ [X]` is the
Euler-characteristic degree `χ(L) - χ(𝒪_X)` of `L`. -/
theorem degree_c1_fundamentalClass (a : LineBundleClass X) :
    ChowGroup.degree κ X (c1 κ 0 a
      (fundamentalClass (genericPoint_mem_pointsOfDimension_of_isCurveOver κ X))) =
        a.eulerDegree κ := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of κ))
  have h := degree_c1Prod_fundamentalClass κ (d := 0 + 1) (r := 1) rfl
    (genericPoint_mem_pointsOfDimension_of_isCurveOver κ X) fun _ ↦ Additive.ofMul a
  rwa [TotalChowGroup.c1Prod_one, TotalChowGroup.c1_of, TotalChowGroup.degree_of_zero,
    LineBundleClass.eulerIntersectionNumber_eq_eulerDegree κ
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ)).le] at h

end TauCeti.AlgebraicGeometry.Chow
