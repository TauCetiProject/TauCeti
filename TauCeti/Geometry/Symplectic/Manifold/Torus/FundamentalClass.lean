/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.FundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.Torus.RiemannSurface

/-!
# The class of an embedded pseudoholomorphic torus

An embedded pseudoholomorphic curve parametrized by an injective pseudoholomorphic immersion `u`
of the torus `ℝ / pℤ × ℝ / qℤ` (`TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`) has
class `u_*[ℂ ⧸ Λ]`, the image of the fundamental class of the complex orientation of the Riemann
surface `ℂ ⧸ Λ`, `Λ = pℤ + qiℤ`. The classes of parametrized orbit tori of symplectic suspensions
are instead expressed through the ordered cross product `[ℝ / pℤ] × [ℝ / qℤ]` of the circuit
classes of the two circles (`TauCeti.addCircleProdFundamentalClass`). Since `[ℂ ⧸ Λ]` corresponds
to `-([ℝ / pℤ] × [ℝ / qℤ])`
(`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`), the
class of the curve, read with coefficients `ℤ`, is `-u_*([ℝ / pℤ] × [ℝ / qℤ])`.

By contrast the period of a closed two-form on `[ℝ / pℤ] × [ℝ / qℤ]` is its integral for the
product orientation (`TauCeti.closedFormHomologyPeriod_addCircleProdFundamentalClass`), so for a
smooth `u` the period of a closed two-form `β` on the class of such a curve is minus the integral
of `u^* β` over the torus with its product orientation
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`).

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.uliftIntHomologyIso_homologyClass_ofAddCircleProd`: the
  class of an embedded pseudoholomorphic torus parametrized by `u` is `-u_*([ℝ / pℤ] × [ℝ / qℤ])`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (orientations and fundamental classes).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace EmbeddedPseudoholomorphicCurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {p q : ℝ} [Fact (0 < p)]
  [Fact (0 < q)] {u : AddCircle p × AddCircle q → X}

/-- **The class of an embedded pseudoholomorphic torus.** Let `u` be an injective `C¹` immersion
of the torus `ℝ / pℤ × ℝ / qℤ` which is pseudoholomorphic for its standard almost complex structure.
Read with coefficients `ℤ`, the class `[C] ∈ H₂(X; ℤ)` of the embedded pseudoholomorphic curve `C`
that `u` parametrizes is `-u_*([ℝ / pℤ] × [ℝ / qℤ])`, minus the image of the ordered cross product
of the circuit classes of the two circles. -/
theorem uliftIntHomologyIso_homologyClass_ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.addCircleProd p q) J u) :
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (ofAddCircleProd hu hinj hhol).homologyClass =
      -ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.contMDiff.continuous⟩
        (addCircleProdFundamentalClass p q) := by
  -- The parametrization of the curve is `u` after the identification `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ`.
  have hcomp : (ofAddCircleProd hu hinj hhol).toContinuousMap =
      (⟨u, hu.contMDiff.continuous⟩ : C(AddCircle p × AddCircle q, X)).comp
        (rectangularLatticeQuotientDiffeomorph p q 1).toHomeomorph.toContinuousMap :=
    ContinuousMap.ext fun x ↦ by
      rw [coe_toContinuousMap, toFun_ofAddCircleProd]
      exact congrArg u (congrFun (coe_rectangularLatticeQuotientDiffeomorph p q 1) x).symm
  rw [homologyClass_def, uliftIntHomologyIso_hom]
  refine (HomologicalOrientation.map_uliftIntIso_mapFundamentalClass _ _ _).trans ?_
  rw [← ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map, hcomp]
  have h := congrArg (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.contMDiff.continuous⟩)
    (singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass p q 1)
  rw [map_neg] at h
  -- The parametrizing surface of the curve is `ℂ ⧸ Λ` by definition, which `rw` does not see.
  exact (ContinuousMap.singularHomologyMap_comp _ _ _).trans h

end EmbeddedPseudoholomorphicCurve

end TauCeti
