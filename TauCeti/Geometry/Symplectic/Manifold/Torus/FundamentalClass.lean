/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.RectangularLatticeFundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.Torus.RiemannSurface

/-!
# The class of an embedded pseudoholomorphic torus

For positive periods `p` and `q`, an injective pseudoholomorphic immersion `u` of the torus
`ℝ / pℤ × ℝ / qℤ` with its standard almost complex structure is an embedded pseudoholomorphic
curve parametrized by the complex torus `ℂ ⧸ (pℤ + qiℤ)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`). Its class
(`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`) is the image of the fundamental class of
`ℂ ⧸ (pℤ + qiℤ)` for its complex orientation, which the identification `[z] ↦ ([Re z], [Im z])`
sends to `-[ℝ / pℤ] × [ℝ / qℤ]`
(`TauCeti.singularHomologyMap_rectangularLatticeQuotientAddEquiv_intFundamentalClass`). So the
curve has class `-u_*([ℝ / pℤ] × [ℝ / qℤ])`
(`TauCeti.EmbeddedPseudoholomorphicCurve.map_uliftIntIso_homologyClass_ofAddCircleProd`).

By contrast the period of a closed two-form on `[ℝ / pℤ] × [ℝ / qℤ]` is its integral for the
product orientation (`TauCeti.closedFormHomologyPeriod_addCircleProdFundamentalClass`), so for a
smooth `u` the period of a closed two-form `β` on the class of such a curve is minus the integral
of `u^* β` over the torus with its product orientation
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`).

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.map_uliftIntIso_homologyClass_ofAddCircleProd`: the
  class of the embedded pseudoholomorphic torus parametrized through `u` is
  `-u_*([ℝ / pℤ] × [ℝ / qℤ])`.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

namespace EmbeddedPseudoholomorphicCurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {p q : ℝ} [Fact (0 < p)]
  [Fact (0 < q)] {u : AddCircle p × AddCircle q → X}

/-- **The class of an embedded pseudoholomorphic torus.** Let `u` be an injective `C¹` immersion
of the torus `ℝ / pℤ × ℝ / qℤ`, pseudoholomorphic for its standard almost complex structure. The
embedded pseudoholomorphic curve it parametrizes through `ℂ ⧸ (pℤ + qiℤ)` has, with coefficients
changed from `ULift ℤ` to `ℤ`, the class `-u_*([ℝ / pℤ] × [ℝ / qℤ])`. -/
theorem map_uliftIntIso_homologyClass_ofAddCircleProd
    (hu : Manifold.IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) I 1 u) (hinj : Injective u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.addCircleProd p q) J u) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of X)).hom (ofAddCircleProd hu hinj hhol).homologyClass =
      -ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.contMDiff.continuous⟩
        (addCircleProdFundamentalClass p q) := by
  -- The parametrization is `u` after the identification `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ`.
  have hcomp : (ofAddCircleProd hu hinj hhol).toContinuousMap =
      (⟨u, hu.contMDiff.continuous⟩ : C(AddCircle p × AddCircle q, X)).comp
        ⟨rectangularLatticeQuotientAddEquiv p q,
          continuous_rectangularLatticeQuotientAddEquiv p q⟩ :=
    ContinuousMap.ext fun x ↦ by
      rw [coe_toContinuousMap, toFun_ofAddCircleProd]
      -- Both sides are `u ([Re z], [Im z])` by the definition of composition.
      rfl
  rw [homologyClass_def, HomologicalOrientation.map_uliftIntIso_mapFundamentalClass, hcomp]
  -- The parametrizing surface of `ofAddCircleProd` is `ℂ ⧸ (pℤ + qiℤ)` with its own instances, so
  -- the computation of its fundamental class applies after unfolding the carrier.
  exact (ContinuousMap.singularHomologyMap_comp _ _ _).trans
    ((congrArg _
      (singularHomologyMap_rectangularLatticeQuotientAddEquiv_intFundamentalClass p q)).trans
        (map_neg _ _))

end EmbeddedPseudoholomorphicCurve

end TauCeti
