/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.AffineBase
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense

/-!
# Geometric integrality of the two-chart model

The regular proper model of a formally smooth function field with exact constants is
geometrically integral. Formal smoothness gives smoothness at the generic point and hence
geometric reducedness of the model; exact constants then give geometric integrality. This
criterion applies over imperfect fields even when the model is not smooth everywhere.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}

/-- The regular proper model of a formally smooth function field with exact constants is
geometrically integral over its constant field. -/
theorem geometricallyIntegral_of_formallySmooth [Algebra.FormallySmooth k F]
    (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) :
    GeometricallyIntegral (twoChartModel hF hx ↘ Spec (.of k)) := by
  have : LocallyOfFinitePresentation (twoChartModel hF hx ↘ Spec (.of k)) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : Algebra.FormallySmooth k (twoChartModel hF hx).functionField :=
    .of_equiv (functionFieldEquiv hxt).symm
  have : GeometricallyReduced (twoChartModel hF hx ↘ Spec (.of k)) :=
    Scheme.Hom.geometricallyReduced_of_genericPoint_mem_smoothLocus _
      Scheme.genericPoint_mem_smoothLocus_of_formallySmooth_functionField
  exact (twoChartModel hF hx).geometricallyIntegral_of_isIntegrallyClosedIn_functionField
    (isIntegrallyClosedIn_functionField hxt hk)

end TauCeti.AlgebraicGeometry.twoChartModel
