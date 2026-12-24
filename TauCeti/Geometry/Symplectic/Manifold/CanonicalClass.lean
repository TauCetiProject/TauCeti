/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

/-!
# The canonical class of a closed almost complex four-manifold

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`. The first
Chern class of its canonical line, the dual of the complex determinant line of `(TX, J)`, is
`-c₁(TX, J) ∈ H²(X; ℤ)`. This file defines the **canonical class** `κ ∈ H₂(X; ℤ)` as its Poincaré
dual (`TauCeti.SmoothAlmostComplexStructure.canonicalClass`), so that it can be paired in the
intersection form with the classes of embedded curves: `κ · y = -⟨c₁(TX, J), y⟩`
(`TauCeti.SmoothAlmostComplexStructure.intersectionForm_canonicalClass_left`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- The **canonical class** `κ ∈ H₂(X; ℤ)` of a closed almost complex four-manifold `(X, J)`: the
Poincaré dual of `-c₁(TX, J)`, for the orientation of `X` by `J`. The type `G'` is a model fibre of
the complex vector bundle `(TX, J)`. -/
def canonicalClass : secondHomology X :=
  -((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
    ((TopCat.of X).uliftIntegralCohomologyEquiv 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber))

theorem canonicalClass_def :
    J.canonicalClass G' hE =
      -((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)) :=
  (rfl)

/-- **Intersection numbers with the canonical class**: `κ · y = -⟨c₁(TX, J), y⟩` for every class
`y ∈ H₂(X; ℤ)` of a closed four-manifold oriented by its almost complex structure `J`. -/
theorem intersectionForm_canonicalClass_left (y : secondHomology X) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        (J.canonicalClass G' hE) y =
      -(((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom y).down := by
  let := AddCommGroup.toIntModule (secondHomology X)
  rw [canonicalClass_def, LinearMap.map_neg₂,
    HomologicalOrientation.intersectionForm_secondPoincareDualEquiv_left]
  exact congrArg Neg.neg (TopCat.singularKronecker_uliftIntegralCohomologyEquiv _ 2 _ y)

end TauCeti.SmoothAlmostComplexStructure
