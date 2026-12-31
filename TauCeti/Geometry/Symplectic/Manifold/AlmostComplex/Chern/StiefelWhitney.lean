/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.StiefelWhitney
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Topology.VectorBundle.Complex.StiefelWhitney

/-!
# The first Chern class of an almost complex manifold reduces to `w₂`

For an almost complex structure `J` of any regularity on a compact manifold `M`, the first Chern
class `c₁(TM, J) ∈ H²(M; ℤ)` reduces modulo two to the second Stiefel–Whitney class `w₂(TM)`
(`TauCeti.ContMDiffAlmostComplexStructure.`
`tangentStiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass`). This is
the case of the tangent bundle of
`TauCeti.Bundle.ContinuousComplexStructure.`
`stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass`; the metric
computing `w₂(TM)` need not be compatible with `J`.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Problem 14-B.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti.ContMDiffAlmostComplexStructure

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  (J : ContMDiffAlmostComplexStructure I n M)
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **`w₂(TM) = c₁(TM, J) mod 2`** for an almost complex structure `J` on a compact manifold `M`,
with `w₂(TM)` computed with any continuous Riemannian metric `g`. The type `G` is a model fibre of
the complex tangent bundle `(TM, J)`. -/
theorem tangentStiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type)) :
    tangentStiefelWhitneyClass g 2 =
      (TopCat.of M).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (firstChernClass G J.toContinuousComplexStructure.Fiber)) := by
  rw [tangentStiefelWhitneyClass_def]
  exact J.toContinuousComplexStructure
    |>.stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass G g

end TauCeti.ContMDiffAlmostComplexStructure
