/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.PartialDiffeomorph
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

/-!
# Naturality of the first Chern class of an almost complex manifold

The first Chern class `c₁(TM, J) ∈ H²(M; ℤ)` of an almost complex manifold `(M, J)` is that of its
tangent bundle, made a complex vector bundle by `J`. A `C^k` local diffeomorphism `ψ : M → N`,
`k ≥ 1`, which is pseudoholomorphic from `J` to `K` pulls it back:
`c₁(TM, J) = ψ^* c₁(TN, K)`. Its differentials are complex-linear isomorphisms of the complex
tangent bundles, continuous on total spaces
(`TauCeti.IsPseudoholomorphic.exists_continuous_fiberwise_continuousLinearEquiv`), so this is the
naturality of the first Chern class under complex-linear bundle maps
(`TauCeti.firstChernClass_eq_singularCohomologyMap_of_fiberwise`).

## Main results

* `TauCeti.IsPseudoholomorphic.firstChernClass_eq_singularCohomologyMap_of_isLocalDiffeomorph`:
  `c₁(TM, J) = ψ^* c₁(TN, K)` for a pseudoholomorphic local diffeomorphism `ψ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS (2012),
  Section 2.1 and Appendix C.1.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

variable {E H M E' H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
  {J : TauCeti.SmoothAlmostComplexStructure I M} {K : TauCeti.SmoothAlmostComplexStructure I' N}

namespace TauCeti.IsPseudoholomorphic

/-- **The first Chern class of an almost complex manifold is natural** under pseudoholomorphic
local diffeomorphisms: for a `C^k` local diffeomorphism `ψ : M → N`, `k ≥ 1`, pseudoholomorphic
from `J` to `K`, `c₁(TM, J) = ψ^* c₁(TN, K)`, for any complex model fibres and any smoothness
levels at which `J` and `K` are regarded. -/
theorem firstChernClass_eq_singularCohomologyMap_of_isLocalDiffeomorph {ψ : C(M, N)}
    (hψ : IsPseudoholomorphic J K ψ) {k : WithTop ℕ∞} (hψl : IsLocalDiffeomorph I I' k ψ)
    (hk : 1 ≤ k) (n m : ℕ∞) :
    firstChernClass G (J.toContMDiff n).toContinuousComplexStructure.Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ψ) 2
        (firstChernClass G' (K.toContMDiff m).toContinuousComplexStructure.Fiber) := by
  obtain ⟨Φ, -, hΦ⟩ :=
    hψ.exists_continuous_fiberwise_continuousLinearEquiv (G := G) (G' := G') hψl hk n m
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise hΦ

end TauCeti.IsPseudoholomorphic
