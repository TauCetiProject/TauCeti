/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.ComplexStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Basic

/-!
# The exact sequence `0 → T_u → u*TN → N_u → 0`

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`. Its generalized tangent bundle
`(T_u, J)` and its generalized normal bundle `(N_u, J_N)` are the ends of a short exact sequence of
complex vector bundles

`0 → T_u → u^*(TN, J) → N_u → 0`,

whose maps are the inclusion `TauCeti.generalizedTangentInclusion`, injective by
`TauCeti.generalizedTangentInclusion_injective`, and the projection
`TauCeti.generalizedNormalProjection`, surjective by
`TauCeti.generalizedNormalProjection_surjective`.
This file proves exactness in the middle, in every fibre, also at the critical points of `u`.

## Main results

* `TauCeti.generalizedNormalProjection_generalizedTangentInclusion`: the composite is zero.
* `TauCeti.exact_generalizedTangentInclusion_generalizedNormalProjection`: the kernel of the
  projection is the image of the inclusion.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3.
-/

public section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- **Exactness of `T_u → u*TN → N_u`.** In every fibre, a vector of `u^*(TN, J)` projects to zero
in the generalized normal bundle exactly when it is in the image of the generalized tangent
bundle. -/
theorem exact_generalizedTangentInclusion_generalizedNormalProjection (x : S) :
    Function.Exact (generalizedTangentInclusion hJu hne x)
      (generalizedNormalProjection hJu hne x) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  intro w
  rw [mem_range_generalizedTangentInclusion,
    ← ((generalizedNormalComplexStructure hJu hne).fiberEquiv x).map_eq_zero_iff,
    fiberEquiv_generalizedNormalProjection]
  exact Submodule.Quotient.mk_eq_zero _

/-- The projection `u^*(TN, J) → (N_u, J_N)` vanishes on the generalized tangent bundle. -/
@[simp]
theorem generalizedNormalProjection_generalizedTangentInclusion (x : S)
    (v : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      (generalizedTangentComplexStructure hJu hne).Fiber x) :
    generalizedNormalProjection hJu hne x (generalizedTangentInclusion hJu hne x v) = 0 :=
  (exact_generalizedTangentInclusion_generalizedNormalProjection hJu hne x).apply_apply_eq_zero v

end TauCeti
