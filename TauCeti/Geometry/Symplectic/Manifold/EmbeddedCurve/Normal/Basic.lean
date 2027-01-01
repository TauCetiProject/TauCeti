/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area

/-!
# The complex normal bundle of an embedded pseudoholomorphic curve

The tangent planes of an embedded pseudoholomorphic curve `C` in an almost complex manifold
`(X, J)` are invariant under `J`
(`TauCeti.EmbeddedPseudoholomorphicCurve.mapsTo_tangentRange_toSmoothEmbedding`). This is the
hypothesis under which the normal bundle of the smooth embedding of `C` inherits a complex structure
`J_N` (`TauCeti.SmoothEmbedding.normalComplexStructure`), making it a complex line bundle when `X`
has dimension four.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.mapsTo_tangentRange_toSmoothEmbedding`: the tangent
  planes of an embedded pseudoholomorphic curve are `J`-invariant.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti.EmbeddedPseudoholomorphicCurve

/-- The tangent planes of an embedded pseudoholomorphic curve are invariant under `J`, so its
normal bundle inherits a complex structure
(`TauCeti.SmoothEmbedding.normalComplexStructure`). -/
theorem mapsTo_tangentRange_toSmoothEmbedding {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
    {J : SmoothAlmostComplexStructure I X} (C : EmbeddedPseudoholomorphicCurve J)
    (hn : (∞ : ℕ∞ω) ≠ 0) (x : C.carrier) :
    MapsTo (J (C.toSmoothEmbedding x)) (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn) :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier := IsManifold.restrictScalars ℝ C.isManifold
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
    (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)

end TauCeti.EmbeddedPseudoholomorphicCurve
