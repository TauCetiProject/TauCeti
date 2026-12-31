/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# The adjoint action as the differential of a continuous inner automorphism

For a Lie group `G` over any nontrivially normed field, conjugation by `g` is both the continuous
automorphism `TauCeti.ContinuousAut.conj g` and the smooth diffeomorphism
`TauCeti.Lie.conjDiffeomorph g`. The adjoint action `Ad g` is defined as the differential at `1` of
the latter, so it is also the differential of the former. This lets statements about the
differential of a continuous automorphism, such as its effect on Haar measure, be specialised to
`Ad g`.

## Main results

* `TauCeti.Lie.groupLieAlgebraMap_continuousAutConj`: the differential at `1` of
  `ContinuousAut.conj g` is `Ad g`.
-/

public section

namespace TauCeti.Lie

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I 1 G]

/-- The differential at `1` of conjugation by `g`, as a continuous automorphism, is the adjoint
action `Ad g`. -/
@[simp]
theorem groupLieAlgebraMap_continuousAutConj (g : G) :
    (ContinuousAut.conj g : G →* G).groupLieAlgebraMap I I =
      adjointContinuousLinearMap (I := I) g := by
  have hconj : ⇑(ContinuousAut.conj g) = conjDiffeomorph (I := I) (n := 1) g := by
    ext x
    simp [ContinuousAut.conj_apply]
  ext v
  rw [adjointContinuousLinearMap_apply, MonoidHom.groupLieAlgebraMap_apply]
  -- Both sides are values in the model space `E`, to which the tangent spaces unfold.
  exact congrArg (fun f : G → G ↦ (mfderiv I I f 1 : E →L[𝕜] E) v) hconj

end TauCeti.Lie
