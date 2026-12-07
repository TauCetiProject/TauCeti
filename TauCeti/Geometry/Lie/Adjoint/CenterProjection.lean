/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.LinearAlgebra.Projection

/-!
# The projection onto the centre of the Lie algebra of a compact Lie group

Let `G` be a compact finite-dimensional real Lie group, possibly disconnected, with Lie algebra
`𝔤`, the tangent space at the identity. The centre `𝔷` of `𝔤` and the derived algebra `[𝔤, 𝔤]`
complement one another, `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`
(`TauCeti.Lie.isCompl_center_derivedSeries_one_groupLieAlgebra`). This file studies the projection

`p_𝔷 : 𝔤 → 𝔤`

onto `𝔷` along `[𝔤, 𝔤]` (`TauCeti.Lie.centerProjection`). It vanishes on brackets and its values
are central, so `p_𝔷 ⁅X, Y⁆ = 0` and `⁅X, p_𝔷 Y⁆ = 0`.

The adjoint action `Ad(g)` of every `g ∈ G` is a Lie algebra automorphism of `𝔤`, so it preserves
both the centre and the derived algebra, and hence commutes with the projection:

`p_𝔷 (Ad(g) X) = Ad(g) (p_𝔷 X)`

(`TauCeti.Lie.centerProjection_adjointContinuousLinearMap`). This holds for every element of `G`,
not only for the identity component. The projection is in general *not* invariant,
`p_𝔷 ∘ Ad(g) ≠ p_𝔷`: on the centre, `Ad(g)` acts through the component group `G ⧸ G⁰`
(`TauCeti.Lie.componentGroupCenterRepresentation`), and in the orthogonal group `O(2)` a reflection
acts on the one-dimensional Lie algebra `𝔰𝔬(2) = 𝔷` by `-1`. So `p_𝔷` is an equivariant map from
the adjoint representation to the representation of `G` on `𝔷`, which is what makes the central
part `p_𝔷 ∘ F_A` of the curvature of a connection a form with values in the flat bundle
`P ×_Ad 𝔷` associated with a principal bundle.

## Main definitions

* `TauCeti.Lie.centerProjection`: the projection `p_𝔷` of `𝔤` onto its centre along `[𝔤, 𝔤]`.

## Main results

* `TauCeti.Lie.isCompl_center_derivedSeries_one_groupLieAlgebra`: `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`.
* `TauCeti.Lie.centerProjection_apply_mem_center`, `TauCeti.Lie.centerProjection_apply_eq_self_iff`,
  `TauCeti.Lie.centerProjection_apply_eq_zero_iff`: the range of `p_𝔷` is `𝔷`, on which it is the
  identity, and its kernel is `[𝔤, 𝔤]`.
* `TauCeti.Lie.centerProjection_lie`, `TauCeti.Lie.lie_centerProjection`: `p_𝔷` kills brackets and
  its values are central.
* `TauCeti.Lie.centerProjection_adjointContinuousLinearMap`: `p_𝔷` commutes with the adjoint
  action of every element of `G`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 1–3, Springer, 1989, Chapter I, §6.4
  (reductive Lie algebras: `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1 (the central part of the curvature for a compact structure group).
-/

public section

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable (I G) in
/-- **The Lie algebra of a compact Lie group is the direct sum of its centre and its derived
algebra**, `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, read on the tangent space at the identity. -/
theorem isCompl_center_derivedSeries_one_groupLieAlgebra :
    IsCompl (center ℝ (GroupLieAlgebra I G)).toSubmodule
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :=
  LieSubmodule.isCompl_toSubmodule.mpr <|
    (LieEquiv.isCompl_center_derivedSeries_iff
      (leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint)).mp
      isCompl_center_derivedSeries_one_of_compactSpace

variable (I G) in
/-- The **projection `p_𝔷` onto the centre** of the Lie algebra `𝔤` of a compact Lie group, along
the derived algebra `[𝔤, 𝔤]`, as a continuous linear map. -/
def centerProjection : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  haveI : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap <|
    (center ℝ (GroupLieAlgebra I G)).toSubmodule.projection _
      (isCompl_center_derivedSeries_one_groupLieAlgebra I G)

/-- The projection onto the centre is Mathlib's projection along the derived algebra. -/
theorem centerProjection_apply (X : GroupLieAlgebra I G) :
    centerProjection I G X =
      (center ℝ (GroupLieAlgebra I G)).toSubmodule.projection _
        (isCompl_center_derivedSeries_one_groupLieAlgebra I G) X :=
  (rfl)

/-- The projection onto the centre takes central values. -/
theorem centerProjection_apply_mem_center (X : GroupLieAlgebra I G) :
    centerProjection I G X ∈ center ℝ (GroupLieAlgebra I G) :=
  Submodule.projection_apply_mem _ X

/-- The projection onto the centre fixes exactly the central elements. -/
@[simp]
theorem centerProjection_apply_eq_self_iff {X : GroupLieAlgebra I G} :
    centerProjection I G X = X ↔ X ∈ center ℝ (GroupLieAlgebra I G) :=
  Submodule.projection_eq_self_iff _ X

/-- The projection onto the centre vanishes exactly on the derived algebra. -/
@[simp]
theorem centerProjection_apply_eq_zero_iff {X : GroupLieAlgebra I G} :
    centerProjection I G X = 0 ↔ X ∈ derivedSeries ℝ (GroupLieAlgebra I G) 1 :=
  Submodule.projection_apply_eq_zero_iff _

/-- The projection onto the centre is idempotent. -/
@[simp]
theorem centerProjection_centerProjection (X : GroupLieAlgebra I G) :
    centerProjection I G (centerProjection I G X) = centerProjection I G X :=
  centerProjection_apply_eq_self_iff.2 (centerProjection_apply_mem_center X)

/-- **The projection onto the centre kills brackets**: `p_𝔷 ⁅X, Y⁆ = 0`. -/
@[simp]
theorem centerProjection_lie (X Y : GroupLieAlgebra I G) : centerProjection I G ⁅X, Y⁆ = 0 :=
  centerProjection_apply_eq_zero_iff.2 <| by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) (LieSubmodule.mem_top Y)

/-- **The values of the projection onto the centre are central**: `⁅X, p_𝔷 Y⁆ = 0`. -/
@[simp]
theorem lie_centerProjection (X Y : GroupLieAlgebra I G) : ⁅X, centerProjection I G Y⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ _ _ _).1 (centerProjection_apply_mem_center Y) X

/-- **The projection onto the centre commutes with the adjoint action** of every element of the
group, `p_𝔷 (Ad(g) X) = Ad(g) (p_𝔷 X)`: `Ad(g)` is a Lie algebra automorphism, so it preserves
both the centre and the derived algebra. No connectedness of `G` is needed. -/
theorem centerProjection_adjointContinuousLinearMap (g : G) (X : GroupLieAlgebra I G) :
    centerProjection I G (adjointContinuousLinearMap (I := I) g X) =
      adjointContinuousLinearMap (I := I) g (centerProjection I G X) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let e := tangentAd (I := I) g
  rw [centerProjection_apply, centerProjection_apply, ← tangentAd_apply, ← tangentAd_apply]
  refine Submodule.projection_map_apply_of_mem (R := ℝ) (S := ℝ) _ _ (AddMonoidHom.ofClass e)
    (fun Y hY ↦ ?_) (fun Y hY ↦ ?_) X
  · -- `Ad(g)` maps the centre onto the centre.
    rw [LieSubmodule.mem_toSubmodule, ← e.map_center]
    exact LieIdeal.mem_map hY
  · -- `Ad(g)` maps the derived algebra onto the derived algebra.
    rw [LieSubmodule.mem_toSubmodule, ← LieIdeal.derivedSeries_map_eq 1 e.surjective]
    exact LieIdeal.mem_map hY

end TauCeti.Lie
