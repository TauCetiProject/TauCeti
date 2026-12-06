/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action.ActionCategory
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action

/-!
# Smooth actions of Lie action groupoids along equivariant maps

Let a Lie group `G` act smoothly on manifolds `Y` and `Z`, and let `μ : Z →[G] Y` be a smooth
equivariant map. The Lie action groupoid `G ⋉ Y` (with the product atlas of labels and sources of
`TauCeti.ActionGroupoid`) acts on `Z` along `μ`: the arrow with label `g` and source `μ z` sends
`z` to `g • z` (`TauCeti.GroupoidAction.instActionCategory`). This file shows that the action is
smooth (`TauCeti.ActionGroupoid.isLieGroupoidAction_toActionCategory`): on the action domain
`{(a, z) | s(a) = μ z}` the action map is the restriction of the smooth map
`(a, z) ↦ label(a) • z` on `Γ × Z`.

For the coadjoint action on the dual `𝔤*` of the Lie algebra, `G ⋉ 𝔤*` is the cotangent groupoid
`T*G ⇉ 𝔤*`, and this is the smooth action of `T*G` along an equivariant moment map.

## Main results

* `TauCeti.ActionGroupoid.isLieGroupoidAction_toActionCategory`: `G ⋉ Y` acts smoothly on `Z`
  along a smooth equivariant map `μ : Z →[G] Y`.

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40.
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti.ActionGroupoid

variable {E H F K EZ HZ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ] [TopologicalSpace HZ]
  {J : ModelWithCorners ℝ F K} {I : ModelWithCorners ℝ E H} {IZ : ModelWithCorners ℝ EZ HZ}
  [J.Boundaryless] [I.Boundaryless] [IZ.Boundaryless]
  {G Y Z : Type*} [Group G] [MulAction G Y] [MulAction G Z]
  [TopologicalSpace G] [ChartedSpace K G] [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace Z] [ChartedSpace HZ Z]
  [LieGroup J ∞ G] [IsManifold I ∞ Y] [IsManifold IZ ∞ Z]
  [ContMDiffSMul J I ∞ G Y] [ContMDiffSMul J IZ ∞ G Z]
  [T2Space Y] [SecondCountableTopology G] [SecondCountableTopology Y]

/-- **A Lie action groupoid acts smoothly along a smooth equivariant map.** For a smooth
equivariant map `μ : Z →[G] Y` between smooth `G`-manifolds, the action of `G ⋉ Y` on `Z` along
`μ`, by `(g, μ z) · z = g • z`, is smooth. -/
theorem isLieGroupoidAction_toActionCategory {μ : Z →[G] Y} (hμ : ContMDiff IZ I ∞ μ) :
    IsLieGroupoidAction I (J.prod I) IZ μ.toActionCategory :=
  isLieGroupoidAction_of_eq I (J.prod I) ((contMDiff_objects_iff I ∞).2 (by simpa using hμ))
    (Φ := fun q ↦ q.1.hom.hom • q.2)
    (((contMDiff_productLabel J I ∞ G Y).comp contMDiff_fst).smul contMDiff_snd)
    fun q ↦ GroupoidAction.act_actionCategory μ q.val.1 q.val.2 q.property

end TauCeti.ActionGroupoid
