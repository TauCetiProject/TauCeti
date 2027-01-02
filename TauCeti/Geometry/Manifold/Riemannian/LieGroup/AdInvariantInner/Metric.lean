/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantInner
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

/-!
# The bi-invariant metric of an invariant inner product

An `Ad`-invariant inner product `B` on the Lie algebra of a finite-dimensional Lie group `G`
(`TauCeti.AdInvariantInner`) extends to a smooth Riemannian metric on `G` that all left and right
translations preserve. The group need not be connected or compact.

The metric `TauCeti.AdInvariantInner.metric` is an abbreviation for the left-invariant metric
`TauCeti.leftInvariantMetric` of the form of `B`, so the lemmas about the latter apply to it: its
value at the identity is `B` (`TauCeti.leftInvariantMetric_inner_one`), left-invariant fields have
the constant inner products `B X Y` (`TauCeti.leftInvariantMetric_inner_mulInvariantVectorField`),
left translations are isometries (`TauCeti.leftInvariantMetric_inner_mfderiv_mul_left`), and so are
right translations, by the invariance of `B` (`TauCeti.leftInvariantMetric_inner_mfderiv_mul_right`
with `TauCeti.AdInvariantInner.ad_invariant`).

## Main definitions

* `TauCeti.AdInvariantInner.metric`: the bi-invariant Riemannian metric of `B`.

## References

* J. Milnor, *Curvatures of left invariant metrics on Lie groups*, Advances in Math. 21 (1976),
  293–329.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.AdInvariantInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (B : AdInvariantInner I G)

/-- The **bi-invariant Riemannian metric** of an `Ad`-invariant inner product `B` on the Lie
algebra: the left-invariant metric that is `B` at the identity. -/
abbrev metric : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) :=
  leftInvariantMetric (m := ∞) (n := ∞) (by simp) B.form B.symm B.pos

end TauCeti.AdInvariantInner
