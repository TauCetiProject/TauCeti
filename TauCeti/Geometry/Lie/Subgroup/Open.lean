/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Open subgroups of Lie groups are Lie groups

An open subgroup `U` of a Lie group `G`, for instance the identity component of a real Lie group,
is a Lie group for the restrictions of the charts of `G`. These are the charts of `U` as an open
subset of `G` (`TopologicalSpace.Opens.instChartedSpace`).

## Main results

* `OpenSubgroup.instChartedSpace`, `OpenSubgroup.instLieGroup`: the Lie group structure.
* `OpenSubgroup.contMDiff_subtypeVal`: the inclusion into `G` is smooth.
* `OpenSubgroup.contMDiffAt_subtypeVal_comp_iff`, `OpenSubgroup.contMDiff_subtypeVal_comp_iff`: a
  map into an open subgroup is smooth if and only if it is smooth as a map into `G`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013), Lemma 7.12.
-/

public section

open scoped ContDiff Manifold

namespace OpenSubgroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] (U : OpenSubgroup G) {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- An open subgroup carries the restrictions of the charts of the group: its charts are those of
the open subset `U.toOpens`. -/
@[to_additive /-- An open additive subgroup carries the restrictions of the charts of the group:
its charts are those of the open subset `U.toOpens`. -/]
noncomputable instance instChartedSpace : ChartedSpace H U :=
  inferInstanceAs (ChartedSpace H U.toOpens)

/-- The inclusion of an open subgroup is smooth. -/
@[to_additive /-- The inclusion of an open additive subgroup is smooth. -/]
theorem contMDiff_subtypeVal : ContMDiff I I n ((↑) : U → G) :=
  -- The charts of `U` are by definition those of the open subset `U.toOpens`.
  _root_.contMDiff_subtypeVal (U := U.toOpens)

/-- A map into an open subgroup is `C^n` at a point if and only if its composite with the inclusion
into the group is. -/
@[to_additive (attr := simp) /-- A map into an open additive subgroup is `C^n` at a point if and
only if its composite with the inclusion into the group is. -/]
theorem contMDiffAt_subtypeVal_comp_iff {f : M → U} {x : M} :
    ContMDiffAt J I n (Subtype.val ∘ f) x ↔ ContMDiffAt J I n f x :=
  -- The charts of `U` are by definition those of the open subset `U.toOpens`.
  TauCeti.ContMDiffAt.subtypeVal_comp_iff U.toOpens f x

/-- A map into an open subgroup is `C^n` if and only if its composite with the inclusion into the
group is. -/
@[to_additive (attr := simp) /-- A map into an open additive subgroup is `C^n` if and only if its
composite with the inclusion into the group is. -/]
theorem contMDiff_subtypeVal_comp_iff {f : M → U} :
    ContMDiff J I n (Subtype.val ∘ f) ↔ ContMDiff J I n f :=
  forall_congr' fun _ ↦ U.contMDiffAt_subtypeVal_comp_iff

/-- An open subgroup of a `C^n` Lie group is a `C^n` Lie group. -/
@[to_additive /-- An open additive subgroup of a `C^n` additive Lie group is a `C^n` additive Lie
group. -/]
instance instLieGroup [LieGroup I n G] : LieGroup I n U where
  toIsManifold := inferInstanceAs (IsManifold I n U.toOpens)
  contMDiff_mul := U.contMDiff_subtypeVal_comp_iff.1 <|
    (U.contMDiff_subtypeVal.comp contMDiff_fst).mul (U.contMDiff_subtypeVal.comp contMDiff_snd)
  contMDiff_inv := U.contMDiff_subtypeVal_comp_iff.1 U.contMDiff_subtypeVal.inv

end OpenSubgroup
