/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# The free locus of a proper smooth action

Let a Lie group `G` act smoothly and properly on a manifold `M`. The free locus of the action is the
set `TauCeti.freeLocus G M` of points with trivial stabilizer. It is open
(`ProperSMul.isOpen_freeLocus`): near a point `x` with trivial stabilizer, every orbit contains a
point whose stabilizer is contained in that of `x`
(`ProperSMul.eventually_exists_stabilizer_smul_le`), so it is trivial.

For compact `G` the free locus is then an open submanifold `ProperSMul.freeLocusOpens` on which `G`
acts smoothly and freely. It is written as an invariant core
(`TopologicalSpace.Opens.invariantCore`), to inherit the smooth action
`TopologicalSpace.Opens.contMDiffSMul_invariantCore`.

## Main results

* `ProperSMul.isOpen_freeLocus`: the free locus of a proper smooth action is open.
* `ProperSMul.freeLocusOpens`: the free locus of a smooth action of a compact Lie group, as an
  invariant open submanifold.
* `ProperSMul.isCancelSMul_freeLocusOpens`: the action on it is free.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  § 3 (principal orbits).
* R. S. Palais, *On the existence of slices for actions of non-compact Lie groups*, Ann. of Math.
  (2) 73 (1961), 295–323.
-/

public section

open MulAction Set TopologicalSpace
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

include I I' in
/-- **The free locus of a proper action is open.** For a proper smooth action of a Lie group, the
points with trivial stabilizer form an open set. -/
theorem ProperSMul.isOpen_freeLocus :
    IsOpen (TauCeti.freeLocus G M : Set M) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  -- Nearby stabilizers are conjugate to subgroups of the trivial stabilizer of `x`.
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x] with y ⟨g, hg⟩
  exact ((TauCeti.freeLocus G M).smul_mem_iff' g).1 ((TauCeti.mem_freeLocus G M).2
    (le_bot_iff.1 (hg.trans_eq ((TauCeti.mem_freeLocus G M).1 hx))))

variable [CompactSpace G]

variable (G M) in
/-- The points of `M` with trivial stabilizer, as an open submanifold on which the compact Lie group
`G` acts. -/
abbrev ProperSMul.freeLocusOpens : Opens M :=
  (⟨TauCeti.freeLocus G M, ProperSMul.isOpen_freeLocus I I'⟩ : Opens M).invariantCore G

/-- The points of the open submanifold `ProperSMul.freeLocusOpens` are those of the free locus. -/
@[simp]
theorem ProperSMul.coe_freeLocusOpens :
    (ProperSMul.freeLocusOpens I G I' M : Set M) = TauCeti.freeLocus G M :=
  congrArg SetLike.coe
    (Opens.invariantCore_eq_self_iff.2 fun g _ hx ↦ (TauCeti.freeLocus G M).smul_mem g hx)

/-- A point lies in the open submanifold `ProperSMul.freeLocusOpens` exactly when its stabilizer is
trivial. -/
theorem ProperSMul.mem_freeLocusOpens {x : M} :
    x ∈ ProperSMul.freeLocusOpens I G I' M ↔ stabilizer G x = ⊥ := by
  rw [← SetLike.mem_coe, ProperSMul.coe_freeLocusOpens, SetLike.mem_coe, TauCeti.mem_freeLocus]

/-- The action on the free locus is free. -/
instance ProperSMul.isCancelSMul_freeLocusOpens :
    IsCancelSMul G (ProperSMul.freeLocusOpens I G I' M) :=
  isCancelSMul_iff_stabilizer_eq_bot.2 fun x ↦
    (TauCeti.MulAction.stabilizer_eq_of_injective Subtype.val Subtype.val_injective fun g ↦
      Opens.coe_smul_invariantCore _ g x).symm.trans
        ((ProperSMul.mem_freeLocusOpens I I').1 x.property)
