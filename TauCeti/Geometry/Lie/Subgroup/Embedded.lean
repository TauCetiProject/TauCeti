/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Atlas
public import TauCeti.Geometry.Lie.Subgroup.Immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Embedded Lie subgroups and the closed-subgroup theorem

A subgroup `K` of a Lie group `G` is an *embedded Lie subgroup* when it carries a smooth structure,
for its subspace topology, making it a Lie group whose inclusion into `G` is smooth and an
immersion.  `TauCeti.Lie.EmbeddedLieSubgroupData` is that structure together with a choice of model
vector space, and `TauCeti.Lie.IsEmbeddedLieSubgroup` is its existential form.  Because the
underlying topological space of `K` is the subspace topology of `G`, the inclusion is automatically
a topological embedding, which is what distinguishes an embedded from a merely immersed subgroup;
the remaining content is the smooth structure and the splitting of the differential.

The main theorem of this file is **Cartan's closed-subgroup theorem**: a closed subgroup of a
finite-dimensional real Lie group is an embedded Lie subgroup, with model vector space its Lie
algebra `TauCeti.Lie.lieSubalgebraOfSubgroup`.  It is what makes a group cut out of a Lie group by
closed conditions -- a matrix group, a maximal torus, the kernel or centralizer of a continuous
homomorphism -- a Lie group in its own right.  Conversely an embedded Lie subgroup is closed, since
it is locally compact in its subspace topology, so the embedded Lie subgroups are exactly the closed
subgroups.

The model space being the Lie algebra pins the dimension of `K`.  The differential at `1` of the
inclusion, from the Lie algebra of `K` *as a Lie group* to that of `G`, is injective
(`TauCeti.Lie.EmbeddedLieSubgroupData.injective_groupLieAlgebraMap_subtype`).  Its image is
`lieSubalgebraOfSubgroup K`, read in the tangent space at `1`, for every finite-dimensional model
of `K` (`TauCeti.Lie.EmbeddedLieSubgroupData.range_groupLieAlgebraMap_subtype`, proved in
`TauCeti.Geometry.Lie.Subgroup.Differential` from
`TauCeti.Lie.EmbeddedLieSubgroupData.range_lieMapSubtypeVal_eq`).

## Main definitions and results

* `TauCeti.Lie.EmbeddedLieSubgroupData`: a smooth structure exhibiting a subgroup as an embedded
  Lie subgroup, with a named model vector space.
* `TauCeti.Lie.EmbeddedLieSubgroupData.injective_mfderiv_subtypeVal`: the immersion half of being
  an embedded submanifold, read off from the data.  The topological-embedding half is
  `Topology.IsEmbedding.subtypeVal`, since `K` carries the subspace topology.
* `TauCeti.Lie.EmbeddedLieSubgroupData.injective_groupLieAlgebraMap_subtype`: the differential
  at `1` of the inclusion is injective on tangent Lie algebras;
  `TauCeti.Lie.EmbeddedLieSubgroupData.hasLeftInverse_groupLieAlgebraMap_subtype`: it even has a
  continuous left inverse.
* `TauCeti.Lie.EmbeddedLieSubgroupData.isSmoothEmbedding_subtypeVal`: the smooth embedding of
  a subgroup with a finite-dimensional boundaryless ambient model.
* `TauCeti.Lie.EmbeddedLieSubgroupData.isImmersion_codRestrict`: an immersion into the ambient
  group with values in an embedded Lie subgroup is an immersion into the subgroup.
* `TauCeti.Lie.EmbeddedLieSubgroupData.contMDiffSMul`: an embedded Lie subgroup acts smoothly on
  every manifold on which the ambient group acts smoothly, such as the ambient group itself, and
  `TauCeti.Lie.EmbeddedLieSubgroupData.injective_mfderiv_mul_left_subtypeVal`: the differential of
  `k ↦ g k` is injective.
* `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`: selected data for a closed subgroup.
* `TauCeti.Lie.IsEmbeddedLieSubgroup`: a subgroup admits such data, with
  `TauCeti.Lie.isEmbeddedLieSubgroup_iff` its characterization.
* `TauCeti.Lie.EmbeddedLieSubgroupData.isEmbeddedLieSubgroup`: data for a model space in the
  universe of `G` exhibits `K` as an embedded Lie subgroup.
* `TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed`:
  **the closed-subgroup theorem with its model space**, the data for a closed subgroup with model
  space its Lie algebra.
* `TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed`: **the closed-subgroup (Cartan) theorem**.
* `TauCeti.Lie.EmbeddedLieSubgroupData.isClosed`, `TauCeti.Lie.IsEmbeddedLieSubgroup.isClosed`:
  conversely, an embedded Lie subgroup is closed.
* `TauCeti.Lie.isEmbeddedLieSubgroup_iff_isClosed`: the embedded Lie subgroups of a
  finite-dimensional real Lie group are exactly its closed subgroups.
* `TauCeti.Lie.discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot`: a closed subgroup is discrete
  exactly when its Lie algebra is trivial.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition (2013), Theorem 20.12.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups* (2012), Section 9.1.
-/

public section

noncomputable section

universe u v w

open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Embedded-Lie-subgroup data** for a subgroup `K` of a charted group `G`, with model vector
space `E'`: a smooth structure on `K`, for its subspace topology and with the boundaryless model
`𝓘(ℝ, E')`, making `K` a Lie group whose inclusion into `G` is smooth and has a split differential
everywhere.

The inclusion is a topological embedding for free, since `K` carries the subspace topology; the
split differential is the smooth half of being an embedded submanifold. -/
structure EmbeddedLieSubgroupData {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (K : Subgroup G) (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E'] where
  /-- the charts of `K`, with model space `E'` -/
  [chartedSpace : ChartedSpace E' K]
  /-- the charts are smoothly compatible and the inherited group operations are smooth -/
  [lieGroup : LieGroup 𝓘(ℝ, E') ∞ K]
  /-- the inclusion into the ambient group is smooth -/
  contMDiff_subtypeVal : ContMDiff 𝓘(ℝ, E') I ∞ (fun x : K ↦ (x : G))
  /-- the differential of the inclusion has a continuous left inverse at every point -/
  isDiffImmersionAt_subtypeVal :
    ∀ k : K, IsDiffImmersionAt 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) k

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G]

namespace EmbeddedLieSubgroupData

variable {K : Subgroup G} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The differential of the inclusion of an embedded Lie subgroup is injective at every point,
which is the usual phrasing of the immersion half of being an embedded submanifold. -/
theorem injective_mfderiv_subtypeVal (d : EmbeddedLieSubgroupData I K E') (k : K) :
    let _ : ChartedSpace E' K := d.chartedSpace
    Function.Injective (mfderiv 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) k) := by
  dsimp only
  let _ : ChartedSpace E' K := d.chartedSpace
  exact (d.isDiffImmersionAt_subtypeVal k).mfderiv_injective

/-- The differential at `1` of the inclusion of an embedded Lie subgroup, as a map of tangent Lie
algebras `Lie(K) → Lie(G)`, is injective. -/
theorem injective_groupLieAlgebraMap_subtype (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    Function.Injective (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  intro _ a b hab
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply] at hab
  exact d.injective_mfderiv_subtypeVal 1 hab

/-- The differential at `1` of the inclusion of an embedded Lie subgroup, as a map of tangent Lie
algebras `Lie(K) → Lie(G)`, has a continuous left inverse: it is the differential of an
immersion. -/
theorem hasLeftInverse_groupLieAlgebraMap_subtype (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).HasLeftInverse := by
  let _ : ChartedSpace E' K := d.chartedSpace
  -- Both sides are maps `E' →L[ℝ] E` of model spaces: the tangent Lie algebras and the tangent
  -- spaces at `1` are the model spaces by definition.
  have hD : (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I : E' →L[ℝ] E) =
      mfderiv 𝓘(ℝ, E') I (fun k : K ↦ (k : G)) 1 :=
    ContinuousLinearMap.ext fun κ ↦ K.subtype.groupLieAlgebraMap_apply 𝓘(ℝ, E') κ
  exact (isDiffImmersionAt_iff.1 (d.isDiffImmersionAt_subtypeVal 1)).congr hD

/-- **The model space of an embedded Lie subgroup is finite-dimensional** when that of the ambient
group is: the differential of the inclusion at `1` embeds it linearly in `E`. -/
theorem finiteDimensional [FiniteDimensional ℝ E] (d : EmbeddedLieSubgroupData I K E') :
    FiniteDimensional ℝ E' :=
  let _ := d.chartedSpace
  Module.Finite.of_injective
    (mfderiv 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) 1 : E' →L[ℝ] E).toLinearMap
    (d.injective_mfderiv_subtypeVal 1)

/-- The inclusion of an embedded Lie subgroup is a smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    [I.Boundaryless] (d : EmbeddedLieSubgroupData I K E') :
    let _ := d.chartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E') I ∞ (fun k : K ↦ (k : G)) := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  exact ⟨d.contMDiff_subtypeVal.isImmersion_of_injective_mfderiv (by simp)
    d.injective_mfderiv_subtypeVal, Topology.IsEmbedding.subtypeVal⟩

/-- An immersion into the ambient group with values in an embedded Lie subgroup is an immersion
into the subgroup. -/
theorem isImmersion_codRestrict [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [I.Boundaryless] (d : EmbeddedLieSubgroupData I K E')
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] {f : M → G} (himm : Manifold.IsImmersion IM I ∞ f)
    (hf : ∀ x, f x ∈ K) :
    let _ := d.chartedSpace
    Manifold.IsImmersion IM 𝓘(ℝ, E') ∞ (fun x ↦ (⟨f x, hf x⟩ : K)) := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  exact d.isSmoothEmbedding_subtypeVal.isImmersion_of_isImmersion_comp (by simp) himm

/-- An embedded Lie subgroup acts smoothly on every manifold on which the ambient group acts
smoothly, for instance on the ambient group itself by left multiplication. -/
theorem contMDiffSMul {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H'' M] [MulAction G M]
    [ContMDiffSMul I I'' ∞ G M] (d : EmbeddedLieSubgroupData I K E') :
    let _ := d.chartedSpace
    ContMDiffSMul 𝓘(ℝ, E') I'' ∞ K M := by
  let _ := d.chartedSpace
  exact MulAction.contMDiffSMul_compHom (f := K.subtype) d.contMDiff_subtypeVal

/-- On an embedded Lie subgroup, the map `k ↦ g k` into the ambient group is
differentiable. -/
theorem mdifferentiableAt_mul_left_subtypeVal [ContMDiffMul I ∞ G]
    (d : EmbeddedLieSubgroupData I K E') (g : G) (k : K) :
    let _ := d.chartedSpace
    MDifferentiableAt 𝓘(ℝ, E') I (fun x : K ↦ g * x) k := by
  let _ := d.chartedSpace
  exact ((contMDiff_mul_left (I := I) (n := ∞)).comp d.contMDiff_subtypeVal k).mdifferentiableAt
    (by simp)

/-- On an embedded Lie subgroup, the differential of `k ↦ g k` is injective: left translation by
`g⁻¹` turns it into the differential of the inclusion. -/
theorem injective_mfderiv_mul_left_subtypeVal [ContMDiffMul I ∞ G]
    (d : EmbeddedLieSubgroupData I K E') (g : G) (k : K) :
    let _ := d.chartedSpace
    Function.Injective (mfderiv 𝓘(ℝ, E') I (fun x : K ↦ g * x) k) := by
  intro _ v w hvw
  apply d.injective_mfderiv_subtypeVal k
  -- The inclusion is left translation by `g⁻¹` after `x ↦ g x`.
  have hcomp : (fun x : K ↦ (x : G)) = (g⁻¹ * ·) ∘ fun x : K ↦ g * x :=
    funext fun x ↦ by simp
  have hder (u) : mfderiv 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) k u =
      mfderiv I I (g⁻¹ * ·) (g * (k : G)) (mfderiv 𝓘(ℝ, E') I (fun x : K ↦ g * x) k u) := by
    rw [hcomp]
    exact mfderiv_comp_apply k mdifferentiableAt_mul_left
      (d.mdifferentiableAt_mul_left_subtypeVal g k) u
  rw [hder, hder, hvw]

/-- **An embedded Lie subgroup is closed.** The differential of the inclusion at `1` is injective,
so the model space of `K` is finite-dimensional and `K` is locally compact in its subspace
topology; a locally compact subgroup of a `T0` topological group is closed
(`Subgroup.isClosed_of_weaklyLocallyCompactSpace`). -/
theorem isClosed [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    (d : EmbeddedLieSubgroupData I K E') : IsClosed (K : Set G) := by
  let _ := d.chartedSpace
  have := I.t1Space G
  have := d.finiteDimensional
  have : LocallyCompactSpace K := ChartedSpace.locallyCompactSpace E' K
  exact Subgroup.isClosed_of_weaklyLocallyCompactSpace K

end EmbeddedLieSubgroupData

/-- **`K` is an embedded Lie subgroup**: it carries `TauCeti.Lie.EmbeddedLieSubgroupData` for some
model vector space.

The model space is quantified over the universe of `G`, which is where the Lie algebra of `G`
lives, exactly as Mathlib's `Manifold.IsImmersionAt` pins the universe of its complement. -/
def IsEmbeddedLieSubgroup (K : Subgroup G) : Prop :=
  ∃ (E' : Type w) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E'),
    Nonempty (EmbeddedLieSubgroupData I K E')

/-- **Characterization of `TauCeti.Lie.IsEmbeddedLieSubgroup`**: `K` is an embedded Lie subgroup
exactly when it carries embedded-Lie-subgroup data for some model vector space in the universe of
`G`.  This is the elimination rule matching the introduction rule
`TauCeti.Lie.EmbeddedLieSubgroupData.isEmbeddedLieSubgroup`. -/
theorem isEmbeddedLieSubgroup_iff {K : Subgroup G} :
    IsEmbeddedLieSubgroup (I := I) K ↔
      ∃ (E' : Type w) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E'),
        Nonempty (EmbeddedLieSubgroupData I K E') :=
  Iff.rfl

/-- Embedded-Lie-subgroup data with a model space in the universe of `G` exhibits `K` as an
embedded Lie subgroup. -/
theorem EmbeddedLieSubgroupData.isEmbeddedLieSubgroup {K : Subgroup G} {E' : Type w}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (d : EmbeddedLieSubgroupData I K E') :
    IsEmbeddedLieSubgroup (I := I) K :=
  ⟨E', inferInstance, inferInstance, ⟨d⟩⟩

/-- **An embedded Lie subgroup is closed**; see `TauCeti.Lie.EmbeddedLieSubgroupData.isClosed`. -/
theorem IsEmbeddedLieSubgroup.isClosed [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    {K : Subgroup G} (hK : IsEmbeddedLieSubgroup (I := I) K) : IsClosed (K : Set G) := by
  obtain ⟨_, _, _, ⟨d⟩⟩ := hK
  exact d.isClosed

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- **The closed-subgroup theorem, with its model space.** A closed subgroup of a
finite-dimensional real Lie group carries embedded-Lie-subgroup data whose model vector space is
the Lie algebra `TauCeti.Lie.lieSubalgebraOfSubgroup` of the subgroup. -/
theorem nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Nonempty (EmbeddedLieSubgroupData I K (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  obtain ⟨q, Φ, _, h1, hslice, hΦ, hΦsymm⟩ :=
    exists_isSliceChart_of_isClosed_subgroup (I := I) hK
  let _ : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  exact ⟨{ chartedSpace := Subgroup.chartedSpaceOfIsSliceChart K Φ hslice h1
           lieGroup := Subgroup.lieGroup_chartedSpaceOfIsSliceChart K Φ hslice h1 hΦ hΦsymm
           contMDiff_subtypeVal :=
             Subgroup.contMDiff_subtypeVal_chartedSpaceOfIsSliceChart K Φ hslice h1 hΦsymm
           isDiffImmersionAt_subtypeVal := fun k ↦
             Subgroup.isDiffImmersionAt_subtypeVal_chartedSpaceOfIsSliceChart K Φ hslice h1 hΦ
               hΦsymm (by simp) k }⟩

/-- The embedded Lie-subgroup structure selected for a closed subgroup, with its Lie algebra
as model space. -/
def EmbeddedLieSubgroupData.ofIsClosed [T2Space G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    EmbeddedLieSubgroupData I K (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  Classical.choice
    (nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hK)

/-- **The closed-subgroup (Cartan) theorem.** A closed subgroup of a finite-dimensional real Lie
group is an embedded Lie subgroup: it is a Lie group for its subspace topology, and its inclusion
is smooth with everywhere split differential. -/
theorem isEmbeddedLieSubgroup_of_isClosed {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    IsEmbeddedLieSubgroup (I := I) K := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨d⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hK
  exact d.isEmbeddedLieSubgroup

/-- **The embedded Lie subgroups are the closed subgroups.** A subgroup of a finite-dimensional
real Lie group is an embedded Lie subgroup exactly when it is closed: one direction is Cartan's
closed-subgroup theorem `TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed`, the other
`TauCeti.Lie.IsEmbeddedLieSubgroup.isClosed`. -/
theorem isEmbeddedLieSubgroup_iff_isClosed {K : Subgroup G} :
    IsEmbeddedLieSubgroup (I := I) K ↔ IsClosed (K : Set G) :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ⟨IsEmbeddedLieSubgroup.isClosed, isEmbeddedLieSubgroup_of_isClosed⟩

/-- **A closed subgroup is discrete exactly when its Lie algebra is trivial.** If `K` is discrete,
each one-parameter subgroup lying in `K` is constant, so its generator vanishes. Conversely, by the
closed-subgroup theorem `K` is a manifold modelled on its Lie algebra, which is then the zero
space, so the points of `K` are open. -/
theorem discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot [T2Space G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    DiscreteTopology K ↔ lieSubalgebraOfSubgroup (I := I) K = ⊥ := by
  constructor
  · intro _
    exact lieSubalgebraOfSubgroup_eq_bot_of_isTotallyDisconnected
      (totallyDisconnectedSpace_subtype_iff.mp inferInstance)
  · intro hbot
    obtain ⟨d⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hK
    let _ := d.chartedSpace
    have : Subsingleton (lieSubalgebraOfSubgroup (I := I) K).toSubmodule := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
      rw [LieSubalgebra.mem_toSubmodule, hbot, LieSubalgebra.mem_bot] at ha hb
      subst ha hb
      rfl
    exact ChartedSpace.discreteTopology (lieSubalgebraOfSubgroup (I := I) K).toSubmodule K

end TauCeti.Lie
