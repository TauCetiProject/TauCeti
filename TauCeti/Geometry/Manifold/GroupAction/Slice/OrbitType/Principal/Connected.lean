/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import TauCeti.Geometry.Lie.Subgroup.DescendingChain
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Topology.Algebra.GroupAction.CompactLinear
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The principal orbit type theorem: connectedness and uniqueness

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. The principal points, near which the orbit type is constant
(`TauCeti.MulAction.principalPoints`), form a dense open `G`-invariant set
(`ProperSMul.dense_principalPoints`). This file proves the second half of the principal orbit
type theorem: when the orbit space `M / G` is preconnected, for instance when `M` is connected, the
principal orbits form a preconnected subset of `M / G`
(`ProperSMul.isPreconnected_image_principalPoints`), and any two principal points have conjugate
stabilizers (`ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints`). So there is a single
principal orbit type, the conjugacy class of a minimal stabilizer. The set of principal points
itself need not be connected: the reflection `v ↦ -v` of `ℝ` has the two half-lines as principal
points, which are exchanged by the action.

**Local connectedness.** The main step is local: every orbit has arbitrarily small neighbourhoods
in `M / G` in which the principal orbits form a preconnected set
(`ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints`). A dense subset of
a preconnected space with this local property is preconnected
(`IsPreconnected.of_subset_closure_of_isPreconnected_inter`), which gives connectedness. On the
preconnected set of principal orbits, the conjugacy class of the stabilizer is locally constant,
hence constant.

**The local statement, by induction on the stabilizer.** The proof is by induction on the
stabilizer `K = G_x` among the compact subgroups of `G`, which satisfy the descending chain
condition (`ModelWithCorners.wellFoundedLT_isCompact`). By the slice theorem
(`ProperSMul.exists_partialDiffeomorph_liftRightTranslation`) a neighbourhood of the orbit of `x`
is a tube `G ×_K W`, for a `K`-invariant neighbourhood `W` of `0` in a linear representation `V`
of `K`. In the tube a point `ι z`, `z ∈ W`, is principal for `G` exactly when `z` is principal
for the linear action of `K`, and the orbits of `G` through the tube are the orbits of `K` through
`W`. So it suffices to show that the principal orbits of `K` through a small ball `B` about `0`
form a preconnected set. If `K` fixes every vector, all of them are principal. Otherwise no
principal vector is fixed (`TauCeti.notMem_invariants_of_mem_principalPoints`), and the orbits of
the vectors of `B` that are not fixed form a preconnected set
(`TauCeti.isPreconnected_image_ball_sdiff_invariants`): in codimension at least two the ball with
the fixed vectors removed is connected
(`Submodule.isPathConnected_ball_zero_sdiff_of_one_lt_codim`), and in codimension one some
element of `K` exchanges its two halves (`TauCeti.exists_apply_smul_neg_of_ker_eq_invariants`).
A vector `b` that is not fixed has a stabilizer `G_(ι b) = K_b` strictly smaller than `K`, so the
induction hypothesis at `ι b`, carried back to `V` through the tube, supplies the local
connectedness near the orbit of `b` that the density argument needs. The facts about linear actions
of compact groups used here are in `TauCeti.Topology.Algebra.GroupAction.CompactLinear`.

## Main results

* `ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints`: the principal
  orbits are locally preconnected in the orbit space.
* `ProperSMul.isPreconnected_image_principalPoints`: if `M / G` is preconnected, so is the set of
  principal orbits.
* `ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints`: if `M / G` is preconnected, all
  principal points have conjugate stabilizers.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter IV, § 3 (the principal orbit theorem, by induction through slices).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, § 2.8
  (principal orbits of proper actions).
-/

public section

open Filter Metric Set Topology MulAction TauCeti.MulAction
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Principal points in a tube -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {K : Subgroup G} {Z : Type*} [TopologicalSpace Z] [MulAction K Z]
  {ι : Z →ₑ[((↑) : K → G)] M} {W : Set Z}
  {Φ : OpenPartialHomeomorph (BalancedProduct K K.RightTranslation Z) M}

-- The tube hypotheses: `Φ` is the action map `[g, z] ↦ g • ι z` on `G ×_K W`.
variable (hΦ : ⇑Φ = BalancedProduct.liftRightTranslation ι)
  (hsource : Φ.source = {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z})

include hΦ hsource in
/-- In a tube, the stabilizer of `ι z` is the stabilizer of `z` in `K`. -/
private theorem stabilizer_eq_map_of_tube {z : Z} (hz : z ∈ W) :
    stabilizer G (ι z) = (stabilizer K z).map K.subtype :=
  BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι (hΦ ▸ hsource ▸ Φ.injOn) hz

include hΦ hsource in
/-- In a tube, a point `ι z` with `z` not fixed by all of `K` has a stabilizer strictly smaller
than `K`. -/
private theorem stabilizer_lt_of_tube {z : Z} (hz : z ∈ W) (hzK : stabilizer K z ≠ ⊤) :
    stabilizer G (ι z) < K := by
  rw [stabilizer_eq_map_of_tube hΦ hsource hz]
  refine lt_of_lt_of_eq (Subgroup.map_subtype_lt_map_subtype.2 (lt_top_iff_ne_top.2 hzK)) ?_
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]

include I I' hΦ hsource in
/-- **Principal points of a tube.** A point `ι z` of the tube, `z ∈ W`, is a principal point of
the action of `G` exactly when `z` is a principal point of the action of `K`, given that the
principal points of `K` are those of locally minimal stabilizer. -/
private theorem mem_principalPoints_iff_of_tube [ProperSMul G M] [IsTopologicalGroup G]
    [ContinuousConstSMul K Z] (hι : Continuous ι) (hW : IsOpen W)
    (hWK : ∀ k : K, ∀ z ∈ W, k • z ∈ W)
    (hK : ∀ z : Z, (∀ᶠ z' in 𝓝 z, ¬stabilizer K z' < stabilizer K z) →
      z ∈ principalPoints K Z) {z : Z} (hz : z ∈ W) :
    ι z ∈ principalPoints G M ↔ z ∈ principalPoints K Z := by
  have hstab {z : Z} (hz : z ∈ W) := stabilizer_eq_map_of_tube hΦ hsource hz
  refine ⟨fun h ↦ hK z ?_, fun h ↦ mem_principalPoints.2 ?_⟩
  · -- A strictly smaller stabilizer near `z` gives a strictly smaller stabilizer near `ι z`.
    filter_upwards [hι.continuousAt.eventually ((ProperSMul.mem_principalPoints_iff I I').1 h),
      hW.mem_nhds hz] with z' h' hz' hlt
    exact h' (by rwa [hstab hz', hstab hz, Subgroup.map_subtype_lt_map_subtype])
  · -- The points near `ι z` are the images `g • ι z'` of classes `[g, z']` with `z'` near `z`.
    set N := {z' ∈ W | ∃ k : K, stabilizer K (k • z') = stabilizer K z}
    have hN : N ∈ 𝓝 z := inter_mem (hW.mem_nhds hz) (mem_principalPoints.1 h)
    have hmk : (fun p : G × Z ↦ BalancedProduct.mk K (K.toRightTranslation p.1) p.2) '' (univ ×ˢ N)
        ∈ 𝓝 (BalancedProduct.mk K (K.toRightTranslation 1) z) :=
      BalancedProduct.isOpenQuotientMap_mk_toRightTranslation.isOpenMap.image_mem_nhds
        (prod_mem_nhds univ_mem hN)
    have hsrc : BalancedProduct.mk K (K.toRightTranslation 1) z ∈ Φ.source :=
      hsource ▸ ⟨1, z, hz, rfl⟩
    have himg := Φ.image_mem_nhds hsrc hmk
    rw [hΦ, BalancedProduct.liftRightTranslation_mk_one] at himg
    filter_upwards [himg] with y hy
    obtain ⟨_, ⟨⟨g, z'⟩, ⟨-, hz'W, k, hk⟩, rfl⟩, rfl⟩ := hy
    refine ⟨(k : G) * g⁻¹, ?_⟩
    rw [BalancedProduct.liftRightTranslation_mk, mul_smul, inv_smul_smul, ← map_smulₛₗ ι k z',
      hstab (hWK k z' hz'W), hstab hz, hk]

include hΦ hsource in
/-- The orbits through `ι '' S`, for an open `S ⊆ W`, form an open set of orbits. -/
private theorem isOpen_image_image_of_tube [IsTopologicalGroup G] [ContinuousConstSMul G M]
    [ContinuousConstSMul K Z] {S : Set Z} (hS : IsOpen S) (hSW : S ⊆ W) :
    IsOpen (Quotient.mk (orbitRel G M) '' (ι '' S)) := by
  -- They are the orbits through the image under `Φ` of the open set `G ×_K S`.
  have hopen := BalancedProduct.isOpen_setOf_exists_mk_toRightTranslation (K := K) hS
  have hsub : {y | ∃ g, ∃ z ∈ S, y = BalancedProduct.mk K (K.toRightTranslation g) z} ⊆
      Φ.source := by
    rintro _ ⟨g, z, hz, rfl⟩
    exact hsource ▸ ⟨g, z, hSW hz, rfl⟩
  have heq : Quotient.mk (orbitRel G M) '' (ι '' S) = Quotient.mk (orbitRel G M) ''
      (Φ '' {y | ∃ g, ∃ z ∈ S, y = BalancedProduct.mk K (K.toRightTranslation g) z}) := by
    ext q
    simp only [mem_image, hΦ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨ι z, ⟨_, ⟨1, z, hz, rfl⟩, BalancedProduct.liftRightTranslation_mk_one ι z⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩, rfl⟩
      refine ⟨ι z, ⟨z, hz, rfl⟩, ?_⟩
      rw [BalancedProduct.liftRightTranslation_mk]
      exact (Quotient.sound (mem_orbit _ g)).symm
  rw [heq]
  exact isOpenMap_quotient_mk'_mul _ ((Φ.isOpen_image_iff_of_subset_source hsub).2 hopen)

omit [TopologicalSpace G] [ContMDiffSMul I I' ∞ G M] in
/-- The principal orbits through `ι '' S`, for `S ⊆ W`, are the images of the principal orbits of
`K` through `S`. -/
private theorem image_image_inter_image_principalPoints [ContinuousConstSMul G M]
    (hP : ∀ z ∈ W, ι z ∈ principalPoints G M ↔ z ∈ principalPoints K Z)
    {S : Set Z} (hSW : S ⊆ W) :
    Quotient.mk (orbitRel G M) '' (ι '' S) ∩ Quotient.mk (orbitRel G M) '' principalPoints G M =
      ι.orbitRelQuotientMap '' (Quotient.mk (orbitRel K Z) '' (S ∩ principalPoints K Z)) := by
  ext q
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hq⟩
    rw [mk_mem_image_principalPoints_iff] at hq
    exact ⟨_, ⟨z, ⟨hz, (hP z (hSW hz)).1 hq⟩, rfl⟩, MulActionHom.orbitRelQuotientMap_mk ι z⟩
  · rintro ⟨_, ⟨z, ⟨hz, hzP⟩, rfl⟩, rfl⟩
    rw [MulActionHom.orbitRelQuotientMap_mk]
    exact ⟨⟨ι z, ⟨z, hz, rfl⟩, rfl⟩, ⟨ι z, (hP z (hSW hz)).2 hzP, rfl⟩⟩

omit [ContMDiffSMul I I' ∞ G M] in
include hΦ hsource in
/-- The map of orbit spaces induced by `ι` is injective on the orbits through `W`. -/
private theorem injOn_orbitRelQuotientMap_of_tube :
    InjOn ι.orbitRelQuotientMap (Quotient.mk (orbitRel K Z) '' W) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
  rw [MulActionHom.orbitRelQuotientMap_mk, MulActionHom.orbitRelQuotientMap_mk] at h
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact h)
  -- `Φ [1, z] = ι z = g • ι z' = Φ [g, z']`, so the two classes agree.
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z} :=
    hΦ ▸ hsource ▸ Φ.injOn
  have hmk := hinj ⟨g, z', hz', rfl⟩ ⟨1, z, hz, rfl⟩ (by
    rw [BalancedProduct.liftRightTranslation_mk, BalancedProduct.liftRightTranslation_mk_one]
    exact hg)
  obtain ⟨k, -, hk⟩ := BalancedProduct.mk_toRightTranslation_eq_mk_toRightTranslation_iff.1 hmk
  exact (Quotient.sound (⟨k, hk⟩ : z' ∈ orbit K z)).symm

include hΦ hsource in
/-- **Transfer of local preconnectedness from `M` to the slice.** Let `B ⊆ W` be open and
`b ∈ B`. If the orbit of `ι b` has a neighbourhood `U` of orbits through `ι '' B` whose principal
orbits form a preconnected set, then the orbit of `b` under `K` has a neighbourhood of orbits
through `B` whose principal orbits form a preconnected set. -/
private theorem exists_mem_nhds_isPreconnected_of_tube [IsTopologicalGroup G]
    [ContinuousConstSMul G M] [ContinuousConstSMul K Z] (hι : Continuous ι) (hW : IsOpen W)
    (hP : ∀ z ∈ W, ι z ∈ principalPoints G M ↔ z ∈ principalPoints K Z) {B : Set Z}
    (hB : IsOpen B) (hBW : B ⊆ W) {b : Z} (hb : b ∈ B) {U : Set (orbitRel.Quotient G M)}
    (hU : U ∈ 𝓝 (Quotient.mk (orbitRel G M) (ι b)))
    (hUB : U ⊆ Quotient.mk (orbitRel G M) '' (ι '' B))
    (hUc : IsPreconnected (U ∩ Quotient.mk (orbitRel G M) '' principalPoints G M)) :
    ∃ U' ∈ 𝓝 (Quotient.mk (orbitRel K Z) b), U' ⊆ Quotient.mk (orbitRel K Z) '' B ∧
      IsPreconnected (U' ∩ Quotient.mk (orbitRel K Z) '' principalPoints K Z) := by
  have hθ : Continuous ι.orbitRelQuotientMap := ι.continuous_orbitRelQuotientMap hι
  have hinj := injOn_orbitRelQuotientMap_of_tube hΦ hsource
  have hθmk := MulActionHom.orbitRelQuotientMap_mk ι
  -- The induced map of orbit spaces, restricted to the orbits through `W`, is an injective open
  -- map.
  set f := (Quotient.mk (orbitRel K Z) '' W).domRestrict ι.orbitRelQuotientMap
  have hf : IsOpenMap f := by
    intro A hA
    obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.1 hA
    convert isOpen_image_image_of_tube hΦ hsource ((hT.preimage continuous_quot_mk).inter hW)
      inter_subset_right using 1
    ext q
    simp only [f, mem_image, mem_preimage, Subtype.exists, mem_inter_iff]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzT, rfl⟩
      exact ⟨ι z, ⟨z, ⟨hzT, hz⟩, rfl⟩, (hθmk z).symm⟩
    · rintro ⟨_, ⟨z, ⟨hzT, hz⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, hzT, hθmk z⟩
  have hBθ : Quotient.mk (orbitRel G M) '' (ι '' B) =
      ι.orbitRelQuotientMap '' (Quotient.mk (orbitRel K Z) '' B) := by
    simp only [image_image, hθmk]
  have hpre := hUc.preimage_of_isOpenMap
    (fun q q' h ↦ Subtype.ext (hinj q.property q'.property h)) hf
    fun q hq ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hzq⟩ := hBθ ▸ hUB hq.1
      exact ⟨⟨_, z, hBW hz, rfl⟩, hzq⟩
  refine ⟨ι.orbitRelQuotientMap ⁻¹' U ∩ Quotient.mk (orbitRel K Z) '' B,
    inter_mem (hθ.continuousAt.preimage_mem_nhds (by rwa [hθmk]))
      ((isOpenMap_quotient_mk'_mul _ hB).mem_nhds ⟨b, hb, rfl⟩), inter_subset_right, ?_⟩
  convert hpre.image _ continuous_subtypeVal.continuousOn using 1
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨⟨hqU, z, hz, rfl⟩, hqP⟩
    rw [mk_mem_image_principalPoints_iff] at hqP
    refine ⟨⟨_, z, hBW hz, rfl⟩, ⟨hqU, ?_⟩, rfl⟩
    simp only [hθmk, mk_mem_image_principalPoints_iff]
    exact (hP z (hBW hz)).2 hqP
  · rintro _ ⟨⟨_, z, hz, rfl⟩, ⟨hqU, hqP⟩, rfl⟩
    simp only [hθmk, mk_mem_image_principalPoints_iff] at hqU hqP
    obtain ⟨_, ⟨z', hz', rfl⟩, hz'q⟩ := hBθ ▸ hUB hqU
    have hzz' := hinj ⟨z', hBW hz', rfl⟩ ⟨z, hz, rfl⟩ (hz'q.trans (hθmk z).symm)
    refine ⟨⟨by rwa [mem_preimage, hθmk], z', hz', hzz'⟩, ?_⟩
    rw [mk_mem_image_principalPoints_iff]
    exact (hP z hz).1 hqP

end Tube

/-! ### The principal orbit type theorem -/

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- **The inductive step.** If the principal orbits are locally preconnected near every point
whose stabilizer is strictly smaller than `G_x`, they are locally preconnected near `x`: in the
tube `G ×_K V` around the orbit of `x`, `K = G_x`, the principal orbits through a small ball of the
slice `V` correspond to those of the linear action of `K`, and the points of the ball not fixed by
`K` have smaller stabilizers. -/
private theorem exists_mem_nhds_isPreconnected_of_forall_lt (x : M)
    (ih : ∀ y : M, stabilizer G y < stabilizer G x → ∀ O ∈ 𝓝 (Quotient.mk (orbitRel G M) y),
      ∃ U ∈ 𝓝 (Quotient.mk (orbitRel G M) y), U ⊆ O ∧
        IsPreconnected (U ∩ Quotient.mk (orbitRel G M) '' principalPoints G M))
    {O : Set (orbitRel.Quotient G M)} (hO : O ∈ 𝓝 (Quotient.mk (orbitRel G M) x)) :
    ∃ U ∈ 𝓝 (Quotient.mk (orbitRel G M) x), U ⊆ O ∧
      IsPreconnected (U ∩ Quotient.mk (orbitRel G M) '' principalPoints G M) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  set K := stabilizer G x
  have : CompactSpace K := isCompact_iff_compactSpace.mp (ProperSMul.isCompact_stabilizer x)
  have : IsClosed (K : Set G) := (ProperSMul.isCompact_stabilizer x).isClosed
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) (K := K) this
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  -- The tube around the orbit of `x`, with a linear slice `V` on which `K` acts linearly.
  obtain ⟨V, _, _, -, -, ι, W, Φ, hιs, hι0, -, hW, h0W, hWK, hΦ, hsource, -, -⟩ :=
    ProperSMul.exists_partialDiffeomorph_liftRightTranslation I I' (G := G) x
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  let _ := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  have : ContinuousSMul K V := ContMDiffSMul.continuousSMul
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)) (I' := 𝓘(ℝ, V)) ∞
  have : ProperSMul K V := properSMul_of_compactSpace K V
  have := ContinuousConstSMul.smulCommClass_real K V
  have hι : Continuous ι := hιs.continuous
  have hΦ' : ⇑Φ.toOpenPartialHomeomorph = BalancedProduct.liftRightTranslation ι :=
    Φ.toFun'_toOpenPartialHomeomorph.trans hΦ
  have hsource := Φ.toOpenPartialHomeomorph_source.trans hsource
  have hP (z : V) (hz : z ∈ W) :=
    mem_principalPoints_iff_of_tube (I := I) (I' := I') hΦ' hsource hι hW hWK
    (fun z h ↦ (ProperSMul.mem_principalPoints_iff
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) 𝓘(ℝ, V)).2 h) hz
  -- A ball `B` about `0` in `W` with `ι '' B` in the preimage of `O`.
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 <| inter_mem
    (hι.continuousAt.preimage_mem_nhds (by rw [hι0]; exact continuous_quot_mk.continuousAt hO))
    (hW.mem_nhds h0W)
  have hBW : ball (0 : V) ε ⊆ W := fun z hz ↦ (hεsub hz).2
  have hopen := isOpen_image_image_of_tube hΦ' hsource isOpen_ball hBW
  refine ⟨_, hopen.mem_nhds ⟨ι 0, ⟨0, mem_ball_self hε, rfl⟩, by rw [hι0]⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hεsub hz).1
  rw [image_image_inter_image_principalPoints hP hBW]
  refine (isPreconnected_image_ball_inter_principalPoints (ProperSMul.dense_principalPoints
    𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) 𝓘(ℝ, V)) ε
      fun b hb hbF ↦ ?_).image _ (ι.continuous_orbitRelQuotientMap hι).continuousOn
  -- A vector `b` of the ball that is not fixed has a smaller stabilizer `G_(ι b) = K_b`.
  have hlt : stabilizer G (ι b) < stabilizer G x :=
    stabilizer_lt_of_tube hΦ' hsource (hBW hb) fun h ↦
      hbF (Representation.stabilizer_eq_top_iff_mem_invariants_ofDistribMulAction.1 h)
  obtain ⟨U, hU, hUB, hUc⟩ := ih (ι b) hlt _ (hopen.mem_nhds ⟨ι b, ⟨b, hb, rfl⟩, rfl⟩)
  exact exists_mem_nhds_isPreconnected_of_tube hΦ' hsource hι hW hP isOpen_ball hBW hb hU hUB hUc

include I I' in
/-- **The principal orbits are locally connected.** For a proper smooth action of a
finite-dimensional real Lie group on a finite-dimensional manifold without boundary, every orbit
has arbitrarily small neighbourhoods in the orbit space in which the principal orbits form a
preconnected set. -/
theorem _root_.ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints
    (x : M) {O : Set (orbitRel.Quotient G M)} (hO : O ∈ 𝓝 (Quotient.mk (orbitRel G M) x)) :
    ∃ U ∈ 𝓝 (Quotient.mk (orbitRel G M) x), U ⊆ O ∧
      IsPreconnected (U ∩ Quotient.mk (orbitRel G M) '' principalPoints G M) := by
  -- Induction on the stabilizer, along the descending chain condition for compact subgroups.
  let c : M → {K : Subgroup G // IsCompact (K : Set G)} :=
    fun y ↦ ⟨stabilizer G y, ProperSMul.isCompact_stabilizer y⟩
  induction x using (InvImage.wf c (I.wellFoundedLT_isCompact G)).induction generalizing O with
  | _ x ih =>
    exact exists_mem_nhds_isPreconnected_of_forall_lt I I' (G := G) x
      (fun y hy _ hO' ↦ ih y hy hO') hO

include I I' in
/-- **The principal orbit type theorem: the principal orbits form a connected set.** For a proper
smooth action of a finite-dimensional real Lie group on a finite-dimensional manifold without
boundary whose orbit space is preconnected, for instance a connected manifold, the orbits of the
principal points form a preconnected subset of the orbit space. -/
theorem _root_.ProperSMul.isPreconnected_image_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] :
    IsPreconnected (Quotient.mk (orbitRel G M) '' principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  refine isPreconnected_univ.of_subset_closure_of_isPreconnected_inter (subset_univ _) ?_ ?_
  · exact fun p _ ↦ (Quotient.mk_surjective.denseRange.dense_image continuous_quot_mk
      (ProperSMul.dense_principalPoints I I')) p
  · rintro p -
    induction p using Quotient.inductionOn with | h x =>
    obtain ⟨U, hU, -, hUc⟩ :=
      ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints I I' (G := G) x
        univ_mem
    exact ⟨U, hU, hUc⟩

include I I' in
/-- **The principal orbit type theorem: uniqueness of the principal orbit type.** For a proper
smooth action of a finite-dimensional real Lie group on a finite-dimensional manifold without
boundary whose orbit space is preconnected, any two principal points have conjugate stabilizers:
some translate `g • y` of `y` has stabilizer exactly `G_x`. -/
theorem _root_.ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] {x y : M} (hx : x ∈ principalPoints G M)
    (hy : y ∈ principalPoints G M) : ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact exists_stabilizer_smul_eq_of_isPreconnected_image
    (ProperSMul.isPreconnected_image_principalPoints I I') subset_rfl hx hy

end Proper

end TauCeti
