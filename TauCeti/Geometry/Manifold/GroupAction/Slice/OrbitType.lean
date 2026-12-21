/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Prescribed

import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Orbit types of proper actions

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. This file proves the local facts about stabilizers on which the
decomposition of `M` by orbit types rests, and describes the orbit-type pieces of the orbit space.

* **Nearby stabilizers are subconjugate.** Every point `x` has an open `G`-invariant
  neighbourhood `U` such that the stabilizer of every point of `U` is conjugate to a subgroup of
  the stabilizer `G_x`: each orbit through `U` meets the set of points `y` with `G_y ≤ G_x`
  (`ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`). The conjugating element can be
  chosen to move the point into any prescribed neighbourhood `N` of `x`, at the price of
  shrinking `U` (`ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le`).
* **Points of a given stabilizer are open in its fixed set.** If `G_x = K`, then every point `y`
  near `x` fixed by `K` has stabilizer exactly `K`
  (`ProperSMul.eventually_stabilizer_eq_of_le`). So the set `M_K = {y | G_y = K}` is open in the
  fixed-point set `M^K` of `K` (`ProperSMul.isOpen_preimage_setOf_stabilizer_eq`).
* **The orbit-type pieces of the orbit space.** For a `G`-invariant subset `S` of `M`, such as a
  level set of a moment map over a coadjoint orbit, let `S_K = {y ∈ S | G_y = K}`, on which the
  normalizer `N(K)` of `K` acts. The map `S_K / N(K) → M / G` is a topological embedding
  (`SubMulAction.isEmbedding_orbitRelQuotientMap_stabilizerEq`), whose image is the piece of
  orbit type `(K)` of `S / G`, the orbits of the points of `S` with stabilizer conjugate to `K`.
  It is injective because an element of `G` carrying a point of `S_K` into `S_K` normalizes `K`
  (`TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType`). It is an embedding because a point
  of `S` near a point `x ∈ S_K` whose stabilizer is conjugate to `K` has a translate near `x` with
  stabilizer contained in `K`, hence equal to `K`: a compact subgroup of a Lie group is not
  conjugate to a proper subgroup of itself. For a moment-map level `S = μ⁻¹(O)` this identifies
  the orbit-type pieces of the singular reduced space `μ⁻¹(O) / G` with the orbit spaces
  `S_K / N(K)`, on which the Weyl group `N(K) / K` acts freely
  (`SubMulAction.stabilizer_stabilizerEq`).

The sets `M_K`, and the orbit-type sets `M_(K) = G • M_K` of the points whose stabilizer is
conjugate to `K`, are the pieces of the orbit-type decomposition of `M` and of the stratification
of the orbit space `M ⧸ G`; for a Hamiltonian action the strata of the singular reduced spaces are
built from their intersections with the levels of the moment map.

**Proof of the first fact.** Let `K = G_x`, compact by properness and a Lie group by the
closed-subgroup theorem.
Take a complement `V` of the orbit tangent space `𝔤 · x` in `T_x M` invariant under the tangent
representation `k ↦ dk_x` of `K`, on which this representation of the Lie group `K` is smooth
(`TauCeti.exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer`). So the slice theorem
with prescribed linear slice
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`) gives a
smooth `K`-equivariant `ι : V → M` with `ι 0 = x` and a `K`-invariant open neighbourhood `W` of `0`
such that `[g, v] ↦ g • ι v` is a diffeomorphism from `G ×_K W` onto the open `G`-invariant set
`U = G • ι(W)`. If `h • ι v = ι v` with `v ∈ W`, then `[h, v]` and `[1, v]` have the same image, so
they are equal in `G ×_K W`, which forces `h ∈ K`. Hence `G_(ι v) ≤ K`
(`TauCeti.BalancedProduct.stabilizer_eq_map_subtype_stabilizer`), and every `y ∈ U` is a
translate `g • ι v`.

For the second statement, let `y` be near `x` with `K ≤ G_y`, where `K = G_x`. By the first, some
`g` has `g G_y g⁻¹ = G_(g • y) ≤ K`, so `g K g⁻¹ ≤ K`. A compact subgroup of a Lie group containing
a conjugate of itself equals that conjugate (`TauCeti.Lie.map_conj_eq_of_map_conj_le`), so
`g K g⁻¹ = K`, and then `g G_y g⁻¹ ≤ g K g⁻¹` gives `G_y ≤ K`.

## Main results

* `ProperSMul.exists_partialDiffeomorph_liftRightTranslation`: the slice theorem at `x` with a
  linear slice `V` complementary to the orbit tangent space, on which `G_x` acts linearly.
* `ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`: an open invariant neighbourhood of
  `x` on which every stabilizer is conjugate to a subgroup of `G_x`.
* `ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le`: the same, with the
  conjugating element moving the point into a prescribed neighbourhood of `x`.
* `ProperSMul.eventually_exists_stabilizer_smul_le`: the same as an eventual statement at `x`.
* `ProperSMul.eventually_stabilizer_eq_of_le`: near `x`, a point fixed by `G_x` has stabilizer
  `G_x`.
* `ProperSMul.isOpen_preimage_setOf_stabilizer_eq`: the points with stabilizer `K` form an open
  subset of the fixed-point set of `K`.
* `SubMulAction.isEmbedding_orbitRelQuotientMap_stabilizerEq`: for a `G`-invariant subset `S`, the
  map `S_K / N(K) → M / G` is a topological embedding onto the piece of orbit type `(K)` of `S / G`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II
  (tubes and slices, and the isotropy groups of points near an orbit).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Chapter 2
  (proper actions, slices and orbit types).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Section 2.
* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the pieces `(μ⁻¹(0) ∩ M_K) / N(K)` of a singular reduced space).
-/

public section

open Function Set Filter Manifold MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Tube

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
  {Z : Type*} [MulAction K Z] [TopologicalSpace Z] [ContinuousConstSMul K Z]
  {M : Type*} [TopologicalSpace M] [MulAction G M]

/-- **Small tubes inside a tube.** Let `e` be an open partial homeomorphism from `G ×_K Z` into
`M` acting as `[g, z] ↦ g • ι z` on its source `G ×_K W`, for an open set `W`, as on the tube of
the slice theorem. For `z₀ ∈ W` and a neighbourhood `N` of `ι z₀`, the point `ι z₀` has an open
`G`-invariant neighbourhood `U`, the image of a smaller tube, every point of which has a translate
in `N` with stabilizer contained in `K`. -/
private theorem exists_isOpen_forall_exists_smul_mem_stabilizer_le_of_tube
    (ι : Z →ₑ[((↑) : K → G)] M) (hι : Continuous ι) {W : Set Z} (hW : IsOpen W)
    (e : OpenPartialHomeomorph (BalancedProduct K K.RightTranslation Z) M)
    (he : ⇑e = BalancedProduct.liftRightTranslation ι)
    (hsource : e.source = {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z})
    {z₀ : Z} (hz₀ : z₀ ∈ W) {N : Set M} (hN : N ∈ 𝓝 (ι z₀)) :
    ∃ U : Set M, IsOpen U ∧ ι z₀ ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, g • y ∈ N ∧ stabilizer G (g • y) ≤ K := by
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z} :=
    he ▸ hsource ▸ e.injOn
  -- Shrink the slice to the points `z` with `ι z` in the interior of `N`.
  set W' := W ∩ ι ⁻¹' interior N
  have hW' : IsOpen W' := hW.inter (isOpen_interior.preimage hι)
  -- The tube `G • ι(W')` is the image under `e` of the open set `G ×_K W'` of its source.
  set B := {y | ∃ g, ∃ z ∈ W', y = BalancedProduct.mk K (K.toRightTranslation g) z}
  have hBs : B ⊆ e.source := by
    rw [hsource]
    rintro _ ⟨g, z, hz, rfl⟩
    exact ⟨g, z, hz.1, rfl⟩
  refine ⟨e '' B, e.isOpen_image_of_subset_source
    (BalancedProduct.isOpen_setOf_exists_mk_toRightTranslation hW') hBs, ?_, ?_, ?_⟩
  · refine ⟨_, ⟨1, z₀, ⟨hz₀, mem_interior_iff_mem_nhds.mpr hN⟩, rfl⟩, ?_⟩
    rw [he, BalancedProduct.liftRightTranslation_mk, one_smul]
  · rintro g' _ ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩
    refine ⟨_, ⟨g' * g, z, hz, rfl⟩, ?_⟩
    rw [he, BalancedProduct.liftRightTranslation_mk, BalancedProduct.liftRightTranslation_mk,
      mul_smul]
  · -- A point `g • ι z` of the tube is carried by `g⁻¹` to `ι z ∈ N`, whose stabilizer lies in
    -- `K`.
    rintro _ ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩
    refine ⟨g⁻¹, ?_, ?_⟩ <;>
      rw [he, BalancedProduct.liftRightTranslation_mk, inv_smul_smul]
    · exact interior_subset hz.2
    · rw [BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj hz.1]
      exact Subgroup.map_subtype_le _

end Tube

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
/-- **The tube around an orbit, with a linear slice.** For a point `x` of a proper smooth action of
a finite-dimensional real Lie group, the stabilizer `K = G_x` is a Lie group, modelled on its Lie
subalgebra `Lie.lieSubalgebraOfSubgroup K` and acting smoothly on `G`, and it acts smoothly and
linearly on a subspace `V` of the model space of `M` that is complementary to the orbit tangent
space at `x` and on which `K` acts by the restriction of its tangent representation at `x`. There
are a smooth `K`-equivariant map `ι : V → M` with `ι 0 = x` and differential at `0` the inclusion
of `V`, an open `K`-invariant neighbourhood `W` of `0` in `V`, and a `G`-equivariant partial
diffeomorphism from the manifold `G ×_K V` to `M` acting as `[g, v] ↦ g • ι v`, with source
`G ×_K W` and target `G • ι(W)`. This is the slice theorem with the linear slice `V`. -/
theorem _root_.ProperSMul.exists_partialDiffeomorph_liftRightTranslation (x : M) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : IsClosed (stabilizer G x : Set G) := (ProperSMul.isCompact_stabilizer x).isClosed
    ∃ (_ : ChartedSpace (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
        (stabilizer G x))
      (_ : LieGroup 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule) ∞
        (stabilizer G x))
      (_ : ContMDiffSMul
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule) I ∞
        (stabilizer G x) G)
      (V : Submodule ℝ E') (_ : DistribMulAction (stabilizer G x) V)
      (_ : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
        𝓘(ℝ, V) ∞ (stabilizer G x) V),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
        (LinearMap.range (V.subtypeL : V →L[ℝ] TangentSpace I' x).toLinearMap) ∧
      (∀ (k : stabilizer G x) (v : V),
        V.subtypeL (k • v) = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (V.subtypeL v)) ∧
      letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) V I 𝓘(ℝ, V)
        (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
      ∃ (ι : V →ₑ[((↑) : stabilizer G x → G)] M) (W : Set V)
        (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule (E × V)) I'
          (BalancedProduct (stabilizer G x) (stabilizer G x).RightTranslation V) M ∞),
        ContMDiff 𝓘(ℝ, V) I' ∞ ι ∧ ι 0 = x ∧ mfderiv 𝓘(ℝ, V) I' ι 0 = V.subtypeL ∧
        IsOpen W ∧ (0 : V) ∈ W ∧ (∀ k : stabilizer G x, ∀ v ∈ W, k • v ∈ W) ∧
        ⇑Φ = BalancedProduct.liftRightTranslation ι ∧
        Φ.source = {y | ∃ g, ∃ v ∈ W,
          y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) v} ∧
        Φ.target = {y | ∃ g : G, ∃ v ∈ W, y = g • ι v} ∧
        ∀ g : G, ∀ y ∈ Φ.target, Φ.symm (g • y) = g • Φ.symm y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set K := stabilizer G x
  have hKc : IsCompact (K : Set G) := ProperSMul.isCompact_stabilizer x
  have : IsClosed (K : Set G) := hKc.isClosed
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hKc.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  -- A complement `V` of the orbit tangent space, on which `K` acts smoothly and linearly by the
  -- restricted tangent representation.
  obtain ⟨V, _, hVs, hVc, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := I') I hKc
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  -- The slice theorem for the linear slice `V ⊆ T_x M`.
  obtain ⟨ι, W, Φ, hι, hι0, hιL, hW, h0W, hWK, hΦ, hsource, htarget, hΦsymm, -⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (I := I)
      (K := K) (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) (p := x) rfl
      V.subtypeL Subtype.val_injective hVc hVK
  exact ⟨d.chartedSpace, d.lieGroup, d.contMDiffSMul, V, _, hVs, hVc, hVK, ι, W, Φ, hι, hι0, hιL,
    hW, h0W, hWK, hΦ, hsource, htarget, hΦsymm⟩

include I I' in
/-- **Stabilizers of a proper action near a point are subconjugate to its stabilizer, through
nearby points.** Let `N` be a neighbourhood of a point `x` of a proper smooth action of a
finite-dimensional real Lie group. Then `x` has an open `G`-invariant neighbourhood `U` such that
every orbit through `U` contains a point of `N` whose stabilizer is contained in `G_x`: the
stabilizer of every point of `U` is conjugate to a subgroup of `G_x` by an element moving that
point into `N`. -/
theorem _root_.ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le (x : M)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, g • y ∈ N ∧ stabilizer G (g • y) ≤ stabilizer G x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (stabilizer G x : Set G) := (ProperSMul.isCompact_stabilizer x).isClosed
  obtain ⟨_, _, _, V, _, _, -, -, ι, W, Φ, hι, hι0, -, hW, h0W, -, hΦ, hsource, -⟩ :=
    ProperSMul.exists_partialDiffeomorph_liftRightTranslation I I' (G := G) x
  -- The charts of `G ×_K V` for which `Φ` is a partial diffeomorphism.
  let _ := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  have : ContinuousSMul (stabilizer G x) V := ContMDiffSMul.continuousSMul
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule))
    (I' := 𝓘(ℝ, V)) ∞
  obtain ⟨U, hU, hxU, hUG, hstab⟩ := exists_isOpen_forall_exists_smul_mem_stabilizer_le_of_tube ι
    hι.continuous hW Φ.toOpenPartialHomeomorph hΦ hsource h0W (hι0.symm ▸ hN)
  exact ⟨U, hU, hι0 ▸ hxU, hUG, hstab⟩

include I I' in
/-- **Stabilizers of a proper action near a point are subconjugate to its stabilizer.** Every
point `x` of a proper smooth action of a finite-dimensional real Lie group has an open
`G`-invariant neighbourhood `U` such that every orbit through `U` contains a point whose
stabilizer is contained in `G_x`: the stabilizer of every point of `U` is conjugate to a subgroup
of `G_x`. -/
theorem _root_.ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
  obtain ⟨U, hU, hxU, hUG, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le I I' (G := G) x
      univ_mem
  exact ⟨U, hU, hxU, hUG, fun y hy ↦ (hstab y hy).imp fun _ hg ↦ hg.2⟩

include I I' in
/-- **Stabilizers of a proper action near a point are subconjugate to its stabilizer.** Near
every point `x` of a proper smooth action of a finite-dimensional real Lie group, the orbit of
every point contains a point whose stabilizer is contained in `G_x`. -/
theorem _root_.ProperSMul.eventually_exists_stabilizer_smul_le (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
  obtain ⟨U, hU, hxU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le I I' (G := G) x
  exact eventually_of_mem (hU.mem_nhds hxU) hstab

include I I' in
/-- **Near a point, the points fixed by its stabilizer have the same stabilizer.** For a proper
smooth action of a finite-dimensional real Lie group, every point `y` near `x` with
`G_x ≤ G_y` has `G_y = G_x`. -/
theorem _root_.ProperSMul.eventually_stabilizer_eq_of_le (x : M) :
    ∀ᶠ y in 𝓝 x, stabilizer G x ≤ stabilizer G y → stabilizer G y = stabilizer G x := by
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x]
    with y ⟨g, hg⟩ hle
  rw [stabilizer_smul_eq_stabilizer_map_conj] at hg
  -- `g G_x g⁻¹ ≤ g G_y g⁻¹ ≤ G_x`, so `g G_x g⁻¹ = G_x`.
  have hconj := Lie.map_conj_eq_of_map_conj_le (I := I)
    (ProperSMul.isCompact_stabilizer (G := G) x) g ((Subgroup.map_mono hle).trans hg)
  refine le_antisymm ?_ hle
  rw [← Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective, hconj]
  exact hg

include I I' in
/-- **The points with a given stabilizer are open in its fixed set.** For a proper smooth action
of a finite-dimensional real Lie group and a subgroup `K`, the points whose stabilizer is exactly
`K` form an open subset of the set of points fixed by `K`. -/
theorem _root_.ProperSMul.isOpen_preimage_setOf_stabilizer_eq (K : Subgroup G) :
    IsOpen ((↑) ⁻¹' {y : M | stabilizer G y = K} : Set (fixedPoints K M)) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, hy⟩ (hyK : stabilizer G y = K)
  -- A point fixed by `K` has stabilizer containing `K`.
  have hfix (z : fixedPoints K M) : K ≤ stabilizer G (z : M) := fun k hk ↦
    mem_stabilizer_iff.mpr (z.property ⟨k, hk⟩)
  have h := (continuous_subtypeVal.tendsto (⟨y, hy⟩ : fixedPoints K M)).eventually
    (ProperSMul.eventually_stabilizer_eq_of_le I I' (G := G) y)
  filter_upwards [h] with z hz
  rw [mem_preimage, mem_ofPred_eq, hz (hyK ▸ hfix z), hyK]

include I I' in
/-- **The orbit-type pieces of the orbit space of a proper action.** Let `S` be a `G`-invariant
subset of `M` and `K` a subgroup of `G`, and let `S_K` be the points of `S` whose stabilizer is
exactly `K`, on which the normalizer `N(K)` of `K` acts. Then the map `S_K / N(K) → M / G`, sending
the `N(K)`-orbit of a point to its `G`-orbit, is a topological embedding. Its image consists of the
orbits of the points of `S` whose stabilizer is conjugate to `K`
(`SubMulAction.preimage_range_orbitRelQuotientMap_stabilizerEq`), so the piece of orbit type `(K)`
of `S / G`, with the topology of `M / G`, is homeomorphic to `S_K / N(K)`. -/
theorem _root_.SubMulAction.isEmbedding_orbitRelQuotientMap_stabilizerEq (S : SubMulAction G M)
    (K : Subgroup G) : Topology.IsEmbedding (S.stabilizerEq K).orbitRelQuotientMap := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  refine (S.stabilizerEq K).isEmbedding_orbitRelQuotientMap
    (fun _ _ hy hgy ↦ SubMulAction.mem_normalizer_of_smul_mem_stabilizerEq hy hgy)
    fun s hs O hO ↦ ?_
  replace hs := SubMulAction.mem_stabilizerEq.mp hs
  have hKc : IsCompact (K : Set G) := hs.2 ▸ ProperSMul.isCompact_stabilizer s
  -- Near `s`, every orbit meets `O` in a point whose stabilizer is contained in `G_s = K`.
  obtain ⟨U, hU, hsU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le I I' (G := G) s hO
  filter_upwards [hU.mem_nhds hsU] with y hy ⟨g₀, hg₀⟩
  obtain ⟨hg₀S, hg₀K⟩ := SubMulAction.mem_stabilizerEq.mp hg₀
  obtain ⟨g, hgO, hg⟩ := hstab y hy
  -- `g • y` is a translate of `g₀ • y ∈ S_K`, so its stabilizer is a conjugate of `K` contained in
  -- `K`, hence equal to `K` since `K` is compact.
  have hgy : g • y = (g * g₀⁻¹) • g₀ • y := by rw [smul_smul, inv_mul_cancel_right]
  rw [hgy, stabilizer_smul_eq_stabilizer_map_conj, hg₀K, hs.2] at hg
  refine ⟨g, SubMulAction.mem_stabilizerEq.mpr ⟨hgy ▸ S.smul_mem _ hg₀S, ?_⟩, hgO⟩
  rw [hgy, stabilizer_smul_eq_stabilizer_map_conj, hg₀K]
  exact Lie.map_conj_eq_of_map_conj_le (I := I) hKc _ hg

end Proper

end TauCeti
