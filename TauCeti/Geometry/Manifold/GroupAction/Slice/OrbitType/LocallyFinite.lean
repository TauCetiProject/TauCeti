/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Finite

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Topology.Compactness.Compact

/-!
# Proper actions have locally finitely many orbit types

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. The **orbit type** of a point `y` is the conjugacy class of its
stabilizer `G_y`. This file proves that the orbit types are locally finite: every point `x` has an
open `G`-invariant neighbourhood `U` and a finite set `t` of subgroups of `G_x` such that the
stabilizer of every point of `U` is conjugate to a member of `t`
(`ProperSMul.exists_isOpen_finite_forall_exists_stabilizer_smul_mem`). Consequently only finitely
many orbit types meet a compact set
(`ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem_of_isCompact`), and a proper action
with compact orbit space `M ⧸ G`, for instance on a compact manifold, has finitely many orbit types
(`ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem`).

This local finiteness is what makes the decomposition of `M` by orbit types, and of the levels of
a moment map and of the singular reduced spaces by their orbit-type pieces, a locally finite
partition, as a stratification requires.

**Proof.** Let `K = G_x`, a compact Lie group by properness and the closed-subgroup theorem. The
slice theorem with a `K`-invariant complement `V` of the orbit tangent space in `T_x M` as linear
slice (`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`) gives
a `K`-equivariant map `ι : V → M` with `ι 0 = x` and a `K`-invariant open neighbourhood `W` of `0`
such that `[g, v] ↦ g • ι v` is a diffeomorphism from `G ×_K W` onto the open `G`-invariant set
`U = G • ι(W)`. The stabilizer of `ι v`, for `v ∈ W`, is the stabilizer `K_v` of `v` for the
linear action of `K` on `V` (`TauCeti.BalancedProduct.stabilizer_eq_map_subtype_stabilizer`). That
linear action has finitely many orbit types
(`TauCeti.exists_finite_forall_exists_stabilizer_smul_mem`): there is a finite set `t` of
subgroups of `K` such that every `v` has a translate `k • v` with `K_{k • v} ∈ t`. A point of `U`
is `y = g • ι v`, and `(k g⁻¹) • y = ι (k • v)` has stabilizer `K_{k • v}`.

## Main results

* `ProperSMul.exists_isOpen_finite_forall_exists_stabilizer_smul_mem`: an open invariant
  neighbourhood of `x` meeting only finitely many orbit types, all subconjugate to `G_x`.
* `ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem_of_isCompact`: finitely many orbit
  types meet a compact set.
* `ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem`: a proper action with compact
  orbit space has finitely many orbit types.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  Theorem 10.2 and Corollary 10.3 (finiteness of orbit types near an orbit, through a slice, and
  on compact manifolds).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Chapter 2
  (proper actions, slices and local finiteness of orbit types).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Section 2.
-/

public section

open Function Set Filter MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- **A proper action has locally finitely many orbit types.** Every point `x` of a proper smooth
action of a finite-dimensional real Lie group has an open `G`-invariant neighbourhood `U` and a
finite set `t` of subgroups of the stabilizer `G_x` such that every orbit through `U` contains a
point whose stabilizer lies in `t`: the stabilizers of the points of `U` fall into finitely many
conjugacy classes, each represented by a subgroup of `G_x`. -/
theorem _root_.ProperSMul.exists_isOpen_finite_forall_exists_stabilizer_smul_mem (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∃ t : Set (Subgroup G), t.Finite ∧ (∀ L ∈ t, L ≤ stabilizer G x) ∧
        ∀ y ∈ U, ∃ g : G, stabilizer G (g • y) ∈ t := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set K := stabilizer G x
  have hKc : IsCompact (K : Set G) := ProperSMul.isCompact_stabilizer x
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : IsClosed (K : Set G) := hKc.isClosed
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hKc.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  -- A complement `V` of the orbit tangent space, on which `K` acts smoothly and linearly by the
  -- restricted tangent representation.
  obtain ⟨V, _, _, hVc, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := I') I hKc
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  -- The linear action of `K` on `V` has finitely many orbit types.
  obtain ⟨t, ht, htV⟩ := exists_finite_forall_exists_stabilizer_smul_mem
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)) (K := K) (V := V)
  -- The slice theorem for the linear slice `V ⊆ T_x M`.
  let _ := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  obtain ⟨ι, W, Φ, -, hι0, -, -, h0W, hWK, hΦ, hsource, htarget, -, -⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (I := I)
      (K := K) (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) (p := x) rfl
      V.subtypeL Subtype.val_injective hVc hVK
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z} :=
    hΦ ▸ hsource ▸ Φ.injOn
  refine ⟨Φ.target, Φ.open_target, ?_, ?_, Subgroup.map K.subtype '' t, ht.image _, ?_, ?_⟩
  · rw [htarget]
    exact ⟨1, 0, h0W, by rw [one_smul, hι0]⟩
  · intro g y hy
    rw [htarget] at hy ⊢
    obtain ⟨g', z, hz, rfl⟩ := hy
    exact ⟨g * g', z, hz, (mul_smul g g' (ι z)).symm⟩
  · rintro _ ⟨L, -, rfl⟩
    exact Subgroup.map_subtype_le L
  · rw [htarget]
    rintro _ ⟨g, z, hz, rfl⟩
    -- `g • ι z` is carried by `k g⁻¹` to `ι (k • z)`, whose stabilizer is `K_{k • z}`.
    obtain ⟨k, hk⟩ := htV z
    refine ⟨(k : G) * g⁻¹, ⟨stabilizer K (k • z), hk, ?_⟩⟩
    rw [mul_smul, inv_smul_smul, ← map_smulₛₗ ι k z,
      BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj (hWK k z hz)]

include I I' in
/-- **Finitely many orbit types meet a compact set.** For a proper smooth action of a
finite-dimensional real Lie group and a compact set `S`, there is a finite set `t` of subgroups of
`G` such that every orbit through `S` contains a point whose stabilizer lies in `t`. -/
theorem _root_.ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem_of_isCompact
    {S : Set M} (hS : IsCompact S) :
    ∃ t : Set (Subgroup G), t.Finite ∧ ∀ y ∈ S, ∃ g : G, stabilizer G (g • y) ∈ t := by
  classical
  obtain ⟨t, ht⟩ := hS.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
      (p := fun (t : Finset (Subgroup G)) y ↦ ∃ g : G, stabilizer G (g • y) ∈ t)
      (fun _ _ hab _ ⟨g, hg⟩ ↦ ⟨g, hab hg⟩) fun x _ ↦ by
    obtain ⟨U, hU, hxU, -, t, ht, -, htU⟩ :=
      ProperSMul.exists_isOpen_finite_forall_exists_stabilizer_smul_mem I I' (G := G) x
    refine ⟨ht.toFinset, nhdsWithin_le_nhds (mem_of_superset (hU.mem_nhds hxU) fun y hy ↦ ?_)⟩
    obtain ⟨g, hg⟩ := htU y hy
    exact ⟨g, ht.mem_toFinset.2 hg⟩
  exact ⟨t, t.finite_toSet, ht⟩

include I I' in
/-- **A proper action with compact orbit space has finitely many orbit types.** For a proper smooth
action of a finite-dimensional real Lie group whose orbit space `M ⧸ G` is compact, for instance
on a compact manifold, there is a finite set `t` of subgroups of `G` such that every orbit contains
a point whose stabilizer lies in `t`: the stabilizers fall into finitely many conjugacy classes. -/
theorem _root_.ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem
    [CompactSpace (orbitRel.Quotient G M)] :
    ∃ t : Set (Subgroup G), t.Finite ∧ ∀ y : M, ∃ g : G, stabilizer G (g • y) ∈ t := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousConstSMul G M :=
    (ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞).continuousConstSMul
  choose U hU hxU hUG t ht _ htU using
    ProperSMul.exists_isOpen_finite_forall_exists_stabilizer_smul_mem I I' (G := G) (M := M)
  -- The images of the invariant open sets `U x` cover the compact orbit space; finitely many do.
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ Quotient.mk (orbitRel G M) '' U x)
    (fun x ↦ MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hU x))
    fun q _ ↦ by
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      exact mem_iUnion.2 ⟨y, y, hxU y, rfl⟩
  refine ⟨⋃ x ∈ s, t x, s.finite_toSet.biUnion fun x _ ↦ ht x, fun y ↦ ?_⟩
  -- Some `U x`, `x ∈ s`, contains a point `h • y` of the orbit of `y`, hence `y` itself.
  obtain ⟨x, hx, y', hy', hyy'⟩ := mem_iUnion₂.1 (hs (mem_univ (Quotient.mk (orbitRel G M) y)))
  obtain ⟨h, rfl⟩ := Quotient.exact hyy'
  obtain ⟨g, hg⟩ := htU x y (by simpa only [inv_smul_smul] using hUG x h⁻¹ _ hy')
  exact ⟨g, mem_biUnion hx hg⟩

end TauCeti
