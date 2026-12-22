/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType

import TauCeti.Geometry.Lie.Subgroup.DescendingChain
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction
import TauCeti.GroupTheory.GroupAction.Stabilizer.GroupWithZero
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# A linear action of a compact Lie group has finitely many orbit types

Let a compact Lie group `K` act smoothly and linearly on a finite-dimensional real vector space
`V`. The **orbit type** of a vector `v` is the conjugacy class of its stabilizer `K_v`. This file
proves that only finitely many orbit types occur: there is a finite set of subgroups of `K` such
that every vector has a translate `k • v` whose stabilizer lies in it
(`TauCeti.exists_finite_forall_exists_stabilizer_smul_mem`).

This is the linear model of the local finiteness of the decomposition by orbit types. For a
proper Hamiltonian action and a point `p` with stabilizer `K`, the singular reduced space is
modelled near the orbit of `p` on the reduction at zero, `μ⁻¹(0) / K`, of the symplectic slice `V`
at `p`, and the orbit-type pieces of that model are cut out by the orbit types of the linear action
of `K` on `V`, of which there are finitely many.

**Proof.** By induction on `K` among the compact subgroups of `K`, which are well-founded
(`ModelWithCorners.wellFoundedLT_isCompact`); the statement for a compact subgroup `L` concerns
the stabilizers `L ⊓ K_v` of the restricted action. Let `W` be a linear complement of the fixed
vectors `V^L`. For `u ∈ V^L` and `w ∈ W` the stabilizer in `L` of `u + w` is that of `w`
(`MulAction.stabilizer_add_eq_right_of_mem_fixedPoints`), and scaling does not change stabilizers
(`MulAction.stabilizer_smul_eq_right₀`). So apart from `L` itself every orbit type of `L` is that
of a vector of the unit sphere `S` of `W`, which is compact. A point `s ∈ S` is not fixed by `L`,
so its stabilizer `L_s` is a smaller compact subgroup. Near `s` the stabilizer of every point is
conjugate in `L` to a subgroup of `L_s`
(`ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`), hence it is the stabilizer in `L_s`
of a translate, and by induction there are finitely many of those. Finitely many such
neighbourhoods cover `S` (`IsCompact.exists_forall_of_forall_exists_eventually`).

The action is only assumed to be by continuous additive maps; these are automatically `ℝ`-linear
(`ContinuousConstSMul.smulCommClass_real`).

## Main results

* `TauCeti.exists_finite_forall_exists_stabilizer_smul_mem`: a smooth linear action of a compact
  Lie group on a finite-dimensional real vector space has finitely many orbit types.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  Theorem 10.2 (finiteness of orbit types, by induction on compact subgroups and slices).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (local finiteness of the orbit type decomposition of a reduced
  space).
-/

public section

open MulAction Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Linear

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℝ V] [DistribMulAction K V]
  [SMulCommClass K ℝ V]

/-- For a vector `u` fixed by `L`, an element `l ∈ L` and `c ≠ 0`, the stabilizers in `L` of
`l • (u + w)` and of `l • (c • w)` agree. -/
private theorem inf_stabilizer_smul_add_eq {L : Subgroup K} {u : V} (hu : u ∈ fixedPoints L V)
    (l : L) (w : V) {c : ℝ} (hc : c ≠ 0) :
    L ⊓ stabilizer K ((l : K) • (u + w)) = L ⊓ stabilizer K ((l : K) • c • w) := by
  have hlu : (l : K) • u = u := hu l
  rw [smul_add, hlu, ← Subgroup.map_subtype_stabilizer, ← Subgroup.smul_def,
    stabilizer_add_eq_right_of_mem_fixedPoints hu, Subgroup.map_subtype_stabilizer, smul_comm,
    stabilizer_smul_eq_right₀ hc, Subgroup.smul_def]

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [ContMDiffSMul I 𝓘(ℝ, V) ∞ K V]

include I in
/-- **The inductive step near a point.** Let `L` be a compact subgroup and `s ∈ V`, and suppose the
stabilizer `L_s = L ⊓ K_s` has only finitely many orbit types. Then the points near `s` have only
finitely many orbit types for `L`: near `s` every stabilizer is conjugate in `L` to a subgroup of
`L_s`, hence equal to the stabilizer in `L_s` of a translate. -/
private theorem exists_finset_eventually (L : Subgroup K) (hL : IsCompact (L : Set K)) (s : V)
    (ih : ∃ t : Set (Subgroup K), t.Finite ∧ ∀ v : V,
      ∃ l : (L ⊓ stabilizer K s : Subgroup K),
        L ⊓ stabilizer K s ⊓ stabilizer K ((l : K) • v) ∈ t) :
    ∃ t : Finset (Subgroup K), ∀ᶠ y in 𝓝 s, ∃ l : L, L ⊓ stabilizer K ((l : K) • y) ∈ t := by
  have : T2Space K := I.t2Space_of_lieGroup ∞
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  -- The compact subgroup `L` is a Lie group acting smoothly and properly on `V`.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hL.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) L).toSubmodule) 𝓘(ℝ, V) ∞
    L V := d.contMDiffSMul
  have : ContinuousSMul L V :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) L).toSubmodule))
      (I' := 𝓘(ℝ, V)) ∞
  have : ProperSMul L V := properSMul_of_compactSpace L V
  obtain ⟨U, hU, hsU, -, hUs⟩ := ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le
    𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) L).toSubmodule) 𝓘(ℝ, V) (G := L) s
  obtain ⟨t, ht, hst⟩ := ih
  refine ⟨ht.toFinset, mem_of_superset (hU.mem_nhds hsU) fun y hy ↦ ?_⟩
  obtain ⟨l, hl⟩ := hUs y hy
  obtain ⟨l', hl'⟩ := hst (l • y)
  have hl'L : (l' : K) ∈ L := l'.property.1
  refine ⟨⟨l', hl'L⟩ * l, ?_⟩
  -- The stabilizer in `L` of `l' • l • y` is conjugate by `l'` to that of `l • y`, so it lies in
  -- `L_s`, since `l'` fixes `s`.
  have hle : stabilizer L ((⟨l', hl'L⟩ : L) • l • y) ≤ stabilizer L s := by
    have hs : (⟨l', hl'L⟩ : L) • s = s := by
      rw [Subgroup.smul_def]
      exact mem_stabilizer_iff.1 l'.property.2
    rw [stabilizer_smul_eq_stabilizer_map_conj, ← congrArg (stabilizer L) hs,
      stabilizer_smul_eq_stabilizer_map_conj (⟨l', hl'L⟩ : L) s]
    exact Subgroup.map_mono hl
  have hle' : L ⊓ stabilizer K ((l' : K) • (l : K) • y) ≤ L ⊓ stabilizer K s := by
    simpa only [Subgroup.map_subtype_stabilizer, Subgroup.smul_def] using
      Subgroup.map_mono (f := L.subtype) hle
  rw [Subgroup.smul_def] at hl'
  rw [ht.mem_toFinset, Subgroup.coe_mul, mul_smul]
  rwa [inf_right_comm, inf_eq_left.2 (hle'.trans inf_le_right)] at hl'

include I in
/-- **Finitely many orbit types for a compact subgroup.** For every compact subgroup `L` of `K`
there is a finite set of subgroups of `K` containing, for every `v ∈ V`, the stabilizer `L ⊓ K_w`
in `L` of some translate `w = l • v`, `l ∈ L`. -/
private theorem exists_finite_inf_stabilizer (L : Subgroup K) (hL : IsCompact (L : Set K)) :
    ∃ t : Set (Subgroup K), t.Finite ∧ ∀ v : V, ∃ l : L, L ⊓ stabilizer K ((l : K) • v) ∈ t := by
  classical
  have : T2Space K := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K V := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) ∞
  -- The action is by continuous additive maps, hence by linear maps.
  have := ContinuousConstSMul.smulCommClass_real K V
  suffices h : ∀ L : {L : Subgroup K // IsCompact (L : Set K)}, ∃ t : Set (Subgroup K),
      t.Finite ∧ ∀ v : V, ∃ l : L.val, L.val ⊓ stabilizer K ((l : K) • v) ∈ t from h ⟨L, hL⟩
  intro L
  induction L using (I.wellFoundedLT_isCompact K).induction with
  | _ L ih =>
  obtain ⟨L, hL⟩ := L
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  -- The fixed vectors `V^L` form a subspace; let `W` be a complement.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Representation.ofDistribMulAction ℝ L V).invariants
  have hfix {u : V} : u ∈ (Representation.ofDistribMulAction ℝ L V).invariants ↔
      u ∈ fixedPoints L V := by simp [Representation.mem_invariants, mem_fixedPoints]
  have hsup (v : V) : ∃ u ∈ fixedPoints L V, ∃ w ∈ W, u + w = v := by
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top (x := v))
    exact ⟨u, hfix.1 hu, w, hw, huw⟩
  have hinf {w : V} (hw : w ∈ W) (hwL : w ∈ fixedPoints L V) : w = 0 :=
    Submodule.disjoint_def.1 hW.disjoint w (hfix.2 hwL) hw
  -- Every point of the unit sphere `S` of `W` has finitely many orbit types near it, by induction.
  set S := (W : Set V) ∩ Metric.sphere 0 1
  have hS : IsCompact S :=
    (isCompact_sphere 0 1).inter_left (Submodule.isClosed_of_finiteDimensional W)
  obtain ⟨t, hSt⟩ := hS.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
      (p := fun (t : Finset (Subgroup K)) y ↦ ∃ l : L, L ⊓ stabilizer K ((l : K) • y) ∈ t)
      (fun _ _ hab _ ⟨l, hl⟩ ↦ ⟨l, hab hl⟩) fun s hs ↦ by
    -- `s ≠ 0` lies in `W`, so it is not fixed by `L`, and `L_s` is a smaller compact subgroup.
    have hlt : (⟨L ⊓ stabilizer K s, hL.inter_right (isClosed_stabilizer
        (continuous_id.smul continuous_const))⟩ : {L : Subgroup K // IsCompact (L : Set K)}) <
        ⟨L, hL⟩ := by
      refine Subtype.mk_lt_mk.2 (lt_of_le_of_ne inf_le_left fun h ↦ ?_)
      have hs0 : s = 0 := hinf hs.1 fun l ↦
        (Subgroup.smul_def l s).trans (mem_stabilizer_iff.1 (inf_eq_left.1 h l.property))
      simp [S, hs0] at hs
    exact (exists_finset_eventually (I := I) L hL s (ih _ hlt)).imp fun _ h ↦
      nhdsWithin_le_nhds h
  -- Every other orbit type is `L`, that of the fixed vectors.
  refine ⟨insert L t, t.finite_toSet.insert L, fun v ↦ ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := hsup v
  rcases eq_or_ne w 0 with rfl | hw0
  · refine ⟨1, mem_insert_iff.2 (Or.inl (inf_eq_left.2 fun l hl ↦ ?_))⟩
    simpa [Subgroup.smul_def] using hu ⟨l, hl⟩
  have hws : ‖w‖⁻¹ • w ∈ S := ⟨W.smul_mem _ hw, by simp [norm_smul, hw0]⟩
  obtain ⟨l, hl⟩ := hSt _ hws
  refine ⟨l, mem_insert_of_mem _ (Finset.mem_coe.2 ?_)⟩
  rwa [inf_stabilizer_smul_add_eq hu l w (inv_ne_zero (norm_ne_zero_iff.2 hw0))]

include I in
/-- **A linear action of a compact Lie group has finitely many orbit types.** Let a compact Lie
group `K` act smoothly by additive, hence linear, maps on a finite-dimensional real vector space
`V`. There is a
finite set of subgroups of `K` such that every orbit contains a point whose stabilizer lies in
it. So the stabilizers `K_v`, `v ∈ V`, fall into finitely many conjugacy classes. -/
theorem exists_finite_forall_exists_stabilizer_smul_mem [CompactSpace K] :
    ∃ t : Set (Subgroup K), t.Finite ∧ ∀ v : V, ∃ k : K, stabilizer K (k • v) ∈ t := by
  obtain ⟨t, ht, h⟩ := exists_finite_inf_stabilizer (I := I) (V := V) (⊤ : Subgroup K)
    (by simpa only [Subgroup.coe_top] using isCompact_univ (X := K))
  refine ⟨t, ht, fun v ↦ ?_⟩
  obtain ⟨l, hl⟩ := h v
  exact ⟨l, by rwa [top_inf_eq] at hl⟩

end TauCeti
