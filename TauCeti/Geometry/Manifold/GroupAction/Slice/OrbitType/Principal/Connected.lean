/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal

import TauCeti.Analysis.Normed.Module.CompactGroupAction
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Lie.Subgroup.Stabilizer.Compact
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The principal orbit type theorem: principal stabilizers and connectedness

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. The principal points of the action, near which the orbit type is
constant, form a dense open set (`ProperSMul.dense_principalPoints`). This file proves the second
half of the principal orbit type theorem: if the orbit space `M / G` is connected, all principal
points have the same orbit type `(H)`, the stabilizer of every point contains a conjugate of `H`,
and the principal orbits form a connected subset of `M / G`.

* **The principal orbits.** If `M / G` is preconnected, the orbits of the principal points form a
  preconnected subset of it (`ProperSMul.isPreconnected_image_quotientMk_principalPoints`), any two
  principal points have conjugate stabilizers
  (`ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints`), and if `G` is connected as
  well, the principal points form a preconnected set (`ProperSMul.isPreconnected_principalPoints`).
* **Principal stabilizers.** A subgroup `H` of `G` is a *principal stabilizer*
  (`TauCeti.MulAction.IsPrincipalStabilizer`) if it is the stabilizer of a point and the stabilizer
  of every point contains a conjugate of `H`: its orbit type `(H)` is the smallest one. If `M / G`
  is preconnected, a point is principal exactly when its stabilizer is a principal stabilizer
  (`ProperSMul.mem_principalPoints_iff_isPrincipalStabilizer`). Hence if `M / G` is connected, a
  principal stabilizer exists (`ProperSMul.exists_isPrincipalStabilizer`); it is unique up to
  conjugacy, as it is compact (`TauCeti.MulAction.IsPrincipalStabilizer.exists_map_conj_eq`).
* **The principal orbit type.** If `M / G` is preconnected, the set `M_(H)` of points whose
  stabilizer is conjugate to a principal stabilizer `H` is the set of principal points
  (`TauCeti.MulAction.IsPrincipalStabilizer.setOf_exists_stabilizer_smul_eq_eq_principalPoints`),
  so it is open and dense, and connected if `G` is connected.

**Proof.** Let `P` be the set of principal points. The heart of the proof is local: every open
invariant neighbourhood of a point `x` contains an open invariant neighbourhood `U` of `x` such
that the orbits through `U ∩ P` form a preconnected set. This is proved by well-founded induction
on the orbit type of `x` (`TauCeti.Lie.wellFounded_exists_stabilizer_smul_lt`). Let `K = G_x`. The
slice theorem identifies an open invariant neighbourhood of the orbit of `x` with `G ×_K W₀`, for a
linear representation `V` of the compact group `K` and an open `K`-invariant neighbourhood `W₀` of
`0` in `V`, the point `[g, v]` having stabilizer `g K_v g⁻¹`
(`ProperSMul.exists_openPartialHomeomorph_liftRightTranslation`). Take for `U` the image of
`G ×_K W` for a small convex `K`-invariant neighbourhood `W ⊆ W₀` of `0`.

* If `K` acts trivially on `V`, all points of `U` have the orbit type of `x`, and `U ⊆ P`.
* Otherwise the fixed vectors `V^K` have empty interior. The points of `U` of the orbit type of
  `x` are the classes `[g, v]` with `v ∈ W ∩ V^K`, which are limits of points with smaller
  stabilizers, so none of them is principal (`ProperSMul.mem_principalPoints_iff`). The points of
  `W` not fixed by `K` are the translates of a preconnected set `D`: all of them if `V^K` has
  codimension at least two, as removing `V^K` from `W` leaves a preconnected set
  (`Convex.isPreconnected_sdiff_of_one_lt_codim`), and one of the two half-spaces of `W` in
  codimension one, as some element of `K` acts by `-1` on the line `V / V^K`
  (`TauCeti.exists_forall_apply_smul_eq_neg`). So the orbits through `U ∩ P` lie among the orbits
  through the image of `D`, which have smaller orbit type; they are dense among them since `P` is
  dense, and near each of them they form a preconnected set by the induction hypothesis. A dense
  subset of a preconnected set whose traces near every point are preconnected is preconnected
  (`IsPreconnected.of_subset_closure_of_isPreconnected_inter`).

So every orbit has arbitrarily small neighbourhoods in `M / G` in which the principal orbits form a
preconnected set (`ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints`).
If `M / G` is preconnected, the same argument, applied to the whole orbit space, shows that the
orbits through `P` form a preconnected set. The orbit type is locally constant on them, so it is
constant on `P` (`TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected_image`). The
stabilizer `H` of a principal point is then principal, as every stabilizer contains the stabilizer
of some principal point (`ProperSMul.exists_mem_principalPoints_stabilizer_le`). If `G` is
connected, `P` is the preimage of a preconnected set of orbits under the open quotient map, whose
fibres are the connected orbits
(`IsOpenMap.isPreconnected_preimage`).

Lerman, Meinrenken, Tolman and Woodward use the principal orbit type, in its infinitesimal form,
in their proof of Kirwan's convexity theorem for a compact connected group: a momentum map has
constant rank on it, and they use that it is open, dense and connected and that its orbit space is
connected.

## Main results

* `ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints`: every orbit has
  arbitrarily small neighbourhoods in the orbit space in which the principal orbits form a
  preconnected set.
* `ProperSMul.isPreconnected_image_quotientMk_principalPoints`: the principal orbits form a
  preconnected subset of a preconnected orbit space.
* `ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints`: on a preconnected orbit space, the
  orbit type is constant on the principal points.
* `ProperSMul.isPreconnected_principalPoints`: for a connected group and a preconnected orbit
  space, the principal points form a preconnected set.
* `ProperSMul.mem_principalPoints_iff_isPrincipalStabilizer`: on a preconnected orbit space, a
  point is principal exactly when its stabilizer is a principal stabilizer.
* `ProperSMul.exists_isPrincipalStabilizer`: principal stabilizers exist on a connected orbit
  space.
* `TauCeti.MulAction.IsPrincipalStabilizer.setOf_exists_stabilizer_smul_eq_eq_principalPoints`:
  on a preconnected orbit space, the principal orbit type is the set of principal points.
* `TauCeti.MulAction.IsPrincipalStabilizer.isConnected_setOf_exists_stabilizer_smul_eq`: for a
  connected group and a preconnected orbit space, the principal orbit type is connected.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  Section 3 (the principal orbit type theorem for compact groups).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Section 2.8
  (the principal orbit type theorem for proper actions).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Proposition 2.6 and the proof of Lemma 3.8.
-/

public section

open Function Set Filter Manifold MulAction Module TauCeti.MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### The linear model -/

section Linear

variable {K V : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction K V]
  [ContinuousSMul K V]

/-- **Small invariant convex neighbourhoods of `0` in a linear model.** Let a compact group `K`
act continuously on `V` by additive maps, hence linearly. Every neighbourhood of `0` contains a
convex open neighbourhood `W` of `0` whose points not fixed by `K` are the translates of the
points of a preconnected set `D` of such points, and either `K` fixes `W` pointwise or the
non-fixed points are dense in `W`. If the fixed vectors have codimension at least two, `D` is the
set of all non-fixed points of `W`; in codimension one it is the half of them on which a linear
form with kernel the fixed vectors is positive, and some element of `K` exchanges the halves. -/
private theorem exists_convex_forall_exists_smul_mem {N : Set V} (hN : N ∈ 𝓝 (0 : V)) :
    ∃ W : Set V, IsOpen W ∧ Convex ℝ W ∧ (0 : V) ∈ W ∧ W ⊆ N ∧
      ((∀ v ∈ W, ∀ k : K, k • v = v) ∨ ∀ v ∈ W, v ∈ closure {v | v ∈ W ∧ ∃ k : K, k • v ≠ v}) ∧
      ∃ D ⊆ {v | v ∈ W ∧ ∃ k : K, k • v ≠ v}, IsPreconnected D ∧
        ∀ v ∈ W, (∃ k : K, k • v ≠ v) → ∃ k : K, k • v ∈ D := by
  have := ContinuousConstSMul.smulCommClass_real K V
  obtain ⟨W, ⟨hWo, hWc, hW0, hWK⟩, hWN⟩ :=
    (nhds_basis_isOpen_convex_forall_smul_mem (K := K) fun k ↦ smul_zero k).mem_iff.1 hN
  -- The fixed vectors form a subspace `F`. Unless it is everything, it has empty interior, and the
  -- non-fixed points are dense.
  set F : Submodule ℝ V := (Representation.ofDistribMulAction ℝ K V).invariants
  have hF (v : V) : v ∈ F ↔ ∀ k : K, k • v = v := by simp [F, Representation.mem_invariants]
  have hnF (v : V) : v ∉ F ↔ ∃ k : K, k • v ≠ v := by simp [hF]
  have hfix : (∀ v ∈ W, ∀ k : K, k • v = v) ∨
      ∀ v ∈ W, v ∈ closure {v | v ∈ W ∧ ∃ k : K, k • v ≠ v} := by
    by_cases hFtop : F = ⊤
    · exact .inl fun v _ ↦ (hF v).1 (hFtop ▸ Submodule.mem_top)
    have hd : Dense (F : Set V)ᶜ := by
      rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
      exact fun hne ↦ hFtop (Submodule.eq_top_of_nonempty_interior' F hne)
    refine .inr fun v hv ↦ closure_mono ?_ (hd.open_subset_closure_inter hWo hv)
    exact fun w hw ↦ ⟨hw.1, (hnF w).1 hw.2⟩
  refine ⟨W, hWo, hWc, hW0, hWN, hfix, ?_⟩
  rcases Nat.lt_or_ge 1 (finrank ℝ (V ⧸ F)) with h2 | h1
  · -- Codimension at least two: all non-fixed points of `W`.
    refine ⟨W \ F, fun v hv ↦ ⟨hv.1, (hnF v).1 hv.2⟩, hWc.isPreconnected_sdiff_of_one_lt_codim hWo
      (by exact_mod_cast (finrank_eq_rank ℝ (V ⧸ F)) ▸ (Nat.one_lt_cast.2 h2)),
      fun v hv hvF ↦ ⟨1, by simpa using ⟨hv, (hnF v).2 hvF⟩⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1
  · -- Codimension zero: every vector is fixed.
    have hFtop : F = ⊤ := Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 h0)
    exact ⟨∅, empty_subset _, isPreconnected_empty,
      fun v _ hv ↦ ((hnF v).2 hv (hFtop ▸ Submodule.mem_top)).elim⟩
  -- Codimension one: `F` is the kernel of a linear form `ℓ`, and the non-fixed points of `W` are
  -- the convex half `D` on which `ℓ > 0` and its image under an element negating `ℓ`.
  let ℓ : V →ₗ[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq (V ⧸ F) ℝ (h1.trans (finrank_self ℝ).symm)).toLinearMap ∘ₗ F.mkQ
  have hℓ (v : V) : ℓ v = 0 ↔ ∀ k : K, k • v = v := by
    simp [ℓ, Submodule.Quotient.mk_eq_zero, hF]
  obtain ⟨k₀, hk₀⟩ := exists_forall_apply_smul_eq_neg ℓ hℓ
  refine ⟨{v | v ∈ W ∧ 0 < ℓ v}, fun v hv ↦ ⟨hv.1, not_forall.1 fun h ↦ hv.2.ne' ((hℓ v).2 h)⟩,
    (hWc.inter (convex_halfSpace_gt ℓ.isLinear 0)).isPreconnected, fun v hv ⟨k, hk⟩ ↦ ?_⟩
  rcases (show ℓ v ≠ 0 from fun h ↦ hk ((hℓ v).1 h k)).lt_or_gt with hneg | hpos
  · exact ⟨k₀, hWK k₀ v hv, by rw [hk₀]; linarith⟩
  · exact ⟨1, by simpa using hv, by simpa using hpos⟩

end Linear

/-! ### The inductive step on a tube -/

section TubeStep

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] {Z : Type*}
  [TopologicalSpace Z]

/-- **The tube step when `K` fixes the slice.** If every point `ι z` of a preconnected slice `W`
has stabilizer `G_x`, then every point of the open tube `U = G • ι(W)` has the orbit type of `x`
and is a principal point, and the orbits through the principal points of `U` are the orbits through
the preconnected set `ι(W)`. -/
private theorem isPreconnected_image_quotientMk_inter_of_stabilizer_eq {x : M} {ι : Z → M}
    (hι : Continuous ι) {W : Set Z} (hW : IsPreconnected W)
    (hWx : ∀ z ∈ W, stabilizer G (ι z) = stabilizer G x) {U : Set M} (hU : IsOpen U)
    (hUW : ∀ y, y ∈ U ↔ ∃ g : G, ∃ z ∈ W, y = g • ι z) :
    IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)) := by
  have hUP : U ⊆ principalPoints G M := subset_principalPoints_of_isOpen hU fun y hy ↦ by
    obtain ⟨g, z, hz, rfl⟩ := (hUW y).1 hy
    exact ⟨g⁻¹, by rw [inv_smul_smul, hWx z hz]⟩
  have hπU : Quotient.mk (orbitRel G M) '' U = Quotient.mk (orbitRel G M) '' (ι '' W) := by
    refine Subset.antisymm ?_ (image_mono (image_subset_iff.2 fun z hz ↦
      (hUW _).2 ⟨1, z, hz, (one_smul _ _).symm⟩))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, z, hz, rfl⟩ := (hUW y).1 hy
    exact ⟨ι z, mem_image_of_mem ι hz, orbitRel.Quotient.quotient_smul_eq.symm⟩
  rw [inter_eq_left.2 hUP, hπU]
  exact (hW.image ι hι.continuousOn).image _ continuous_quot_mk.continuousOn

variable [ContinuousConstSMul G M]

/-- **The inductive step on a tube.** Let `K = G_x`, and let `U = G • ι(W)` be an open set swept out
by a continuous `K`-equivariant map `ι : Z → M` on a preconnected set `W`, with `G_(ι z) = K_z` on
`W`. Suppose that the principal points are dense and that none of them is a limit of points with
strictly smaller stabilizers. Suppose that the points of `W` not fixed by `K` are the translates of
a preconnected set `D` of such points, and that either `K` fixes `W` pointwise or the non-fixed
points are dense in `W`. If every point of smaller orbit type than `x` has arbitrarily small open
invariant neighbourhoods whose principal points form a preconnected set of orbits, then the
principal points of `U` form a preconnected set of orbits.

If `K` fixes `W`, all points of `U` have the orbit type of `x` and are principal. Otherwise no
principal point of `U` has the orbit type of `x`, so its orbit is among the orbits through the
preconnected set `ι(D)` of points of smaller orbit type; the principal orbits are dense among these,
and preconnected near each of them by the hypothesis on smaller orbit types. -/
private theorem isPreconnected_image_quotientMk_inter_of_tube {x : M}
    [MulAction (stabilizer G x) Z] (hPd : Dense (principalPoints G M))
    (hmin : ∀ y ∈ principalPoints G M, ∀ᶠ z in 𝓝 y, ¬stabilizer G z < stabilizer G y)
    (ih : ∀ y : M, (∃ g : G, stabilizer G (g • y) < stabilizer G x) → ∀ N : Set M, IsOpen N →
      (∀ g : G, ∀ y ∈ N, g • y ∈ N) → y ∈ N → ∃ U : Set M, IsOpen U ∧
        (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧ y ∈ U ∧ U ⊆ N ∧
        IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)))
    (ι : Z →ₑ[((↑) : stabilizer G x → G)] M) (hι : Continuous ι) {W : Set Z}
    (hW : IsPreconnected W)
    (hstab : ∀ z ∈ W,
      stabilizer G (ι z) = (stabilizer (stabilizer G x) z).map (stabilizer G x).subtype)
    (hfix : (∀ z ∈ W, ∀ k : stabilizer G x, k • z = z) ∨
      ∀ z ∈ W, z ∈ closure {z | z ∈ W ∧ ∃ k : stabilizer G x, k • z ≠ z})
    {D : Set Z} (hDW : D ⊆ {z | z ∈ W ∧ ∃ k : stabilizer G x, k • z ≠ z})
    (hD : IsPreconnected D)
    (hDcov : ∀ z ∈ W, (∃ k : stabilizer G x, k • z ≠ z) → ∃ k : stabilizer G x, k • z ∈ D)
    {U : Set M} (hU : IsOpen U) (hUW : ∀ y, y ∈ U ↔ ∃ g : G, ∃ z ∈ W, y = g • ι z) :
    IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)) := by
  set π := Quotient.mk (orbitRel G M)
  have hπ : IsOpenQuotientMap π := isOpenQuotientMap_quotientMk
  have hπs (g : G) (y : M) : π (g • y) = π y := orbitRel.Quotient.quotient_smul_eq
  have hιU {z : Z} (hz : z ∈ W) : ι z ∈ U := (hUW _).2 ⟨1, z, hz, (one_smul _ _).symm⟩
  have hUG (g : G) (y : M) (hy : y ∈ U) : g • y ∈ U := by
    obtain ⟨g', z, hz, rfl⟩ := (hUW y).1 hy
    exact (hUW _).2 ⟨g * g', z, hz, (mul_smul _ _ _).symm⟩
  -- The points `ι z` with `z` fixed by `K` have stabilizer `K`, the others a smaller one.
  have heq {z : Z} (hz : z ∈ W) (hzf : ∀ k : stabilizer G x, k • z = z) :
      stabilizer G (ι z) = stabilizer G x := by
    rw [hstab z hz, Subgroup.map_subtype_stabilizer_eq_self_iff.2 hzf]
  have hlt {z : Z} (hz : z ∈ W) (hzf : ∃ k : stabilizer G x, k • z ≠ z) :
      stabilizer G (ι z) < stabilizer G x :=
    hstab z hz ▸ Subgroup.map_subtype_stabilizer_lt_self_iff.2 hzf
  rcases hfix with hfix | hfix
  · exact isPreconnected_image_quotientMk_inter_of_stabilizer_eq hι hW
      (fun z hz ↦ heq hz (hfix z hz)) hU hUW
  refine ((hD.image ι hι.continuousOn).image π hπ.continuous.continuousOn
    ).of_subset_closure_of_isPreconnected_inter ?_ ?_ ?_
  · -- Every orbit through a principal point of `U` meets `ι(D)`: the point is a translate of a
    -- point `ι z`, and if `z` were fixed by `K`, the principal point `ι z` of stabilizer `K` would
    -- be a limit of points `ι z'` with smaller stabilizers.
    rintro _ ⟨y, ⟨hyU, hyP⟩, rfl⟩
    obtain ⟨g, z, hz, rfl⟩ := (hUW y).1 hyU
    by_cases hzf : ∃ k : stabilizer G x, k • z ≠ z
    · obtain ⟨k, hk⟩ := hDcov z hz hzf
      exact ⟨ι (k • z), mem_image_of_mem ι hk, by rw [map_smulₛₗ, hπs, hπs]⟩
    push Not at hzf
    have hfr : ∃ᶠ y in 𝓝 (ι z), stabilizer G y < stabilizer G (ι z) :=
      (hι.tendsto z).frequently ((mem_closure_iff_frequently.1 (hfix z hz)).mono fun z' hz' ↦
        (hlt hz'.1 hz'.2).trans_eq (heq hz hzf).symm)
    obtain ⟨_, hnlt, hlt'⟩ :=
      ((hmin _ ((smul_mem_principalPoints_iff g).1 hyP)).and_frequently hfr).exists
    exact (hnlt hlt').elim
  · -- The orbits through `ι(D) ⊆ U` are limits of principal orbits through `U`, as the principal
    -- points are dense.
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact image_closure_subset_closure_image hπ.continuous
      (mem_image_of_mem π (hPd.open_subset_closure_inter hU (hιU (hDW hz).1)))
  · -- Near an orbit through `ι(D)`, of smaller orbit type, use the hypothesis.
    rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, -⟩
    obtain ⟨U', hU', hU'G, hzU', hU'U, hpre⟩ :=
      ih (ι z) ⟨1, by rw [one_smul]; exact hlt (hDW hz).1 (hDW hz).2⟩ U hU hUG (hιU (hDW hz).1)
    refine ⟨π '' U', hπ.isOpenMap.image_mem_nhds (hU'.mem_nhds hzU'), ?_⟩
    -- `U'` is invariant, so it is the preimage of its set of orbits.
    rwa [← image_preimage_inter, isInvariantBlock_iff_preimage_image_quotientMk.1
      fun g ↦ smul_set_subset_iff.2 (hU'G g), ← inter_assoc, inter_eq_left.2 hU'U]

end TubeStep

/-! ### The principal orbits form a preconnected set -/

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {HM : Type*} [TopologicalSpace HM] {I' : ModelWithCorners ℝ E' HM} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- **Principal points near a point form a preconnected set of orbits.** For a proper smooth
action of a finite-dimensional real Lie group on a manifold without boundary, every open invariant
neighbourhood `N` of a point `x` contains an open invariant neighbourhood `U` of `x` such that the
orbits through the principal points of `U` form a preconnected set.

The proof is by well-founded induction on the orbit type of `x`, on a tube `G • ι(W)` around the
orbit of `x` given by the slice theorem, with `W` a small convex neighbourhood of `0` in the linear
slice. -/
private theorem exists_isOpen_isPreconnected_image_quotientMk_inter (x : M) :
    ∀ N : Set M, IsOpen N → (∀ g : G, ∀ y ∈ N, g • y ∈ N) → x ∈ N →
      ∃ U : Set M, IsOpen U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧ x ∈ U ∧ U ⊆ N ∧
        IsPreconnected (Quotient.mk (orbitRel G M) '' (U ∩ principalPoints G M)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  induction x using (Lie.wellFounded_exists_stabilizer_smul_lt I (G := G) (M := M)
    ProperSMul.isCompact_stabilizer).induction with
  | _ x ih =>
  intro N hN hNG hxN
  -- The tube `G ×_K W ≅ G • ι(W)` around the orbit of `x`, for the compact group `K = G_x`.
  have : CompactSpace (stabilizer G x) :=
    isCompact_iff_compactSpace.1 (ProperSMul.isCompact_stabilizer x)
  obtain ⟨V, _, _, ι, W, e, hι, hι0, hW, h0W, -, he, hes, -⟩ :=
    ProperSMul.exists_openPartialHomeomorph_liftRightTranslation I I' (G := G) x
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι) {y | ∃ g, ∃ v ∈ W,
      y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) v} :=
    he ▸ hes ▸ e.injOn
  -- A small convex slice `W₁ ⊆ W ∩ ι⁻¹(N)`, sweeping out the open invariant set
  -- `U = G • ι(W₁) ⊆ N`.
  obtain ⟨W₁, hW₁, hW₁c, h0W₁, hW₁N, hfix, D, hDW, hD, hDcov⟩ :=
    exists_convex_forall_exists_smul_mem (K := stabilizer G x)
      (inter_mem (hW.mem_nhds h0W) (hι.continuousAt.preimage_mem_nhds (hN.mem_nhds (by
        rwa [hι0]))))
  have hU := ι.isOpen_setOf_exists_eq_smul_of_tube e hW₁
    (by rw [hes]; exact fun _ ⟨g, v, hv, hy⟩ ↦ ⟨g, v, (hW₁N hv).1, hy⟩) fun _ _ ↦ congrFun he _
  refine ⟨_, hU, fun g y ⟨g', v, hv, hy⟩ ↦ ⟨g * g', v, hv, by rw [hy, mul_smul]⟩,
    ⟨1, 0, h0W₁, by rw [one_smul, hι0]⟩,
    fun y ⟨g, v, hv, hy⟩ ↦ by rw [hy]; exact hNG g _ (hW₁N hv).2,
    isPreconnected_image_quotientMk_inter_of_tube (ProperSMul.dense_principalPoints I I')
      (fun y hy ↦ (ProperSMul.mem_principalPoints_iff I I').1 hy) ih ι hι hW₁c.isPreconnected
      (fun v hv ↦ BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj (hW₁N hv).1)
      hfix hDW hD hDcov hU fun y ↦ Iff.rfl⟩

include I I' in
/-- **The principal orbits are locally preconnected.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary, every orbit has arbitrarily small
neighbourhoods in the orbit space in which the principal orbits form a preconnected set. -/
theorem _root_.ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints
    (x : M) {O : Set (orbitRel.Quotient G M)} (hO : O ∈ 𝓝 (Quotient.mk (orbitRel G M) x)) :
    ∃ U ∈ 𝓝 (Quotient.mk (orbitRel G M) x), U ⊆ O ∧
      IsPreconnected (U ∩ Quotient.mk (orbitRel G M) '' principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ : IsOpenQuotientMap (Quotient.mk (orbitRel G M)) := isOpenQuotientMap_quotientMk
  obtain ⟨U, hU, hUG, hxU, hUO, hpre⟩ := exists_isOpen_isPreconnected_image_quotientMk_inter I I'
    (G := G) x _ (isOpen_interior.preimage hπ.continuous)
    (fun g y hy ↦ by rwa [mem_preimage, Quotient.sound (mem_orbit y g)])
    (mem_interior_iff_mem_nhds.2 hO)
  -- `U` is invariant, so it is the preimage of its set of orbits.
  exact ⟨_, hπ.isOpenMap.image_mem_nhds (hU.mem_nhds hxU),
    image_subset_iff.2 fun y hy ↦ interior_subset (s := O) (hUO hy), by
    rwa [← image_preimage_inter, isInvariantBlock_iff_preimage_image_quotientMk.1
      fun g ↦ smul_set_subset_iff.2 (hUG g)]⟩

include I I' in
/-- **The principal orbits form a preconnected set.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space,
the orbits through the principal points form a preconnected set: they are dense in the orbit
space, and near every orbit they form a preconnected set. -/
theorem _root_.ProperSMul.isPreconnected_image_quotientMk_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] :
    IsPreconnected (Quotient.mk (orbitRel G M) '' principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ : IsOpenQuotientMap (Quotient.mk (orbitRel G M)) := isOpenQuotientMap_quotientMk
  refine isPreconnected_univ.of_subset_closure_of_isPreconnected_inter (subset_univ _)
    (fun q _ ↦ hπ.surjective.denseRange.dense_image hπ.continuous
      (ProperSMul.dense_principalPoints I I' (G := G)) q) fun q _ ↦ ?_
  obtain ⟨y, rfl⟩ := hπ.surjective q
  obtain ⟨U, hU, -, hUc⟩ :=
    ProperSMul.exists_mem_nhds_subset_isPreconnected_inter_image_principalPoints I I' (G := G) y
      univ_mem
  exact ⟨U, hU, hUc⟩

include I I' in
/-- **The orbit type is constant on the principal points.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space,
any two principal points have conjugate stabilizers, since the principal orbits form a
preconnected set (`TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected_image`). -/
theorem _root_.ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] {x y : M} (hx : x ∈ principalPoints G M)
    (hy : y ∈ principalPoints G M) : ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact exists_stabilizer_smul_eq_of_isPreconnected_image
    (ProperSMul.isPreconnected_image_quotientMk_principalPoints I I') subset_rfl hx hy

include I I' in
/-- **The principal points of a connected group form a preconnected set.** For a proper smooth
action of a connected finite-dimensional real Lie group on a manifold without boundary with
preconnected orbit space, the principal points form a preconnected set: they are the preimage of
the preconnected set of principal orbits under the open quotient map, whose fibres are the
connected orbits. -/
theorem _root_.ProperSMul.isPreconnected_principalPoints
    [PreconnectedSpace (orbitRel.Quotient G M)] [PreconnectedSpace G] :
    IsPreconnected (principalPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ : IsOpenQuotientMap (Quotient.mk (orbitRel G M)) := isOpenQuotientMap_quotientMk
  -- The principal points are invariant, so they are the preimage of their set of orbits.
  rw [← isInvariantBlock_iff_preimage_image_quotientMk.1 fun g ↦
    smul_set_subset_iff.2 fun y hy ↦ (smul_mem_principalPoints_iff g).2 hy]
  refine hπ.isOpenMap.isPreconnected_preimage (fun q _ ↦ ?_)
    (ProperSMul.isPreconnected_image_quotientMk_principalPoints I I') fun q _ ↦ hπ.surjective q
  obtain ⟨y, rfl⟩ := hπ.surjective q
  have hfib : Quotient.mk (orbitRel G M) ⁻¹' {Quotient.mk (orbitRel G M) y} = orbit G y := by
    ext z
    exact Quotient.eq.trans orbitRel_apply
  rw [hfib]
  exact isPreconnected_range (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • y)

include I I' in
/-- **Principal points are the points with a principal stabilizer.** For a proper smooth action of
a finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space,
a point is principal exactly when its stabilizer is a principal stabilizer. The stabilizer of a
principal point is contained, up to conjugacy, in every stabilizer, since every stabilizer contains
the stabilizer of some principal point, which is conjugate to it. Conversely, the points whose
stabilizer is conjugate to a principal stabilizer form an open set, so they are principal. -/
theorem _root_.ProperSMul.mem_principalPoints_iff_isPrincipalStabilizer
    [PreconnectedSpace (orbitRel.Quotient G M)] {x : M} :
    x ∈ principalPoints G M ↔ IsPrincipalStabilizer G M (stabilizer G x) := by
  refine ⟨fun hx ↦ ⟨⟨x, rfl⟩, fun y ↦ ?_⟩, fun hx ↦ ?_⟩
  · obtain ⟨z, -, hz, hzy⟩ :=
      ProperSMul.exists_mem_principalPoints_stabilizer_le I I' (G := G) y univ_mem
    obtain ⟨g, hg⟩ := ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints I I' hx hz
    refine ⟨g, ?_⟩
    rw [← hg, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono hzy
  · exact subset_principalPoints_of_isOpen (hx.isOpen_setOf_exists_stabilizer_smul_eq I I')
      (fun _ hy ↦ hy) ⟨1, by rw [one_smul]⟩

include I I' in
/-- **Principal stabilizers exist.** For a proper smooth action of a finite-dimensional real Lie
group on a manifold without boundary with connected orbit space, some subgroup is a principal
stabilizer, for instance the stabilizer of any principal point
(`ProperSMul.mem_principalPoints_iff_isPrincipalStabilizer`). -/
theorem _root_.ProperSMul.exists_isPrincipalStabilizer [ConnectedSpace (orbitRel.Quotient G M)] :
    ∃ H : Subgroup G, IsPrincipalStabilizer G M H := by
  have : Nonempty M := (nonempty_quotient_iff (orbitRel G M)).1 inferInstance
  obtain ⟨x, hx⟩ := (ProperSMul.dense_principalPoints I I' (G := G) (M := M)).nonempty
  exact ⟨_, (ProperSMul.mem_principalPoints_iff_isPrincipalStabilizer I I').1 hx⟩

end Proper

end TauCeti

/-! ### The principal orbit type -/

namespace TauCeti.MulAction.IsPrincipalStabilizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {HM : Type*} [TopologicalSpace HM] {I' : ModelWithCorners ℝ E' HM} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [PreconnectedSpace (orbitRel.Quotient G M)]
  {H : Subgroup G}

variable (I I')

include I I' in
/-- **The principal orbit type is the set of principal points.** For a proper smooth action of a
finite-dimensional real Lie group on a manifold without boundary with preconnected orbit space, the
points whose stabilizer is conjugate to a principal stabilizer are the principal points. -/
theorem setOf_exists_stabilizer_smul_eq_eq_principalPoints (hH : IsPrincipalStabilizer G M H) :
    {x : M | ∃ g : G, stabilizer G (g • x) = H} = principalPoints G M := by
  have hsub : {x : M | ∃ g : G, stabilizer G (g • x) = H} ⊆ principalPoints G M :=
    subset_principalPoints_of_isOpen (hH.isOpen_setOf_exists_stabilizer_smul_eq I I') fun _ h ↦ h
  refine hsub.antisymm fun x hx ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hH.exists_stabilizer_eq
  obtain ⟨g, hg⟩ := ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints I I'
    (hsub ⟨1, by rw [one_smul, hx₀]⟩) hx
  exact ⟨g, hg.trans hx₀⟩

include I I' in
/-- **The principal orbit type is dense.** For a proper smooth action of a finite-dimensional real
Lie group on a manifold without boundary with preconnected orbit space, the points whose stabilizer
is conjugate to a principal stabilizer form a dense set. -/
theorem dense_setOf_exists_stabilizer_smul_eq (hH : IsPrincipalStabilizer G M H) :
    Dense {x : M | ∃ g : G, stabilizer G (g • x) = H} := by
  rw [hH.setOf_exists_stabilizer_smul_eq_eq_principalPoints I I']
  exact ProperSMul.dense_principalPoints I I'

include I I' in
/-- **The principal orbit type of a connected group is connected.** For a proper smooth action of
a connected finite-dimensional real Lie group on a manifold without boundary with preconnected
orbit space, the points whose stabilizer is conjugate to a principal stabilizer form a connected
set. -/
theorem isConnected_setOf_exists_stabilizer_smul_eq [PreconnectedSpace G]
    (hH : IsPrincipalStabilizer G M H) :
    IsConnected {x : M | ∃ g : G, stabilizer G (g • x) = H} := by
  obtain ⟨x₀, hx₀⟩ := hH.exists_stabilizer_eq
  refine ⟨⟨x₀, 1, by rw [one_smul, hx₀]⟩, ?_⟩
  rw [hH.setOf_exists_stabilizer_smul_eq_eq_principalPoints I I']
  exact ProperSMul.isPreconnected_principalPoints I I'

end TauCeti.MulAction.IsPrincipalStabilizer
