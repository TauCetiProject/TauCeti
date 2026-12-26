/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.DescendingChain
import TauCeti.Geometry.Lie.Subgroup.Stabilizer.Compact
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Principal points of proper actions are open and dense

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
manifold `M` without boundary. A *principal point* is a point `x` near which the orbit type is
constant: every point near `x` has a stabilizer conjugate to `G_x`
(`TauCeti.MulAction.principalPoints`). This file proves the first half of the principal orbit type
theorem: the principal points form a dense open `G`-invariant subset of `M`
(`ProperSMul.dense_principalPoints`, with `TauCeti.MulAction.isOpen_principalPoints` and
`TauCeti.MulAction.smul_mem_principalPoints_iff`). It also shows that the stabilizer of a principal
point acts trivially on the normal space of its orbit.

* **Principal points are the points of locally minimal stabilizer.** A point `x` is principal
  exactly when no point near `x` has a stabilizer strictly contained in `G_x`
  (`ProperSMul.mem_principalPoints_iff`). Near `x` every stabilizer is conjugate to a subgroup of
  `G_x`, by an element moving the point into any prescribed neighbourhood of `x`
  (`ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le`); if none of these
  subgroups is proper, they are all of `G_x`. Conversely a stabilizer `G_y ⊊ G_x` conjugate to
  `G_x` would make the compact group `G_x` conjugate to a proper subgroup of itself, which is
  impossible (`TauCeti.Lie.map_conj_eq_of_le_map_conj`). This direction holds for proper actions
  on any topological space (`ProperSMul.eventually_not_stabilizer_lt_of_mem_principalPoints`).
* **The stabilizer of a principal point acts trivially on its slice.** If near `z₀` a map
  `ψ : Z → M` from a `G_x`-space with `ψ z → x` has `G_{ψ z} = (G_x)_z`, as a slice through `x`
  has, then `G_x` fixes the points near `z₀`, since `(G_x)_z ≤ G_x` is not strictly smaller
  (`ProperSMul.eventually_mem_fixedPoints_of_mem_principalPoints`, again for proper actions on any
  topological space). For the linear slice of the slice theorem, a complement of the orbit tangent
  space `𝔤 · x` in `T_x M`, `G_x` therefore acts trivially on `T_x M ⧸ 𝔤 · x`
  (`ProperSMul.tangentRepresentation_sub_mem_orbitTangent_of_mem_principalPoints`).
* **Density.** Every nonempty open set `O` contains a point whose stabilizer is minimal among the
  stabilizers of the points of `O`, because the compact subgroups of `G` satisfy the descending
  chain condition (`ModelWithCorners.wellFoundedLT_isCompact`). By the first item such a point is
  principal.
* **Principal points with stabilizer contained in `G_x` lie arbitrarily close to `x`.** Every
  neighbourhood of every point `x` contains a principal point whose stabilizer is contained in
  `G_x`
  (`ProperSMul.exists_mem_principalPoints_stabilizer_le`).
* **The principal orbit type is open.** For a principal stabilizer `H`
  (`TauCeti.MulAction.IsPrincipalStabilizer`), the points whose stabilizer is conjugate to `H` form
  an open set (`TauCeti.MulAction.IsPrincipalStabilizer.isOpen_setOf_exists_stabilizer_smul_eq`):
  near such a point `x` every stabilizer is subconjugate to `G_x`, hence to `H`, and a compact
  principal stabilizer is the stabilizer of every point whose stabilizer it contains
  (`TauCeti.MulAction.IsPrincipalStabilizer.stabilizer_eq_of_le`).
* **The slice representation at a principal point is trivial.** The points of a slice at a principal
  point `x` have stabilizer `G_x` near `x`, so `G_x` fixes the tangent space of the slice pointwise
  (`ProperSMul.exists_isCompl_orbitTangent_forall_mfderiv_smul_eq`) and acts trivially on the normal
  space of the orbit (`ProperSMul.exists_mem_orbitTangent_mfderiv_smul_eq_add`).

The second half of the principal orbit type theorem, that on a manifold with connected orbit space
all principal points have conjugate stabilizers and the principal points have connected orbit
space, is `ProperSMul.exists_stabilizer_smul_eq_of_mem_principalPoints` and
`ProperSMul.isPreconnected_image_quotientMk_principalPoints`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal.Connected`. On a connected set of
principal points the stabilizers are all conjugate
(`TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected`).

## Main results

* `ProperSMul.mem_principalPoints_iff`: a point is principal exactly when no nearby point has a
  strictly smaller stabilizer.
* `ProperSMul.tangentRepresentation_sub_mem_orbitTangent_of_mem_principalPoints`: the stabilizer
  of a principal point acts trivially on the normal space of its orbit.
* `ProperSMul.dense_principalPoints`: the principal points are dense.
* `ProperSMul.exists_mem_principalPoints_stabilizer_le`: every point `x` has principal points
  with stabilizers contained in `G_x` arbitrarily close to it.
* `TauCeti.MulAction.IsPrincipalStabilizer.isOpen_setOf_exists_stabilizer_smul_eq`: the points
  whose stabilizer is conjugate to a principal stabilizer form an open set.
* `ProperSMul.exists_isCompl_orbitTangent_forall_mfderiv_smul_eq`,
  `ProperSMul.exists_mem_orbitTangent_mfderiv_smul_eq_add`: the stabilizer of a principal point
  acts trivially on the normal space of its orbit.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter IV, § 3 (principal orbits).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, § 2.8
  (principal orbits of proper actions).
-/

public section

open Filter Set Topology MulAction TauCeti.MulAction
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {M : Type*} [TopologicalSpace M] [MulAction G M] [ProperSMul G M]

variable (I)

include I in
/-- **Near a principal point no stabilizer is strictly smaller.** For a proper action of a
finite-dimensional real Lie group on a topological space, no point near a principal point `x` has a
stabilizer strictly contained in `G_x`. A nearby stabilizer `G_y ⊊ G_x` conjugate to `G_x` would
make the compact group `G_x` conjugate to a proper subgroup of itself. The converse, for smooth
actions on manifolds without boundary, is `ProperSMul.mem_principalPoints_iff`. -/
theorem _root_.ProperSMul.eventually_not_stabilizer_lt_of_mem_principalPoints {x : M}
    (hx : x ∈ principalPoints G M) : ∀ᶠ y in 𝓝 x, ¬stabilizer G y < stabilizer G x := by
  have hK := ProperSMul.isCompact_stabilizer (G := G) x
  filter_upwards [mem_principalPoints.mp hx] with y ⟨g, hg⟩ hlt
  rw [stabilizer_smul_eq_stabilizer_map_conj] at hg
  -- `G_x = g G_y g⁻¹ ≤ g G_x g⁻¹`, so `g G_x g⁻¹ = G_x = g G_y g⁻¹`, and then `G_y = G_x`.
  have hconj := Lie.map_conj_eq_of_le_map_conj (I := I) hK g
    (hg.symm.trans_le (Subgroup.map_mono hlt.le))
  exact hlt.ne (Subgroup.map_injective (MulAut.conj g).injective (hg.trans hconj.symm))

include I in
/-- **Slices through a principal point are fixed by its stabilizer.** For a proper action of a
finite-dimensional real Lie group on a topological space, let `x` be a principal point with
stabilizer `K = G_x`, and `ψ : Z → M` a map from a `K`-space with `ψ z → x` along a filter `l`. If
eventually along `l` the stabilizer of `ψ z` in `G` is the stabilizer `K_z` of `z`, as for a slice
through `x`, then eventually `z` is fixed by `K`: the stabilizer `K_z ≤ K` of a point near `x` is
not strictly smaller than `K`
(`ProperSMul.eventually_not_stabilizer_lt_of_mem_principalPoints`). -/
theorem _root_.ProperSMul.eventually_mem_fixedPoints_of_mem_principalPoints {x : M}
    (hx : x ∈ principalPoints G M) {Z : Type*} [MulAction (stabilizer G x) Z] {ψ : Z → M}
    {l : Filter Z} (hψ : Tendsto ψ l (𝓝 x))
    (hst : ∀ᶠ z in l,
      stabilizer G (ψ z) = (stabilizer (stabilizer G x) z).map (stabilizer G x).subtype) :
    ∀ᶠ z in l, z ∈ fixedPoints (stabilizer G x) Z := by
  filter_upwards [hst,
    hψ.eventually (ProperSMul.eventually_not_stabilizer_lt_of_mem_principalPoints I hx)]
    with z hz hlt
  exact not_exists_not.1 fun h ↦ hlt (hz.trans_lt (Subgroup.map_subtype_stabilizer_lt_self_iff.2 h))

variable [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]

variable (I')

include I I' in
/-- **Principal points are the points of locally minimal stabilizer.** For a proper smooth action
of a finite-dimensional real Lie group, a point `x` is a principal point, near which every
stabilizer is conjugate to `G_x`, exactly when no point near `x` has a stabilizer strictly
contained in `G_x`. -/
theorem _root_.ProperSMul.mem_principalPoints_iff {x : M} :
    x ∈ principalPoints G M ↔ ∀ᶠ y in 𝓝 x, ¬stabilizer G y < stabilizer G x := by
  refine ⟨ProperSMul.eventually_not_stabilizer_lt_of_mem_principalPoints I, fun h ↦ ?_⟩
  -- Near `x`, every stabilizer is conjugate to a subgroup of `G_x` by an element moving the point
  -- to where no stabilizer is strictly smaller than `G_x`.
  obtain ⟨U, hU, hxU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le I I' (G := G) x h
  refine mem_principalPoints.mpr ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  obtain ⟨g, hgN, hle⟩ := hstab y hy
  exact ⟨g, hle.lt_or_eq.resolve_left hgN⟩

include I I' in
/-- **The stabilizer of a principal point acts trivially on the normal space of its orbit.** For a
proper smooth action of a finite-dimensional real Lie group on a finite-dimensional manifold without
boundary, let `x` be a principal point. Then every `k ∈ G_x` acts trivially on `T_x M ⧸ 𝔤 · x`:
`dk_x w - w` lies in the orbit tangent space `𝔤 · x` for every `w ∈ T_x M`.

By the slice theorem, a complement `V` of `𝔤 · x` in `T_x M`, on which `G_x` acts by `k ↦ dk_x`, is
the fibre of a tube `G ×_{G_x} V ≅ G • ι(V)` around the orbit, with `ι 0 = x`. Near `0` the
stabilizer of `ι v` is that of `v`, so `G_x` fixes the points of `V` near `0`
(`ProperSMul.eventually_mem_fixedPoints_of_mem_principalPoints`), hence all of `V`, as it acts
linearly. -/
theorem _root_.ProperSMul.tangentRepresentation_sub_mem_orbitTangent_of_mem_principalPoints
    {x : M} (hx : x ∈ principalPoints G M)
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    (k : stabilizer G x) (w : TangentSpace I' x) :
    tangentRepresentation hd k w - w ∈
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hH : IsClosed (stabilizer G x : Set G) := (ProperSMul.isCompact_stabilizer x).isClosed
  -- The tube `G ×_K V ≅ G • ι(W)` of the slice theorem for `K = G_x`, with `V ⊆ T_x M` a
  -- complement of `𝔤 · x` on which `K` acts by its tangent representation.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) (K := stabilizer G x) hH
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
      I ∞ (stabilizer G x) G := d.contMDiffSMul
  obtain ⟨V, _, _, hVc, hVK, ι, W, Φ, hι, hι0, -, hW, h0W, -, hΦ, hsource, -, -⟩ :=
    ProperSMul.exists_partialDiffeomorph_liftRightTranslation I I' (G := G) x
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι) {y | ∃ g, ∃ v ∈ W,
      y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) v} :=
    hΦ ▸ hsource ▸ Φ.injOn
  -- As `x` is principal, `K` fixes the points of `V` near `0`, hence all of `V`: they span the
  -- `K`-invariant vectors, a subspace with nonempty interior.
  have hfix := ProperSMul.eventually_mem_fixedPoints_of_mem_principalPoints I hx
    (hι.continuous.tendsto' 0 x hι0) (Filter.mem_of_superset (hW.mem_nhds h0W)
      fun v hv ↦ BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj hv)
  have := ContMDiffSMul.continuousSMul
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule))
    (I' := 𝓘(ℝ, V)) (G := stabilizer G x) (M := V) ∞
  have := ContinuousConstSMul.smulCommClass_real (stabilizer G x) V
  have htop := Submodule.eq_top_of_nonempty_interior'
    (Representation.ofDistribMulAction ℝ (stabilizer G x) V).invariants
    ⟨0, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hfix
      fun v hv ↦ Representation.mem_invariants_ofDistribMulAction_iff.2 hv)⟩
  have hV (v : V) : k • v = v :=
    Representation.mem_invariants_ofDistribMulAction_iff.1 (htop ▸ Submodule.mem_top) k
  -- Split `w` along `T_x M = 𝔤 · x ⊕ V`; `dk_x` fixes the component in `V`.
  obtain ⟨o, ho, z, hz, rfl⟩ := Submodule.mem_sup.1 (hVc.sup_eq_top ▸ Submodule.mem_top (x := w))
  have hzk : tangentRepresentation hd k z = z := by
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    rw [tangentRepresentation_apply]
    exact (hVK k v).symm.trans (congrArg V.subtypeL (hV v))
  rw [map_add, hzk, add_sub_add_right_eq_sub]
  exact sub_mem (tangentRepresentation_mem_orbitTangent_fundamental hd k ho) ho

include I I' in
/-- **Principal points of a proper action are dense.** For a proper smooth action of a
finite-dimensional real Lie group on a finite-dimensional manifold without boundary, the points
near which the orbit type is constant are dense. With `TauCeti.MulAction.isOpen_principalPoints`,
they form a dense open set. -/
theorem _root_.ProperSMul.dense_principalPoints : Dense (principalPoints G M) := by
  refine dense_iff_inter_open.mpr fun O hO ⟨x, hx⟩ ↦ ?_
  -- A point of `O` whose stabilizer is minimal among those of the points of `O`, by the
  -- descending chain condition for compact subgroups.
  obtain ⟨-, ⟨y, hyO, rfl⟩, hmin⟩ := (I.wellFoundedLT_isCompact G).has_min
    ((fun y : M ↦ (⟨stabilizer G y, ProperSMul.isCompact_stabilizer y⟩ :
      {K : Subgroup G // IsCompact (K : Set G)})) '' O) ⟨_, x, hx, rfl⟩
  refine ⟨y, hyO, (ProperSMul.mem_principalPoints_iff I I').mpr ?_⟩
  filter_upwards [hO.mem_nhds hyO] with z hz
  exact hmin _ ⟨z, hz, rfl⟩

include I I' in
/-- **Principal points with stabilizer contained in `G_x` lie arbitrarily close to `x`.** For a
proper smooth action of a finite-dimensional real Lie group, every neighbourhood `N` of a point `x`
contains a principal point whose stabilizer is contained in `G_x`. In particular `G_x` contains
some principal stabilizer. -/
theorem _root_.ProperSMul.exists_mem_principalPoints_stabilizer_le (x : M) {N : Set M}
    (hN : N ∈ 𝓝 x) : ∃ y ∈ N, y ∈ principalPoints G M ∧ stabilizer G y ≤ stabilizer G x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨U, hU, hxU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le I I' (G := G) x hN
  -- A principal point of `U` has a translate in `N` with stabilizer contained in `G_x`.
  obtain ⟨z, hzU, hzP⟩ :=
    (ProperSMul.dense_principalPoints I I' (G := G)).inter_open_nonempty U hU ⟨x, hxU⟩
  obtain ⟨g, hgN, hle⟩ := hstab z hzU
  exact ⟨g • z, hgN, (smul_mem_principalPoints_iff g).mpr hzP, hle⟩

include I I' in
/-- **The principal orbit type is open.** For a proper smooth action of a finite-dimensional real
Lie group on a manifold without boundary, the points whose stabilizer is conjugate to a principal
stabilizer `H` form an open set. Near such a point `x`, the stabilizer of every point is
subconjugate to `G_x`, hence to `H`, so it is conjugate to `H`. -/
theorem MulAction.IsPrincipalStabilizer.isOpen_setOf_exists_stabilizer_smul_eq {H : Subgroup G}
    (hH : IsPrincipalStabilizer G M H) :
    IsOpen {x : M | ∃ g : G, stabilizer G (g • x) = H} := by
  obtain ⟨x₁, hx₁⟩ := hH.exists_stabilizer_eq
  have hHc : IsCompact (H : Set G) := hx₁ ▸ ProperSMul.isCompact_stabilizer x₁
  refine isOpen_iff_mem_nhds.2 fun x ⟨g, hg⟩ ↦ ?_
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x]
    with y ⟨a, ha⟩
  -- `G_((g * a) • y) = g G_(a • y) g⁻¹ ≤ g G_x g⁻¹ = H`.
  refine ⟨g * a, hH.stabilizer_eq_of_le I hHc ?_⟩
  rw [← hg, mul_smul, stabilizer_smul_eq_stabilizer_map_conj,
    stabilizer_smul_eq_stabilizer_map_conj g x]
  exact Subgroup.map_mono ha

include I I' in
/-- **The stabilizer of a principal point fixes a complement of its orbit.** Let `x` be a principal
point of a proper smooth action of a finite-dimensional real Lie group. The tangent space at `x` of
the orbit of `x` has a complement in `T_x M` that the tangent maps at `x` of the elements of `G_x`
fix pointwise: the tangent space of a slice, whose points near `x` have stabilizer `G_x`. -/
theorem _root_.ProperSMul.exists_isCompl_orbitTangent_forall_mfderiv_smul_eq {x : M}
    (hx : x ∈ principalPoints G M) :
    ∃ V : Submodule ℝ (TangentSpace I' x),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
        ∀ k ∈ stabilizer G x, ∀ u ∈ V, mfderiv I' I' (fun y : M ↦ k • y) x u = u := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (stabilizer G x : Set G) := (ProperSMul.isCompact_stabilizer x).isClosed
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) (K := stabilizer G x) this
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
      I ∞ (stabilizer G x) G :=
    d.contMDiffSMul
  obtain ⟨V, _, _, hVc, hVK, ι, W, Φ, hι, hι0, -, hW, h0W, -, hΦ, hsource, -, -⟩ :=
    ProperSMul.exists_partialDiffeomorph_liftRightTranslation I I' (G := G) x
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
  let _ := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι) {y | ∃ g, ∃ z ∈ W,
      y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) z} :=
    hΦ ▸ hsource ▸ Φ.injOn
  refine ⟨_, hVc, ?_⟩
  rintro k hk _ ⟨u, rfl⟩
  -- Near `0` the points of the slice have stabilizer `G_x`, so `k` fixes them.
  have hfix : ∀ᶠ u in 𝓝 (0 : V), (⟨k, hk⟩ : stabilizer G x) • u = u := by
    have h : ∀ᶠ y in 𝓝 (ι 0), ¬stabilizer G y < stabilizer G x := by
      rw [hι0]
      exact (ProperSMul.mem_principalPoints_iff I I').mp hx
    filter_upwards [(hι.continuous.tendsto 0).eventually h, hW.mem_nhds h0W] with u hu huW
    have hstab := BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj huW
    have hle : stabilizer G (ι u) ≤ stabilizer G x := hstab ▸ Subgroup.map_subtype_le _
    have hku : k ∈ stabilizer G (ι u) := (hle.lt_or_eq.resolve_left hu).symm ▸ hk
    rw [hstab] at hku
    obtain ⟨k', hk', rfl⟩ := hku
    exact hk'
  -- The tangent map of `k` agrees with the inclusion of `V` near `0`, hence on all of `V`.
  have htop : LinearMap.eqLocus
      ((mfderiv I' I' (fun y : M ↦ k • y) x).toLinearMap ∘ₗ V.subtype : V →ₗ[ℝ] E') V.subtype =
        ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [hfix] with u hu
    exact (hVK ⟨k, hk⟩ u).symm.trans (congrArg V.subtypeL hu)
  exact LinearMap.mem_eqLocus.1 (Submodule.eq_top_iff'.1 htop u)

include I I' in
/-- **At a principal point the slice representation is trivial.** Let `x` be a principal point of a
proper smooth action of a finite-dimensional real Lie group, and let `k` fix `x`. Then the tangent
map of `k` at `x` moves every tangent vector by a vector tangent to the orbit of `x`: the stabilizer
`G_x` acts trivially on the normal space `T_x M ⧸ T_x (G • x)` of the orbit. -/
theorem _root_.ProperSMul.exists_mem_orbitTangent_mfderiv_smul_eq_add {x : M}
    (hx : x ∈ principalPoints G M) {k : G} (hk : k ∈ stabilizer G x) (v : TangentSpace I' x) :
    ∃ w ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x,
      mfderiv I' I' (fun y : M ↦ k • y) x v = v + w := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  obtain ⟨V, hVc, hV⟩ := ProperSMul.exists_isCompl_orbitTangent_forall_mfderiv_smul_eq I I' hx
  obtain ⟨_, hw, u, hu, rfl⟩ :=
    Submodule.mem_sup.mp (hVc.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ _ ⊔ _)
  obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).mp hw
  -- As `k` fixes `x`, its tangent map at `x` sends `ξ_M(x)` to `(Ad_k ξ)_M(x)`.
  have hd (g : G) (_ : g ∈ stabilizer G x) : MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := 1) g).mdifferentiableAt
      one_ne_zero
  have hξ : mfderiv I' I' (fun y : M ↦ k • y) x (InfinitesimalAction.fundamental I G I' M ξ x) =
      (InfinitesimalAction.fundamental I G I' M (Lie.adjointContinuousLinearMap (I := I) k ξ) x :
        E') := by
    have h := tangentRepresentation_fundamentalVectorField hd ⟨k, hk⟩ ξ
    rw [tangentRepresentation_apply] at h
    simp only [InfinitesimalAction.fundamental_apply]
    exact h
  refine ⟨_, sub_mem (InfinitesimalAction.mem_orbitTangent _ x
    (Lie.adjointContinuousLinearMap (I := I) k ξ)) hw, ?_⟩
  refine (map_add _ _ _).trans ((congrArg₂ (fun a b : E' ↦ a + b) hξ (hV k hk u hu)).trans ?_)
  have habel (a b c : E') : a + c = b + c + (a - b) := by abel
  exact habel _ _ _

end TauCeti
