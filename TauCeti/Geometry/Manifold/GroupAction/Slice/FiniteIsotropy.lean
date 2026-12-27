/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood
import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import TauCeti.Topology.Algebra.GroupAction.SliceChart
import TauCeti.Topology.Algebra.ProperAction.TransverseSlice

/-!
# Slices with finite isotropy for locally free proper actions

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
Hausdorff manifold `M` without boundary, and let `x` be a point at which the action is locally
free: its isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}` is trivial. The stabilizer `K = G_x` is then
discrete and compact, hence finite (`ProperSMul.finite_stabilizer_of_isotropy_eq_bot`). This file
constructs the local model of the orbit space `M ⧸ G` near the orbit of `x`: a slice on which `K`
acts linearly, and whose points on a common orbit differ exactly by an element of `K`.

**The slice.** Let `V ⊆ T_x M` be a `K`-invariant complement of the orbit tangent space `𝔤 · x`,
and `σ : V → M` the slice through `x` given by a `K`-equivariant chart at `x`
(`ProperSMul.exists_equivariant_slice`), so that `σ (dk_x v) = k • σ v` for `k ∈ K`. Since
`𝔤_x = 0`, the differential `(ξ, v) ↦ ξ_M(x) + v` of the slice map `(g, v) ↦ g • σ v` at `(1, 0)`
is bijective, so the slice map is a local diffeomorphism there, and along whole orbits. Properness
then makes it injective modulo `K` on small tubes
(`ProperSMul.exists_mem_nhds_smul_slice_eq_iff`). After shrinking, there is a `K`-invariant open
neighbourhood `U` of `0` in `V` such that
(`ProperSMul.exists_slice_of_isotropy_eq_bot`):

* the slice map is a local diffeomorphism on `G × U`;
* `K` acts on `U` by the restriction `ρ` to `V` of its tangent representation `k ↦ dk_x`
  (`TauCeti.tangentRepresentation`), and `σ` is `K`-equivariant;
* for `v, w ∈ U`, an element `g ∈ G` carries `σ v` to `σ w` exactly when `g ∈ K` and
  `w = ρ g v`.

So the slice map is a local diffeomorphism `G × U → M` whose fibres are the orbits of `K` acting
by `k • (g, v) = (g k⁻¹, dk_x v)`: near the orbit of `x`, `M` is modelled on `G ×_K U`. Every
element of `K` is retained, including those acting trivially near `x`; for the circle acting on
`ℂ²` by `λ • (z, w) = (λ² z, λ² w)` the element `-1` fixes every point and is kept.

**A larger group.** If `G` acts properly through a homomorphism to a Lie group `G'` acting on `M`,
for instance as a normal subgroup, and the compact stabilizer of `x` in `G'` preserves `𝔤 · x`, then
the complement `V`, the slice and `U` can be chosen invariant under that larger stabilizer
(`ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot`), which acts on `M ⧸ G` near the orbit of
`x` by linear maps in this chart.

**The orbit-space chart.** For such a slice, the map `v ↦ [σ v]` from `U` to `M ⧸ G` is continuous
and open, and two points of `U` lie on one orbit of `G` exactly when they lie on one orbit of `K`
(`ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot`, which constructs a slice, a
representation and a neighbourhood with these properties). So it identifies `U ⧸ K` with
an open subset of `M ⧸ G`: this is the finite quotient chart `[U / K]` of the orbifold `M ⧸ G`.

**Transitions.** Let `σ₂ : V₂ → M`, `ρ₂` and `U₂` be a second slice of this kind, at a point `x₂`
with stabilizer `K₂`, and let `g • τ v₁ = σ₂ v₂` for a map `τ`, such as the slice of the first
chart, smooth at `v₁`. The last property of `ProperSMul.exists_slice_of_isotropy_eq_bot` is the
hypothesis of `TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`, for the set `K₂`
and its action `ρ₂` on `V₂`. So near `v₁` there are smooth maps `γ` to `G` and `φ` to `U₂`, with
`γ v₁ = g` and `φ v₁ = v₂`, such that `γ v • τ v = σ₂ (φ v)`, and these are the transitions up to
`K₂`: `h • τ v = σ₂ w` with `w ∈ U₂` holds exactly when `h (γ v)⁻¹ ∈ K₂` and
`w = ρ₂ (h (γ v)⁻¹) (φ v)`. The group elements relating the two charts are retained, not only the
induced maps of slices.

## Main results

* `ProperSMul.finite_stabilizer_of_isotropy_eq_bot`: at a locally free point of a proper action,
  the stabilizer is finite.
* `ProperSMul.finite_ker_of_isotropy_eq_bot`: a proper action through a homomorphism that is
  locally free at one point has finite kernel.
* `ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot`: a slice with finite isotropy at a
  locally free point of the action of a group `K` acting through a homomorphism `K → G`, equivariant
  under the stabilizer in `G`.
* `ProperSMul.exists_slice_of_isotropy_eq_bot`: a slice with finite isotropy at a locally free
  point.
* `ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot`: its orbit-space chart.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and Section 1.6 (locally free actions and orbifold charts).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2, for orbifold charts of locally
  free proper actions keeping the isotropy groups.
-/

public section

open Function Set Filter Manifold MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-! ### Slices at locally free points of proper actions -/

section Proper

variable [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]

variable [I'.Boundaryless] [T2Space M] [ProperSMul G M]

variable (I) in
/-- **Locally free points of proper actions have finite stabilizers.** If the isotropy algebra
`𝔤_x` is trivial, the stabilizer of `x` is discrete, and it is compact since the action is
proper, so it is finite. -/
theorem _root_.ProperSMul.finite_stabilizer_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    (stabilizer G x : Set G).Finite := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  exact (ProperSMul.isCompact_stabilizer x).finite (SetLike.isDiscrete_iff_discreteTopology.2
    (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot.2 hx))

variable (I) in
/-- **Kernels of locally free proper actions through a homomorphism are finite.** If `G` acts
properly through a homomorphism `φ : G →* G'`, `g • y = φ g • y`, and the isotropy algebra `𝔤_x`
is trivial at some point `x`, then `ker φ` is finite: it lies in the stabilizer of `x`. -/
theorem _root_.ProperSMul.finite_ker_of_isotropy_eq_bot {G' : Type*} [Monoid G'] [MulAction G' M]
    (φ : G →* G') (hsmul : ∀ (g : G) (y : M), g • y = φ g • y) {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) : Finite φ.ker :=
  ((ProperSMul.finite_stabilizer_of_isotropy_eq_bot I hx).subset fun g hg ↦ by
    rw [SetLike.mem_coe, mem_stabilizer_iff, hsmul, MonoidHom.mem_ker.1 hg, one_smul]).to_subtype

variable (I) in
include I in
omit [FiniteDimensional ℝ E] [I'.Boundaryless] [T2Space M] [ProperSMul G M] in
/-- A subspace `W` of `T_x M` preserved by the differentials at `x` of the elements of a compact
stabilizer `G_x` has a complement on which `G_x` acts by these differentials. -/
private theorem exists_isCompl_contRepresentation_of_isCompact_stabilizer {x : M}
    (hGx : IsCompact (stabilizer G x : Set G)) {W : Submodule ℝ E'}
    (hW : ∀ g ∈ stabilizer G x, ∀ v ∈ W, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ W) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V), Continuous ρ ∧
      IsCompl W V ∧
      ∀ g v, (ρ g v : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x (v : E') := by
  have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  let π : ContRepresentation ℝ (stabilizer G x) E' := tangentRepresentation hd
  have hπ (g : stabilizer G x) (v : E') : π g v = mfderiv I' I' (fun y : M ↦ (g : G) • y) x v :=
    DFunLike.congr_fun (tangentRepresentation_apply hd g) v
  -- The tangent representation of the compact group `G_x` is completely reducible.
  have hss : π.toRepresentation.IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_tangentRepresentation_of_isCompact_stabilizer I hGx hd
  obtain ⟨V, hV⟩ := exists_isCompl (⟨W, fun g v hv ↦ (hπ g v).symm ▸ hW g g.property v hv⟩ :
    Subrepresentation π.toRepresentation)
  have hVinv (g : stabilizer G x) (v : E') (hv : v ∈ V.toSubmodule) : π g v ∈ V.toSubmodule :=
    V.apply_mem_toSubmodule g hv
  exact ⟨V.toSubmodule, π.subrepresentation V.toSubmodule hVinv,
    ContRepresentation.continuous_subrepresentation (continuous_tangentRepresentation I hd),
    Subrepresentation.isCompl_toSubmodule.mpr hV,
    fun g v ↦ (ContRepresentation.coe_subrepresentation_apply g v).trans (hπ g v)⟩

variable (I) in
include I in
omit [T2Space M] [ProperSMul G M] in
/-- The inverse of an equivariant chart at `x`, restricted to a subspace `V` of `T_x M` on which the
compact stabilizer `G_x` acts by `ρ`, the restriction of its tangent representation. -/
private theorem exists_smul_slice_of_isCompact_stabilizer {x : M}
    (hGx : IsCompact (stabilizer G x : Set G)) {V : Submodule ℝ E'}
    {ρ : ContRepresentation ℝ (stabilizer G x) V}
    (hρ : ∀ g v, (ρ g v : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x (v : E')) :
    ∃ (σ : V → M) (t : Set V), IsOpen t ∧ 0 ∈ t ∧ σ 0 = x ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) I' σ 0 v = (v : E')) ∧ ContMDiffOn 𝓘(ℝ, V) I' ∞ σ t ∧
      ∀ g, ∀ v ∈ t, σ (ρ g v) = (g : G) • σ v := by
  obtain ⟨e, hxe, hex, -, hes, hderiv, hequiv⟩ :=
    exists_equivariant_contMDiff_chart_of_isCompact_stabilizer (I' := I') I hGx
  have h0 : (0 : E') ∈ e.target := hex ▸ e.map_source hxe
  have hsd : MDifferentiableAt 𝓘(ℝ, E') I' e.symm 0 :=
    (hes.contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  refine ⟨fun v ↦ e.symm (v : E'), (↑) ⁻¹' e.target, e.open_target.preimage continuous_subtypeVal,
    mem_preimage.2 (by rwa [Submodule.coe_zero]), ?_, fun v ↦ ?_,
    hes.comp V.subtypeL.contMDiff.contMDiffOn fun _ hv ↦ hv, fun g v hv ↦ ?_⟩
  · dsimp only
    rw [Submodule.coe_zero, ← hex, e.left_inv hxe]
  · -- The inverse chart has derivative the identity at `0`, since `e` has at `x`.
    have h := mfderiv_comp_apply (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, E')) (I'' := I') (f := V.subtypeL)
      (g := e.symm) (0 : V) hsd V.subtypeL.mdifferentiableAt v
    rw [V.subtypeL.mfderiv_eq] at h
    exact h.trans (e.mfderiv_symm_apply_of_hasMFDerivAt_id hxe hex hsd hderiv v)
  · -- The chart intertwines `g` with `dg_x`, so its inverse does too.
    obtain ⟨h₁, h₂⟩ := hequiv g g.property (e.symm v) (e.map_target hv)
    rw [e.right_inv hv] at h₂
    dsimp only
    rw [hρ, ← h₂, e.left_inv h₁]

variable (I) in
include I in
omit [ProperSMul G M] in
/-- **Slices with finite isotropy, equivariant under a larger group.** Let a Lie group `K` act
properly through a homomorphism `φ : K →* G`, `φ k • y = k • y`, let `x` be a point whose isotropy
algebra `𝔨_x` is trivial and whose stabilizer `G_x` in `G` is compact, and let `G_x` preserve the
orbit tangent space `𝔨 · x`. There are a complement `V` of `𝔨 · x` in `T_x M`, preserved by the
tangent representation of `G_x`, the restriction `ρ` of that representation to `V`, which is
continuous, a slice `σ : V → M` with `σ 0 = x` and derivative the inclusion of `V` at `0`, and an
open neighbourhood `U` of `0` in `V`, such that

* `σ` is smooth on `U`, and the slice map `(k, v) ↦ k • σ v` is a local diffeomorphism on `K × U`;
* each `g ∈ G_x` maps `U` to itself by `ρ g`, and `σ (ρ g v) = g • σ v`;
* for `v, w ∈ U`, an element `k` of `K` carries `σ v` to `σ w` exactly when `φ k ∈ G_x` and
  `ρ (φ k) v = w`.

The case `K = G` is `ProperSMul.exists_slice_of_isotropy_eq_bot`. When `K` is a normal subgroup of
`G`, the orbit tangent spaces are preserved, and the slice describes how `G_x` acts on the orbit
space of `K` near the orbit of `x`. -/
theorem _root_.ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} {K : Type*} [Group K]
    [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [MulAction K M]
    [ContMDiffSMul IK I' ∞ K M] [ProperSMul K M] (φ : K →* G)
    (hφ : ∀ (k : K) (y : M), φ k • y = k • y)
    {x : M} (hx : (InfinitesimalAction.fundamental IK K I' M).isotropy x = ⊥)
    (hGx : IsCompact (stabilizer G x : Set G))
    (hinv : ∀ g ∈ stabilizer G x, ∀ v ∈ (InfinitesimalAction.fundamental IK K I' M).orbitTangent x,
      mfderiv I' I' (fun y : M ↦ g • y) x v ∈
        (InfinitesimalAction.fundamental IK K I' M).orbitTangent x) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V) (σ : V → M)
      (U : Set V), Continuous ρ ∧
      IsCompl ((InfinitesimalAction.fundamental IK K I' M).orbitTangent x) V ∧
      (∀ g v, (ρ g v : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x (v : E')) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ (∀ v : V, mfderiv 𝓘(ℝ, V) I' σ 0 v = (v : E')) ∧
      ContMDiffOn 𝓘(ℝ, V) I' ∞ σ U ∧
      IsLocalDiffeomorphOn (IK.prod 𝓘(ℝ, V)) I' ∞ (fun p : K × V ↦ p.1 • σ p.2) (univ ×ˢ U) ∧
      (∀ g, ∀ v ∈ U, ρ g v ∈ U ∧ σ (ρ g v) = (g : G) • σ v) ∧
      ∀ k : K, ∀ v ∈ U, ∀ w ∈ U,
        k • σ v = σ w ↔ ∃ hk : φ k ∈ stabilizer G x, ρ ⟨φ k, hk⟩ v = w := by
  have := topologicalGroup_of_lieGroup IK ∞ (G := K)
  obtain ⟨V, ρ, hρc, hV, hρ⟩ :=
    exists_isCompl_contRepresentation_of_isCompact_stabilizer (E' := E') I hGx hinv
  obtain ⟨σ, t, ht, h0t, hσ0, hσL, hσt, hρσ⟩ := exists_smul_slice_of_isCompact_stabilizer I hGx hρ
  -- Since `𝔨_x = 0` and `σ` has derivative the inclusion of a complement `V` of `𝔨 · x`, the slice
  -- map is a local diffeomorphism at `(1, 0)`.
  have hdσ : (mfderiv 𝓘(ℝ, V) I' σ 0).toLinearMap = V.subtype := LinearMap.ext hσL
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, V) I' σ 0).toLinearMap = V := by
    rw [hdσ]; exact V.range_subtype
  have hloc1 := (isLocalDiffeomorphAt_smul_slice_iff (I := IK) hσt ht h0t).2
    ⟨hσ0 ▸ hx, by rw [← ContinuousLinearMap.coe_coe, hdσ]; exact V.injective_subtype,
      by rw [hrange]; exact hσ0 ▸ hV⟩
  -- Properness makes the slice map injective modulo the stabilizer in `K` on a small tube.
  have hmem (k : K) (hk : k ∈ stabilizer K (σ 0)) : φ k ∈ stabilizer G x := by
    rwa [mem_stabilizer_iff, hφ, ← hσ0]
  obtain ⟨N, hN, hinjN⟩ := hloc1.exists_mem_nhds_injOn
  obtain ⟨U₀, hU₀, hiff⟩ := ProperSMul.exists_mem_nhds_smul_slice_eq_iff
    (hσt.contMDiffAt (ht.mem_nhds h0t)).continuousAt
    (hσ0 ▸ ProperSMul.finite_stabilizer_of_isotropy_eq_bot IK hx)
    (ρ := fun k : stabilizer K (σ 0) ↦ ρ ⟨φ k, hmem k k.property⟩)
    (fun k ↦ by simpa only [map_zero] using (ρ _).continuous.tendsto 0)
    (fun k ↦ eventually_of_mem (ht.mem_nhds h0t) fun v hv ↦ (hρσ _ v hv).trans (hφ k _)) hN hinjN
  -- Shrink to a `G_x`-invariant open set on whose tube the slice map is a local diffeomorphism.
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hGx
  obtain ⟨U, ⟨hU, -, h0U, hUinv⟩, hUsub⟩ := (ρ.nhds_basis_isOpen_convex_mapsTo
    (isCompact_range hρc).isBounded fun _ ↦ map_zero _).mem_iff.1
      (inter_mem (inter_mem hU₀ (ht.mem_nhds h0t)) hloc1.eventually_forall_smul_slice)
  refine ⟨V, ρ, σ, U, hρc, hV, hρ, hU, h0U, hσ0, hσL, hσt.mono fun v hv ↦ (hUsub hv).1.2,
    fun p ↦ (hUsub p.property.2).2 p.val.1,
    fun g v hv ↦ ⟨hUinv g hv, hρσ g v (hUsub hv).1.2⟩, fun k v hv w hw ↦ ?_⟩
  rw [hiff k v (hUsub hv).1.1 w (hUsub hw).1.1]
  exact ⟨fun ⟨hk, h⟩ ↦ ⟨hmem k hk, h⟩, fun ⟨hk, h⟩ ↦
    ⟨by rwa [hσ0, mem_stabilizer_iff, ← hφ], h⟩⟩

variable (I) in
/-- **Slices with finite isotropy at locally free points.** Let `G` act properly, and let the
isotropy algebra `𝔤_x` of `x` be trivial, so that the stabilizer `K = G_x` is finite. There are a
complement `V` of the orbit tangent space `𝔤 · x` in `T_x M`, preserved by the tangent
representation of `K`, the restriction `ρ` of that representation to `V`, so that `ρ k` is the
differential `dk_x` on `V`, a slice `σ : V → M` with `σ 0 = x` and derivative the inclusion of `V`
at `0`, and an open neighbourhood `U` of `0` in `V`, such that

* `σ` is smooth on `U`, and the slice map `(g, v) ↦ g • σ v` is a local diffeomorphism on `G × U`;
* each `k ∈ K` maps `U` to itself by `ρ k`, and `σ (ρ k v) = k • σ v`;
* for `v, w ∈ U`, an element `g` carries `σ v` to `σ w` exactly when `g ∈ K` and `ρ g v = w`.

So near the orbit of `x` the action is modelled on `G ×_K U`, and the points of `U` on one orbit of
`G` form one orbit of the finite group `K`. -/
theorem _root_.ProperSMul.exists_slice_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V) (σ : V → M)
      (U : Set V),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
      (∀ k v, (ρ k v : E') = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (v : E')) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ (∀ v : V, mfderiv 𝓘(ℝ, V) I' σ 0 v = (v : E')) ∧
      ContMDiffOn 𝓘(ℝ, V) I' ∞ σ U ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, V)) I' ∞ (fun p : G × V ↦ p.1 • σ p.2) (univ ×ˢ U) ∧
      (∀ k, ∀ v ∈ U, ρ k v ∈ U ∧ σ (ρ k v) = (k : G) • σ v) ∧
      ∀ g : G, ∀ v ∈ U, ∀ w ∈ U,
        g • σ v = σ w ↔ ∃ hg : g ∈ stabilizer G x, ρ ⟨g, hg⟩ v = w := by
  obtain ⟨V, ρ, σ, U, -, h⟩ := ProperSMul.exists_equivariant_slice_of_isotropy_eq_bot I
    (MonoidHom.id G) (fun _ _ ↦ rfl) hx (ProperSMul.isCompact_stabilizer x) fun g hg v hv ↦ by
      have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
        fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
      rw [← tangentRepresentation_apply hd ⟨g, hg⟩]
      exact tangentRepresentation_mem_orbitTangent_fundamental hd ⟨g, hg⟩ hv
  exact ⟨V, ρ, σ, U, h⟩

variable (I) in
/-- **Orbit-space charts at locally free points.** Let `G` act properly, and let the isotropy
algebra `𝔤_x` of `x` be trivial. There are a subspace `V` of `T_x M` on which the finite stabilizer
`K` of `x` acts by a representation `ρ`, through its differentials `dk_x`, a slice `σ : V → M`
through `σ 0 = x` and a `K`-invariant open neighbourhood `U` of `0` in `V`, such that the map
`v ↦ [σ v]` from `U` to the orbit space `M ⧸ G` is continuous and open, and two points `v, w ∈ U`
lie on one orbit of `G` exactly when `w = ρ k v` for some `k ∈ K`. So it identifies the quotient of
`U` by `K` with an open neighbourhood of the orbit of `x` in `M ⧸ G`. -/
theorem _root_.ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V) (σ : V → M)
      (U : Set V),
      (∀ k v, (ρ k v : E') = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (v : E')) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ (∀ k, ∀ v ∈ U, ρ k v ∈ U) ∧
      Continuous (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      ∀ v ∈ U, ∀ w ∈ U,
        Quotient.mk (orbitRel G M) (σ v) = Quotient.mk _ (σ w) ↔ ∃ k, ρ k v = w := by
  obtain ⟨V, ρ, σ, U, -, hρ, hU, h0U, hσ0, -, hσU, hloc, hUinv, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot I hx
  refine ⟨V, ρ, σ, U, hρ, hU, h0U, hσ0, fun k v hv ↦ (hUinv k v hv).1,
    continuous_quot_mk.comp hσU.continuousOn.domRestrict,
    TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn,
    fun v hv w hw ↦ ⟨fun h ↦ ?_, fun ⟨k, hkw⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h.symm))
    obtain ⟨hg', hgw⟩ := (hiff g v hv w hw).1 hg
    exact ⟨⟨g, hg'⟩, hgw⟩
  · have hkσ : (k : G) • σ v = σ w := (hiff k v hv w hw).2 ⟨k.property, hkw⟩
    exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨k⁻¹, inv_smul_eq_iff.2 hkσ.symm⟩))

end Proper

end TauCeti
