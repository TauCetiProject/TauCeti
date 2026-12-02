/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.Slice.Chart
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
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
* `K` acts on `U` by the restrictions of the differentials `dk_x`, and `σ` is `K`-equivariant;
* for `v, w ∈ U`, an element `g ∈ G` carries `σ v` to `σ w` exactly when `g ∈ K` and
  `w = dg_x v`.

So the slice map is a local diffeomorphism `G × U → M` whose fibres are the orbits of `K` acting
by `k • (g, v) = (g k⁻¹, dk_x v)`: near the orbit of `x`, `M` is modelled on `G ×_K U`. Every
element of `K` is retained, including those acting trivially near `x`; for the circle acting on
`ℂ²` by `λ • (z, w) = (λ² z, λ² w)` the element `-1` fixes every point and is kept.

**The orbit-space chart.** The map `v ↦ [σ v]` from `U` to `M ⧸ G` is continuous and open, and two
points of `U` lie on one orbit of `G` exactly when they lie on one orbit of `K`
(`ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot`). So it identifies `U ⧸ K` with
an open subset of `M ⧸ G`: this is the finite quotient chart `[U / K]` of the orbifold `M ⧸ G`.

**Transitions.** Let `σ₂ : V₂ → M` be the slice of a second such chart, with neighbourhood `U₂`,
at a point `x₂` with stabilizer `K₂`, and let `g • τ v₁ = σ₂ v₂` for a map `τ`, such as the slice
of the first chart, smooth at `v₁`. Then near `v₁` there are smooth maps `γ` to `G` and `φ` to
`U₂`, with `γ v₁ = g` and `φ v₁ = v₂`, such that `γ v • τ v = σ₂ (φ v)`, and these are the
transitions up to `K₂`: `h • τ v = σ₂ w` with `w ∈ U₂` holds exactly when `h (γ v)⁻¹ ∈ K₂` and
`w = d(h (γ v)⁻¹) (φ v)` (`TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`). The
group elements relating the two charts are retained, not only the induced maps of slices.

## Main results

* `ProperSMul.finite_stabilizer_of_isotropy_eq_bot`: at a locally free point of a proper action,
  the stabilizer is finite.
* `ProperSMul.exists_slice_of_isotropy_eq_bot`: a slice with finite isotropy at a locally free
  point.
* `ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot`: its orbit-space chart.
* `TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`: the smooth transitions into
  such a slice, determined up to its finite stabilizer.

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

/-! ### Transitions into slices with finite isotropy -/

section Transition

variable [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- **Transitions into a slice with finite isotropy.** Let `σ₂ : V₂ → M` be a slice whose slice map
`(g, w) ↦ g • σ₂ w` is a local diffeomorphism on `G × U₂`, for an open `U₂`, and on which an element
`g` carries `σ₂ v` to `σ₂ w`, for `v, w ∈ U₂`, exactly when `g` lies in a set `K₂`, such as a
finite stabilizer, and `w = A g v`. Let `τ : P → M` be smooth at `v₁`, and `g • τ v₁ = σ₂ v₂` with
`v₂ ∈ U₂`. Then near
`v₁` there are maps `γ` to `G` and `φ` to `U₂`, smooth at `v₁`, with `γ v₁ = g`, `φ v₁ = v₂` and
`γ v • τ v = σ₂ (φ v)`; and `h • τ v = σ₂ w` with `w ∈ U₂` holds exactly when `h (γ v)⁻¹ ∈ K₂` and
`w = A (h (γ v)⁻¹) (φ v)`. So the transition from `τ` into the slice `σ₂` is smooth, and unique up
to `K₂`. -/
theorem exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ F HF}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HF S] {σ₂ : S → M} {U₂ : Set S}
    (hU₂ : IsOpen U₂)
    (hloc : IsLocalDiffeomorphOn (I.prod J) I' ∞ (fun p : G × S ↦ p.1 • σ₂ p.2) (univ ×ˢ U₂))
    {K₂ : Set G} {A : G → S → S}
    (hiff : ∀ g : G, ∀ v ∈ U₂, ∀ w ∈ U₂, g • σ₂ v = σ₂ w ↔ g ∈ K₂ ∧ A g v = w)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {HP : Type*} [TopologicalSpace HP] {L : ModelWithCorners ℝ F' HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {τ : P → M} {v₁ : P}
    (hτ : ContMDiffAt L I' ∞ τ v₁) {g : G} {v₂ : S} (hv₂ : v₂ ∈ U₂) (hg : g • τ v₁ = σ₂ v₂) :
    ∃ (γ : P → G) (φ : P → S), ContMDiffAt L I ∞ γ v₁ ∧ ContMDiffAt L J ∞ φ v₁ ∧ γ v₁ = g ∧
      φ v₁ = v₂ ∧ ∀ᶠ v in 𝓝 v₁, φ v ∈ U₂ ∧ γ v • τ v = σ₂ (φ v) ∧
        ∀ h : G, ∀ w ∈ U₂, h • τ v = σ₂ w ↔ h * (γ v)⁻¹ ∈ K₂ ∧ A (h * (γ v)⁻¹) (φ v) = w := by
  -- Lift `τ` through the slice map near `(g⁻¹, v₂)`, which it sends to `τ v₁`.
  have hg' : g⁻¹ • σ₂ v₂ = τ v₁ := inv_smul_eq_iff.2 hg.symm
  obtain ⟨γ', φ, hγ', hφ, hγ'v₁, hφv₁, hγ'φ⟩ :=
    exists_contMDiffAt_smul_slice_eq (hloc ⟨(g⁻¹, v₂), mem_univ _, hv₂⟩) hτ hg'
  refine ⟨fun v ↦ (γ' v)⁻¹, φ, (contMDiff_inv I ∞).contMDiffAt.comp v₁ hγ', hφ, by
    simp [hγ'v₁], hφv₁, ?_⟩
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (hU₂.mem_nhds (hφv₁ ▸ hv₂)), hγ'φ]
    with v hφU hrel
  have hrel' : (γ' v)⁻¹ • τ v = σ₂ (φ v) := inv_smul_eq_iff.2 hrel.symm
  refine ⟨hφU, hrel', fun h w hw ↦ ?_⟩
  -- `h • τ v = σ₂ w` says that `h (γ v)⁻¹` carries `σ₂ (φ v)` to `σ₂ w`.
  rw [← hiff _ _ hφU _ hw, ← hrel', smul_smul, inv_inv, mul_assoc, mul_inv_cancel, mul_one]

end Transition

/-! ### The stabilizer acting on a slice -/

section SliceAction

open Classical in
/-- The differentials at `x` of the elements of the stabilizer of `x`, restricted to a subspace `V`
of `T_x M` which they preserve; the other elements of `G` act as the identity. -/
private noncomputable def stabilizerSliceMap (x : M) (V : Submodule ℝ E')
    (hV : ∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V) (g : G)
    (v : V) : V :=
  if hg : g ∈ stabilizer G x then
    ⟨mfderiv I' I' (fun y : M ↦ g • y) x (v : E'), hV g hg v v.property⟩ else v

variable {x : M} {V : Submodule ℝ E'}
  {hV : ∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V}

private theorem coe_stabilizerSliceMap {g : G} (hg : g ∈ stabilizer G x) (v : V) :
    (stabilizerSliceMap x V hV g v : E') = mfderiv I' I' (fun y : M ↦ g • y) x (v : E') := by
  simp only [stabilizerSliceMap, hg, ↓reduceDIte]
  rfl

private theorem continuous_stabilizerSliceMap {g : G} (hg : g ∈ stabilizer G x) :
    Continuous (stabilizerSliceMap x V hV g) := by
  have hc : Continuous fun v : V ↦
      (mfderiv I' I' (fun y : M ↦ g • y) x : E' →L[ℝ] E') (v : E') :=
    (ContinuousLinearMap.continuous _).comp continuous_subtypeVal
  exact continuous_induced_rng.2
    ((continuous_congr fun v ↦ (coe_stabilizerSliceMap hg v).symm).1 hc)

private theorem stabilizerSliceMap_zero {g : G} (hg : g ∈ stabilizer G x) :
    stabilizerSliceMap x V hV g 0 = 0 :=
  Subtype.ext ((coe_stabilizerSliceMap hg 0).trans
    (map_zero (mfderiv I' I' (fun y : M ↦ g • y) x)))

/-- The chain rule at the fixed point `x`. -/
private theorem stabilizerSliceMap_mul [TopologicalSpace G] [ChartedSpace H G]
    [ContMDiffSMul I I' ∞ G M] {k g : G} (hk : k ∈ stabilizer G x)
    (hg : g ∈ stabilizer G x) (v : V) :
    stabilizerSliceMap x V hV k (stabilizerSliceMap x V hV g v) =
      stabilizerSliceMap x V hV (k * g) v := by
  have hd (h : G) : MDifferentiableAt I' I' (fun y : M ↦ h • y) x :=
    ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp) (x := x)
  refine Subtype.ext ?_
  rw [coe_stabilizerSliceMap hk, coe_stabilizerSliceMap hg,
    coe_stabilizerSliceMap (mul_mem hk hg)]
  have hkg := mfderiv_comp_of_apply_eq_self (hd k) (hd g) (mem_stabilizer_iff.1 hg)
  have hcomp : (fun y : M ↦ k • y) ∘ (fun y : M ↦ g • y) = fun y : M ↦ (k * g) • y :=
    funext fun y ↦ (mul_smul k g y).symm
  rw [hcomp] at hkg
  exact (DFunLike.congr_fun hkg (v : E')).symm

end SliceAction

/-- A finite subgroup `K` acting on a space `X` by continuous maps `ρ k`, multiplicatively and
fixing a point `x₀`, preserves arbitrarily small open neighbourhoods of `x₀`. -/
private theorem exists_isOpen_subset_forall_mem {X : Type*} [TopologicalSpace X] {K : Subgroup G}
    (hK : (K : Set G).Finite) {ρ : G → X → X} (hρc : ∀ k ∈ K, Continuous (ρ k))
    (hρmul : ∀ k ∈ K, ∀ g ∈ K, ∀ v, ρ k (ρ g v) = ρ (k * g) v) {x₀ : X}
    (hρ0 : ∀ k ∈ K, ρ k x₀ = x₀) {W : Set X} (hW : W ∈ 𝓝 x₀) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧ ∀ g ∈ K, ∀ v ∈ U, ρ g v ∈ U := by
  refine ⟨interior W ∩ ⋂ k ∈ K, ρ k ⁻¹' interior W,
    isOpen_interior.inter (hK.isOpen_biInter fun k hk ↦ isOpen_interior.preimage (hρc k hk)),
    ⟨mem_interior_iff_mem_nhds.2 hW, mem_iInter₂.2 fun k hk ↦ by
      rw [mem_preimage, hρ0 k hk]; exact mem_interior_iff_mem_nhds.2 hW⟩,
    fun v hv ↦ interior_subset hv.1, fun g hg v hv ↦ ⟨mem_iInter₂.1 hv.2 g hg,
      mem_iInter₂.2 fun k hk ↦ ?_⟩⟩
  rw [mem_preimage, hρmul k hk g hg]
  exact mem_iInter₂.1 hv.2 (k * g) (mul_mem hk hg)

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
/-- **Slices with finite isotropy at locally free points.** Let `G` act properly, and let the
isotropy algebra `𝔤_x` of `x` be trivial, so that the stabilizer `K = G_x` is finite. There are a
complement `V` of the orbit tangent space `𝔤 · x` in `T_x M`, a slice `σ : V → M` with `σ 0 = x`
and derivative the inclusion of `V` at `0`, and an open neighbourhood `U` of `0` in `V`, such that

* `σ` is smooth on `U`, and the slice map `(g, v) ↦ g • σ v` is a local diffeomorphism on `G × U`;
* each `k ∈ K` maps `U` to itself by its differential `dk_x`, and `σ (dk_x v) = k • σ v`;
* for `v, w ∈ U`, an element `g` carries `σ v` to `σ w` exactly when `g ∈ K` and `w = dg_x v`.

So near the orbit of `x` the action is modelled on `G ×_K U`, and the points of `U` on one orbit of
`G` form one orbit of the finite group `K`. -/
theorem _root_.ProperSMul.exists_slice_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ (V : Submodule ℝ E') (σ : V → M) (U : Set V),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ (∀ v : V, mfderiv 𝓘(ℝ, V) I' σ 0 v = (v : E')) ∧
      ContMDiffOn 𝓘(ℝ, V) I' ∞ σ U ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, V)) I' ∞ (fun p : G × V ↦ p.1 • σ p.2) (univ ×ˢ U) ∧
      (∀ k ∈ stabilizer G x, ∀ v ∈ U, ∃ w ∈ U,
        (w : E') = mfderiv I' I' (fun y : M ↦ k • y) x (v : E') ∧ σ w = k • σ v) ∧
      ∀ g : G, ∀ v ∈ U, ∀ w ∈ U,
        g • σ v = σ w ↔
          g ∈ stabilizer G x ∧ (w : E') = mfderiv I' I' (fun y : M ↦ g • y) x (v : E') := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨V, e, hV, hxe, hex, -, hes, -, -, hVinv, htarget, hσL, -, -⟩ :=
    ProperSMul.exists_equivariant_slice (G := G) (I' := I') I x
  -- The slice `σ v = e.symm v` is smooth on the open set `t` of `v` in the target of the chart.
  set σ : V → M := fun v ↦ e.symm (v : E') with hσ_def
  set t : Set V := (↑) ⁻¹' e.target
  have ht : IsOpen t := e.open_target.preimage continuous_subtypeVal
  have h0t : (0 : V) ∈ t := by rw [mem_preimage, Submodule.coe_zero, ← hex]; exact e.map_source hxe
  have hσ0 : σ 0 = x := by rw [hσ_def]; dsimp only; rw [Submodule.coe_zero, ← hex, e.left_inv hxe]
  have hσt : ContMDiffOn 𝓘(ℝ, V) I' ∞ σ t := hes.comp V.subtypeL.contMDiff.contMDiffOn fun _ hv ↦ hv
  -- Since `𝔤_x = 0` and `σ` has derivative the inclusion of a complement `V` of `𝔤 · x`, the slice
  -- map is a local diffeomorphism at `(1, 0)`.
  have hdσ : (mfderiv 𝓘(ℝ, V) I' σ 0).toLinearMap = V.subtype := LinearMap.ext hσL
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, V) I' σ 0).toLinearMap = V := by
    rw [hdσ]; exact V.range_subtype
  have hloc1 := (isLocalDiffeomorphAt_smul_slice_iff (I := I) hσt ht h0t).2
    ⟨hσ0 ▸ hx, by rw [← ContinuousLinearMap.coe_coe, hdσ]; exact V.injective_subtype,
      by rw [hrange]; exact hσ0 ▸ hV⟩
  -- The stabilizer `K` acts on the slice by its differentials at `x`, and `σ` is equivariant.
  set ρ := stabilizerSliceMap x V hVinv
  have hK := ProperSMul.finite_stabilizer_of_isotropy_eq_bot I hx
  have hρσ (k : G) (hk : k ∈ stabilizer G x) (v : V) (hv : v ∈ t) : σ (ρ k v) = k • σ v := by
    rw [hσ_def]; dsimp only; rw [coe_stabilizerSliceMap hk]; exact (htarget k hk v hv).2
  -- Properness makes the slice map injective modulo `K` on a small tube.
  obtain ⟨N, hN, hinjN⟩ := hloc1.exists_mem_nhds_injOn
  obtain ⟨U₀, hU₀, hiff⟩ := ProperSMul.exists_mem_nhds_smul_slice_eq_iff
    (hσt.contMDiffAt (ht.mem_nhds h0t)).continuousAt (ρ := ρ) (hσ0 ▸ hK)
    (fun k hk ↦ by
      have hk' : k ∈ stabilizer G x := hσ0 ▸ hk
      have h := (continuous_stabilizerSliceMap (hV := hVinv) hk').tendsto 0
      rwa [stabilizerSliceMap_zero hk'] at h)
    (fun k hk ↦ eventually_of_mem (ht.mem_nhds h0t) fun v hv ↦ hρσ k (hσ0 ▸ hk) v hv) hN hinjN
  rw [hσ0] at hiff
  -- Shrink to a `K`-invariant open set on whose tube the slice map is a local diffeomorphism.
  obtain ⟨U, hU, h0U, hUsub, hUinv⟩ := exists_isOpen_subset_forall_mem (ρ := ρ) hK
    (fun k hk ↦ continuous_stabilizerSliceMap hk)
    (fun k hk g hg v ↦ stabilizerSliceMap_mul (I := I) hk hg v)
    (fun k hk ↦ stabilizerSliceMap_zero hk)
    (inter_mem (inter_mem hU₀ (ht.mem_nhds h0t)) hloc1.eventually_forall_smul_slice)
  refine ⟨V, σ, U, hV, hU, h0U, hσ0, hσL, hσt.mono fun v hv ↦ (hUsub hv).1.2,
    fun p ↦ (hUsub p.property.2).2 p.val.1,
    fun k hk v hv ↦ ⟨ρ k v, hUinv k hk v hv, coe_stabilizerSliceMap hk v,
      hρσ k hk v (hUsub hv).1.2⟩, fun g v hv w hw ↦ ?_⟩
  rw [hiff g v (hUsub hv).1.1 w (hUsub hw).1.1]
  exact and_congr_right fun hg ↦ by rw [Subtype.ext_iff, coe_stabilizerSliceMap hg]; exact eq_comm

variable (I) in
/-- **Orbit-space charts at locally free points.** Let `G` act properly, and let the isotropy
algebra `𝔤_x` of `x` be trivial. For the slice `σ : V → M` through `x` and the open neighbourhood
`U` of `0` of `ProperSMul.exists_slice_of_isotropy_eq_bot`, the map `v ↦ [σ v]` from `U` to the
orbit space `M ⧸ G` is continuous and open, and two points `v, w ∈ U` lie on one orbit of `G`
exactly when `w = dk_x v` for some `k` in the finite stabilizer `K` of `x`. So it identifies the
quotient of `U` by `K` with an open neighbourhood of the orbit of `x` in `M ⧸ G`. -/
theorem _root_.ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ (V : Submodule ℝ E') (σ : V → M) (U : Set V), IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧
      Continuous (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      ∀ v ∈ U, ∀ w ∈ U, Quotient.mk (orbitRel G M) (σ v) = Quotient.mk _ (σ w) ↔
        ∃ k ∈ stabilizer G x, (w : E') = mfderiv I' I' (fun y : M ↦ k • y) x (v : E') := by
  obtain ⟨V, σ, U, -, hU, h0U, hσ0, -, hσU, hloc, -, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot I hx
  refine ⟨V, σ, U, hU, h0U, hσ0, continuous_quot_mk.comp hσU.continuousOn.domRestrict,
    TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn,
    fun v hv w hw ↦ ⟨fun h ↦ ?_, fun ⟨k, hk, hkw⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h.symm))
    exact ⟨g, (hiff g v hv w hw).1 hg⟩
  · have hkσ : k • σ v = σ w := (hiff k v hv w hw).2 ⟨hk, hkw⟩
    exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨k⁻¹, inv_smul_eq_iff.2 hkσ.symm⟩))

end Proper

end TauCeti
