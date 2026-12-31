/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded.LocalSection
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Linear slices of proper actions on Banach manifolds

Let a real Lie group `G`, modelled on a Banach space, act smoothly and properly on a manifold `M`
modelled on a Banach space, and let `K` be the stabilizer of a point `x`. A **slice** at `x`
(Diez–Rudolph, §2.2) is a submanifold `S ∋ x` such that

* (SL1) `S` is invariant under `K`;
* (SL2) every `g ∈ G` with `g • S ∩ S ≠ ∅` lies in `K`;
* (SL3) for a local section `χ` of `G → G ⧸ K` near the identity coset, `(u, s) ↦ χ(u) • s` is a
  diffeomorphism of `U × S` onto an open neighbourhood of `x`.

It is **linear** when `S` is the image of a `K`-equivariant diffeomorphism `σ` from a `K`-invariant
open neighbourhood `W` of `0` in a representation `V` of `K` (a linear slice, Diez–Rudolph, §2.2).
`TauCeti.IsLinearSlice` records such a parametrised slice `σ : W → M`, for a space `V` on which `K`
acts additively; the action is then linear as soon as it is continuous, as in the slice theorem.
The quotient `G ⧸ K` is not needed: (SL3) asks for some subspace `𝔪` of the model space of `G`, an
open neighbourhood `O` of `0` in `𝔪` and a smooth `χ : O → G` with `χ 0 = 1` for which
`(m, v) ↦ χ m • σ v` is a diffeomorphism of `O × W` onto an open subset of `M`. In the slice
theorem, `𝔪` is a closed complement of the Lie algebra of `K` and `χ` a local section of
`G → G ⧸ K` near the identity coset
(`TauCeti.Lie.EmbeddedLieSubgroupData.exists_isCompl_mul_mem_nhds_one`). The base point `σ 0` has
stabilizer `K` (`TauCeti.IsLinearSlice.stabilizer_eq`). The fourth condition of
Diez–Rudolph, that the partial slice of points with stabilizer conjugate to `K` be a closed
submanifold, is not part of `TauCeti.IsLinearSlice`.

The **slice theorem** `TauCeti.exists_isLinearSlice_of_eventually` constructs a linear slice from
any `σ : V → M` through `σ 0 = x` which near `0` is smooth and `K`-equivariant, and whose
differential at `0` is injective with range a complement of the orbit tangent space `𝔤 · x`. The
stabilizer needs to be an embedded Lie subgroup whose Lie algebra contains the isotropy algebra
`𝔤_x`. For a finite-dimensional `G` acting properly on a manifold these conditions on `K`
always hold (`TauCeti.exists_isLinearSlice_of_finiteDimensional`): the stabilizer is closed, hence
an embedded Lie subgroup by the closed-subgroup theorem
(`TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer`), with Lie algebra `𝔤_x`
(`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`). In infinite dimensions they are part
of the assumption of Diez–Rudolph that the stabilizer is a principal Lie subgroup. The other
assumptions of their general slice theorem (§3.1), that the orbit be a submanifold with an
invariant normal bundle, that the local addition be equivariant under all of `G`, and that `M` and
`T M` carry invariant metrics, are not needed: on Banach manifolds the inverse function theorem
replaces them.

A linear slice is the fibre of a tube: `[g, v] ↦ g • σ v` is a `G`-equivariant diffeomorphism from
`G ×_K W` onto an open neighbourhood of the orbit. This needs the manifold structure of `G ×_K W`,
which Tau Ceti has for finite-dimensional `G`
(`TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.Tube`).

## Proof

Let `𝔪` be a closed complement of the Lie algebra `𝔨` of `K` in `𝔤`; it exists because the
inclusion of an embedded Lie subgroup is a split immersion. Let `χ` be the chart slice
`m ↦ φ⁻¹ (φ 1 + m)` of `G` along `𝔪`. By the inverse function theorem for the action of `K` on `G`
by left multiplication, `(k, m) ↦ k * χ m` is a local diffeomorphism at `(1, 0)`, so the elements
`k * χ m` with `m` in any neighbourhood `O` of `0` form a neighbourhood of `1`
(`TauCeti.Lie.EmbeddedLieSubgroupData.exists_isCompl_mul_mem_nhds_one`). Since `𝔨 = 𝔤_x`, the
differential at `(0, 0)` of `Ψ (m, v) = χ m • σ v` is `(m, w) ↦ m_M(x) + dσ w`, which is bijective.
By the inverse function theorem, `Ψ` is a diffeomorphism of a neighbourhood `O × W₀` of `(0, 0)`,
giving (SL3). Since the action is proper, some neighbourhood of `x` is moved to meet itself only by
elements `k * χ m` with `m ∈ O` (`ProperSMul.exists_mem_nhds_subset_stabilizer_mul`). Let `W` be
the largest `K`-invariant subset of a small neighbourhood of `0`; it is open because `K` is compact
(`TauCeti.exists_isOpen_forall_smul_mem_subset`), and (SL1) holds on it. If `g • σ v = σ w` with
`v, w ∈ W`, then `g = k * χ m`, and `Ψ (m, v) = Ψ (0, k⁻¹ • w)`, so `m = 0` by injectivity of `Ψ`
and `g = k ∈ K`, which is (SL2).

## Main definitions

* `TauCeti.IsLinearSlice`: `σ` restricted to `W` parametrises a linear slice.

## Main results

* `TauCeti.exists_isLinearSlice_of_eventually`: **the slice theorem**. A map `σ`, smooth and
  `K`-equivariant near `0`, whose differential at `0` is injective with range a complement of
  `𝔤 · σ 0`, restricts to a linear slice on a `K`-invariant open neighbourhood of `0`.
* `TauCeti.exists_isLinearSlice_of_finiteDimensional`: the slice theorem for finite-dimensional
  `G`, where the conditions on the stabilizer are automatic.
* `TauCeti.IsLinearSlice.stabilizer_eq`: `K` is the stabilizer of the base point `σ 0`.
* `TauCeti.IsLinearSlice.surjective_mfderiv_smul`: the differential of `(g, v) ↦ g • σ v` is
  surjective at `(1, v)` for `v ∈ W`.
* `TauCeti.IsLinearSlice.injOn`, `TauCeti.IsLinearSlice.contMDiffOn`: a linear slice is injective
  and smooth on `W`; `TauCeti.IsLinearSlice.congr`: it depends only on `σ` on `W`.
* `TauCeti.IsLinearSlice.mono`, `TauCeti.IsLinearSlice.exists_isConnected`: a linear slice restricts
  to smaller invariant neighbourhoods of `0`, in particular to a connected one.

## References

* T. Diez and G. Rudolph, *Slice theorem and orbit type stratification in infinite dimensions*,
  Differential Geometry and its Applications **65** (2019), Section 2.2 (slices and linear
  slices) and Section 3.1 (the general slice theorem).
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25.
-/

public section

open Filter Function Set Manifold MulAction
open scoped Topology ContDiff Pointwise

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Definition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I : ModelWithCorners ℝ E H) (IM : ModelWithCorners ℝ EM HM) (K : Subgroup G)
  [DistribMulAction K V] in
/-- **Linear slices** (Diez–Rudolph, §2.2). The map `σ` parametrises, on the open neighbourhood `W`
of `0` in a space `V` on which the subgroup `K` of `G` acts additively, a slice at `σ 0`:

* `W` is `K`-invariant and `σ` is `K`-equivariant on `W`, so the slice `σ(W)` is `K`-invariant
  (SL1);
* every `g ∈ G` moving a point of `σ(W)` into `σ(W)` lies in `K` (SL2);
* for a smooth map `χ` with `χ 0 = 1` on an open neighbourhood `O` of `0` in a subspace `𝔪` of the
  model space of `G`, the map `(m, v) ↦ χ m • σ v` is a diffeomorphism of `O × W` onto an open
  subset of `M` (SL3).

Then `K` is the stabilizer of `σ 0` (`TauCeti.IsLinearSlice.stabilizer_eq`), and `σ` is injective
and smooth on `W` (`TauCeti.IsLinearSlice.injOn`, `TauCeti.IsLinearSlice.contMDiffOn`). -/
structure IsLinearSlice (σ : V → M) (W : Set V) : Prop where
  isOpen : IsOpen W
  zero_mem : (0 : V) ∈ W
  smul_mem : ∀ (k : K), ∀ v ∈ W, k • v ∈ W
  map_smul : ∀ (k : K), ∀ v ∈ W, σ (k • v) = (k : G) • σ v
  mem_of_smul_eq : ∀ (g : G), ∀ v ∈ W, ∀ w ∈ W, g • σ v = σ w → g ∈ K
  exists_partialDiffeomorph : ∃ (𝔪 : Submodule ℝ E) (χ : 𝔪 → G) (O : Set 𝔪)
      (Φ : PartialDiffeomorph (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (𝔪 × V) M ∞),
    IsOpen O ∧ (0 : 𝔪) ∈ O ∧ χ 0 = 1 ∧ ContMDiffOn 𝓘(ℝ, 𝔪) I ∞ χ O ∧
      Φ.source = O ×ˢ W ∧ ∀ p ∈ O ×ˢ W, Φ p = χ p.1 • σ p.2

namespace IsLinearSlice

variable {I : ModelWithCorners ℝ E H} {IM : ModelWithCorners ℝ EM HM} {K : Subgroup G}
  [DistribMulAction K V] {σ τ : V → M} {W : Set V}

/-- Every element of `K` fixes the base point `σ 0` of a linear slice, by (SL1) at `0`. -/
theorem smul_apply_zero (h : IsLinearSlice I IM K σ W) (k : K) : (k : G) • σ 0 = σ 0 := by
  rw [← h.map_smul k 0 h.zero_mem, smul_zero]

/-- `K` is the stabilizer of the base point `σ 0` of a linear slice: it fixes `σ 0` by (SL1), and
every element fixing `σ 0` lies in `K` by (SL2). -/
theorem stabilizer_eq (h : IsLinearSlice I IM K σ W) : stabilizer G (σ 0) = K :=
  Subgroup.ext fun g ↦ ⟨fun hg ↦ h.mem_of_smul_eq g 0 h.zero_mem 0 h.zero_mem
    (mem_stabilizer_iff.1 hg), fun hg ↦ mem_stabilizer_iff.2 (h.smul_apply_zero ⟨g, hg⟩)⟩

/-- A linear slice depends only on the values of `σ` on `W`. -/
theorem congr (h : IsLinearSlice I IM K σ W) (hστ : EqOn σ τ W) : IsLinearSlice I IM K τ W := by
  obtain ⟨hW, h0, hsmul, hmap, hmem, 𝔪, χ, O, Φ, hO, h0O, hχ0, hχ, hsrc, hΦ⟩ := h
  refine ⟨hW, h0, hsmul, fun k v hv ↦ ?_, fun g v hv w hw hgvw ↦ hmem g v hv w hw ?_,
    𝔪, χ, O, Φ, hO, h0O, hχ0, hχ, hsrc, fun p hp ↦ ?_⟩
  · rw [← hστ (hsmul k v hv), ← hστ hv]
    exact hmap k v hv
  · rwa [hστ hv, hστ hw]
  · rw [hΦ p hp, hστ hp.2]

/-- `σ` is injective on `W`: it is `(m, v) ↦ χ m • σ v` at `m = 0`. -/
theorem injOn (h : IsLinearSlice I IM K σ W) : InjOn σ W := by
  obtain ⟨𝔪, χ, O, Φ, -, h0O, -, -, hsrc, hΦ⟩ := h.exists_partialDiffeomorph
  intro v hv w hw hvw
  have hv' : ((0 : 𝔪), v) ∈ O ×ˢ W := ⟨h0O, hv⟩
  have hw' : ((0 : 𝔪), w) ∈ O ×ˢ W := ⟨h0O, hw⟩
  have heq : Φ (0, v) = Φ (0, w) := by
    rw [hΦ _ hv', hΦ _ hw']
    exact congrArg (χ 0 • ·) hvw
  exact congrArg Prod.snd (Φ.toPartialEquiv.injOn (hsrc ▸ hv') (hsrc ▸ hw') heq)

/-- `σ` is smooth on `W`: it is `(m, v) ↦ χ m • σ v` at `m = 0`. -/
theorem contMDiffOn (h : IsLinearSlice I IM K σ W) : ContMDiffOn 𝓘(ℝ, V) IM ∞ σ W := by
  obtain ⟨𝔪, χ, O, Φ, -, h0O, hχ0, -, hsrc, hΦ⟩ := h.exists_partialDiffeomorph
  refine (Φ.contMDiffOn.comp ((contMDiff_const (c := (0 : 𝔪))).prodMk
    (contMDiff_id (I := 𝓘(ℝ, V)))).contMDiffOn fun v hv ↦ hsrc ▸ ⟨h0O, hv⟩).congr fun v hv ↦ ?_
  rw [comp_apply, hΦ _ ⟨h0O, hv⟩]
  simp [hχ0]

/-- A linear slice restricts to every smaller `K`-invariant open neighbourhood of `0`. -/
theorem mono {W' : Set V} (h : IsLinearSlice I IM K σ W) (hW' : IsOpen W') (h0 : (0 : V) ∈ W')
    (hW'K : ∀ (k : K), ∀ v ∈ W', k • v ∈ W') (hle : W' ⊆ W) : IsLinearSlice I IM K σ W' := by
  obtain ⟨𝔪, χ, O, Φ, hO, h0O, hχ0, hχ, hsrc, hΦ⟩ := h.exists_partialDiffeomorph
  have hsub : O ×ˢ W' ⊆ Φ.source := hsrc ▸ prod_mono_right hle
  let Φ' : PartialDiffeomorph (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (𝔪 × V) M ∞ :=
    { toPartialEquiv := Φ.toPartialEquiv.restr (O ×ˢ W')
      open_source := Φ.open_source.inter (hO.prod hW')
      open_target :=
        Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target (hO.prod hW')
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  exact ⟨hW', h0, hW'K, fun k v hv ↦ h.map_smul k v (hle hv),
    fun g v hv w hw ↦ h.mem_of_smul_eq g v (hle hv) w (hle hw),
    𝔪, χ, O, Φ', hO, h0O, hχ0, hχ, inter_eq_right.2 hsub, fun p hp ↦ hΦ p ⟨hp.1, hle hp.2⟩⟩

/-- **Linear slices with connected base.** If `K` acts continuously on `V`, a linear slice restricts
to one whose base is a connected open neighbourhood of `0`, the connected component of `0`. -/
theorem exists_isConnected [ContinuousConstSMul K V] (h : IsLinearSlice I IM K σ W) :
    ∃ W' ⊆ W, IsConnected W' ∧ IsLinearSlice I IM K σ W' := by
  have h0 := mem_connectedComponentIn h.zero_mem
  refine ⟨connectedComponentIn W 0, connectedComponentIn_subset W 0,
    isConnected_connectedComponentIn_iff.2 h.zero_mem,
    h.mono h.isOpen.connectedComponentIn h0 (fun k v hv ↦ ?_) (connectedComponentIn_subset W 0)⟩
  -- The translate of the component by `k` is connected and contains `k • 0 = 0`.
  refine (isPreconnected_connectedComponentIn.image (k • ·)
    (continuous_const_smul k).continuousOn).subset_connectedComponentIn ⟨0, h0, smul_zero k⟩ ?_
    (mem_image_of_mem _ hv)
  rintro _ ⟨w, hw, rfl⟩
  exact h.smul_mem k w (connectedComponentIn_subset W 0 hw)

end IsLinearSlice

end Definition

section Differential

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Subgroup G} [DistribMulAction K V]

/-- The differential of the map `(g, v) ↦ g • σ v` of a linear slice `σ` is surjective at `(1, v)`
for every `v ∈ W`. -/
theorem IsLinearSlice.surjective_mfderiv_smul [ContMDiffSMul I IM ∞ G M] {σ : V → M} {W : Set V}
    (h : IsLinearSlice I IM K σ W) {v : V} (hv : v ∈ W) :
    Surjective (mfderiv (I.prod 𝓘(ℝ, V)) IM (fun p : G × V ↦ p.1 • σ p.2) (1, v)) := by
  have : ContMDiffSMul I IM 1 G M := .of_le (m := ∞) (by simp)
  -- The partial diffeomorphism of (SL3) gives a local section of `(g, v) ↦ g • σ v`.
  obtain ⟨𝔪, χ, O, Φ, hO, h0O, hχ0, hχ, hsrc, hΦ⟩ := h.exists_partialDiffeomorph
  have h0v : ((0 : 𝔪), v) ∈ O ×ˢ W := ⟨h0O, hv⟩
  have hΦ0 : Φ (0, v) = σ v := by rw [hΦ _ h0v, hχ0, one_smul]
  have hv' : σ v ∈ Φ.target := hΦ0 ▸ Φ.map_source' (hsrc ▸ h0v)
  have hsymm : Φ.symm (σ v) = (0, v) := by
    rw [← hΦ0]
    exact Φ.left_inv' (hsrc ▸ h0v)
  -- The section `x ↦ (χ m, w)` for `(m, w) = Φ⁻¹ x`.
  have hsymmd : ContMDiffAt IM (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) ∞ Φ.symm (σ v) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hv')
  have hχd : ContMDiffAt 𝓘(ℝ, 𝔪) I ∞ χ (Φ.symm (σ v)).1 :=
    hsymm ▸ hχ.contMDiffAt (hO.mem_nhds h0O)
  set f : M → G × V := fun x ↦ (χ (Φ.symm x).1, (Φ.symm x).2)
  have hf : ContMDiffAt IM (I.prod 𝓘(ℝ, V)) ∞ f (σ v) :=
    (hχd.comp (σ v) (contMDiffAt_fst.comp (σ v) hsymmd)).prodMk
      (contMDiffAt_snd.comp (σ v) hsymmd)
  have hfv : f (σ v) = (1, v) :=
    Prod.ext ((congrArg (fun q : 𝔪 × V ↦ χ q.1) hsymm).trans hχ0)
      (congrArg (fun q : 𝔪 × V ↦ q.2) hsymm)
  have hσ : MDifferentiableAt 𝓘(ℝ, V) IM σ v :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hv)).mdifferentiableAt (by simp)
  have hid : (fun p : G × V ↦ p.1 • σ p.2) ∘ f =ᶠ[𝓝 (σ v)] id := by
    filter_upwards [Φ.open_target.mem_nhds hv'] with x hx
    exact (hΦ _ (hsrc ▸ Φ.map_target' hx)).symm.trans (Φ.right_inv' hx)
  have hsurj := MDifferentiableAt.surjective_mfderiv_of_eventuallyEq_id (I := IM)
    (J := I.prod 𝓘(ℝ, V)) (hfv ▸ mdifferentiableAt_smul_slice hσ 1)
    (hf.mdifferentiableAt (by simp)) hid
  rwa [hfv] at hsurj

end Differential

section SliceTheorem

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M]

omit [CompleteSpace E] [LieGroup I ∞ G] [CompleteSpace EM] [IsManifold IM ∞ M] in
/-- The differential of `(m, v) ↦ χ m • σ v` at `(0, 0)` is `(m, w) ↦ m_M(σ 0) + dσ w`, when
`χ 0 = 1` and the differential of `χ` at `0` is the inclusion of `𝔪`. -/
private theorem mfderiv_smul_of_hasMFDerivAt_subtypeL {𝔪 : Submodule ℝ E} {χ : 𝔪 → G}
    (hχ0 : χ 0 = 1) (hdχ : HasMFDerivAt 𝓘(ℝ, 𝔪) I χ 0 𝔪.subtypeL) {σ : V → M}
    (hσd : MDifferentiableAt 𝓘(ℝ, V) IM σ 0) (m : 𝔪) (w : V) :
    mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (fun p : 𝔪 × V ↦ χ p.1 • σ p.2) (0, 0) (m, w) =
      fundamentalVectorField (I := I) (G := G) IM (m : E) (σ 0) + mfderiv 𝓘(ℝ, V) IM σ 0 w := by
  have : ContMDiffSMul I IM 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  have hP : MDifferentiableAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) (Prod.map χ id)
      ((0 : 𝔪), (0 : V)) :=
    hdχ.mdifferentiableAt.prodMap mdifferentiableAt_id
  have hP' : mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) (Prod.map χ id)
      ((0 : 𝔪), (0 : V)) (m, w) = ((m : E), w) := by
    rw [mfderiv_prodMap hdχ.mdifferentiableAt mdifferentiableAt_id]
    dsimp only
    rw [hdχ.mfderiv, mfderiv_id]
    rfl
  refine (mfderiv_comp_apply_of_eq ((0 : 𝔪), (0 : V))
    (mdifferentiableAt_smul_slice (G := G) hσd 1) hP
    (show Prod.map χ id ((0 : 𝔪), (0 : V)) = (1, 0) by simp [hχ0]) (m, w)).trans ?_
  rw [hP']
  exact mfderiv_smul_slice_apply hσd (m : E) w

/-- The differential of `(m, v) ↦ χ m • σ v` at `(0, 0)` is bijective, as `𝔤 = 𝔨 ⊕ 𝔪` with
`𝔨 = 𝔤_x`, and `T_x M = 𝔤 · x ⊕ range dσ`. -/
private theorem bijective_mfderiv_smul_of_isCompl (d : Lie.EmbeddedLieSubgroupData I K F)
    {𝔪 : Submodule ℝ E}
    (h𝔪 : let _ := d.chartedSpace
      IsCompl (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range
        (𝔪 : Submodule ℝ (GroupLieAlgebra I G)))
    {χ : 𝔪 → G} (hχ0 : χ 0 = 1) (hdχ : HasMFDerivAt 𝓘(ℝ, 𝔪) I χ 0 𝔪.subtypeL)
    {σ : V → M} (hσd : MDifferentiableAt 𝓘(ℝ, V) IM σ 0) (hKx : ∀ k : K, (k : G) • σ 0 = σ 0)
    (hiso : let _ := d.chartedSpace
      ((InfinitesimalAction.fundamental I G IM M).isotropy (σ 0)).toSubmodule ≤
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range)
    (hinj : Injective (mfderiv 𝓘(ℝ, V) IM σ 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (σ 0))
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM σ 0).toLinearMap)) :
    Bijective (mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (fun p : 𝔪 × V ↦ χ p.1 • σ p.2) (0, 0)) := by
  let _ := d.chartedSpace
  dsimp only at h𝔪 hiso
  -- The Lie algebra of `K` acts trivially at `σ 0`.
  have hDx (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
      InfinitesimalAction.fundamental I G IM M (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) (σ 0) =
        0 := by
    rw [InfinitesimalAction.fundamental_apply]
    exact K.subtype.fundamentalVectorField_groupLieAlgebraMap_eq_zero_of_forall_smul_eq hKx κ
  /- The differential is the linear map `L`. The inclusion `ι` of `𝔪` into the Lie algebra of `G`
  is that into `E`: the tangent Lie algebra `GroupLieAlgebra I G` is the model space by
  definition. -/
  let ι : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G := 𝔪.subtype
  set L := (((InfinitesimalAction.fundamental I G IM M).eval (σ 0)).comp ι).coprod
    (mfderiv 𝓘(ℝ, V) IM σ 0).toLinearMap with hL
  have hdΨ (m : 𝔪) (w : V) :
      mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (fun p : 𝔪 × V ↦ χ p.1 • σ p.2) (0, 0) (m, w) =
        L (m, w) := by
    refine (mfderiv_smul_of_hasMFDerivAt_subtypeL hχ0 hdχ hσd m w).trans ?_
    rw [hL, LinearMap.coprod_apply, LinearMap.comp_apply, InfinitesimalAction.eval_apply,
      InfinitesimalAction.fundamental_apply]
    -- `ι m` is `(m : E)`, by the definition of `GroupLieAlgebra I G` as the model space.
    rfl
  have hAL : ⇑(mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (fun p : 𝔪 × V ↦ χ p.1 • σ p.2) (0, 0)) =
      ⇑L := funext fun p ↦ hdΨ p.1 p.2
  have hLinj : Injective L := by
    rw [← LinearMap.ker_eq_bot, hL, LinearMap.ker_coprod_of_disjoint_range]
    · have hker : LinearMap.ker
          (((InfinitesimalAction.fundamental I G IM M).eval (σ 0)).comp ι) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun m hm ↦ ?_
        rw [LinearMap.mem_ker, LinearMap.comp_apply, InfinitesimalAction.eval_apply] at hm
        have h₁ : ι m ∈ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range :=
          hiso (((InfinitesimalAction.fundamental I G IM M).mem_isotropy_iff (σ 0)).2 hm)
        have h₂ : ι m ∈ (𝔪 : Submodule ℝ (GroupLieAlgebra I G)) := m.property
        exact Subtype.ext (Submodule.disjoint_def.1 h𝔪.disjoint _ h₁ h₂)
      rw [hker, LinearMap.ker_eq_bot.2 hinj, Submodule.prod_bot]
    · exact hcompl.disjoint.mono_left ((LinearMap.range_comp_le_range _ _).trans
        (InfinitesimalAction.orbitTangent_eq_range _ (σ 0)).ge)
  have hLsurj : Surjective L := by
    rw [← LinearMap.range_eq_top, hL, LinearMap.range_coprod, eq_top_iff, ← hcompl.sup_eq_top]
    refine sup_le_sup_right (fun v hv ↦ ?_) _
    obtain ⟨ξ, rfl⟩ := ((InfinitesimalAction.fundamental I G IM M).mem_orbitTangent_iff (σ 0)).1 hv
    obtain ⟨c, ⟨κ, rfl⟩, m, hm, rfl⟩ :=
      Submodule.mem_sup.1 (eq_top_iff.1 h𝔪.sup_eq_top (Submodule.mem_top (x := ξ)))
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [LinearMap.comp_apply, InfinitesimalAction.eval_apply, map_add, Pi.add_apply,
      ContinuousLinearMap.coe_coe, hDx, zero_add]
    -- `ι ⟨m, hm⟩` is `m`, by the definition of `GroupLieAlgebra I G` as the model space.
    rfl
  rw [hAL]
  exact ⟨hLinj, hLsurj⟩

variable [CompleteSpace V]

/-- `(m, v) ↦ χ m • σ v` is a local diffeomorphism at `(0, 0)`, by the inverse function theorem. -/
private theorem isLocalDiffeomorphAt_smul_of_isCompl (d : Lie.EmbeddedLieSubgroupData I K F)
    {𝔪 : Submodule ℝ E} [CompleteSpace 𝔪]
    (h𝔪 : let _ := d.chartedSpace
      IsCompl (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range
        (𝔪 : Submodule ℝ (GroupLieAlgebra I G)))
    {χ : 𝔪 → G} {t : Set 𝔪} (hχ : ContMDiffOn 𝓘(ℝ, 𝔪) I ∞ χ t) (ht : IsOpen t)
    (h0t : (0 : 𝔪) ∈ t) (hχ0 : χ 0 = 1) (hdχ : HasMFDerivAt 𝓘(ℝ, 𝔪) I χ 0 𝔪.subtypeL)
    {σ : V → M} (hσ : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) IM ∞ σ v)
    (hKx : ∀ k : K, (k : G) • σ 0 = σ 0)
    (hiso : let _ := d.chartedSpace
      ((InfinitesimalAction.fundamental I G IM M).isotropy (σ 0)).toSubmodule ≤
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range)
    (hinj : Injective (mfderiv 𝓘(ℝ, V) IM σ 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (σ 0))
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM σ 0).toLinearMap)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM ∞ (fun p : 𝔪 × V ↦ χ p.1 • σ p.2) (0, 0) := by
  -- `σ` is smooth on an open neighbourhood `s` of `0`.
  set s : Set V := interior {v | ContMDiffAt 𝓘(ℝ, V) IM ∞ σ v}
  have hs : IsOpen s := isOpen_interior
  have h0s : (0 : V) ∈ s := mem_interior_iff_mem_nhds.2 hσ
  have hσs : ContMDiffOn 𝓘(ℝ, V) IM ∞ σ s := fun v hv ↦
    (interior_subset hv : ContMDiffAt 𝓘(ℝ, V) IM ∞ σ v).contMDiffWithinAt
  have hΨ : ContMDiffOn (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM ∞ (fun p : 𝔪 × V ↦ χ p.1 • σ p.2)
      (t ×ˢ s) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := IM) (n := ∞)).comp_contMDiffOn
      ((hχ.comp (s := t ×ˢ s) contMDiffOn_fst fun _ hp ↦ hp.1).prodMk
        (hσs.comp (s := t ×ˢ s) contMDiffOn_snd fun _ hp ↦ hp.2))
  -- By the open mapping theorem, its bijective differential is a continuous linear equivalence.
  let A : 𝔪 × V →L[ℝ] EM :=
    mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) IM (fun p : 𝔪 × V ↦ χ p.1 • σ p.2) (0, 0)
  have hA : Bijective A := bijective_mfderiv_smul_of_isCompl d h𝔪 hχ0 hdχ
    (hσ.self_of_nhds.mdifferentiableAt (by simp)) hKx hiso hinj hcompl
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot_of_injective hA.1)
    (LinearMap.range_eq_top_of_surjective _ hA.2)
  exact isLocalDiffeomorphAt_of_mfderiv_eq hΨ (ht.prod hs) ⟨h0t, h0s⟩
    BoundarylessManifold.isInteriorPoint (by simp) (e := e) (ContinuousLinearMap.ext fun _ ↦ rfl)

variable [I.Boundaryless] [DistribMulAction K V] [ContinuousSMul K V]

/-- **The slice theorem for proper actions on Banach manifolds** (Diez–Rudolph, §3.1, with
equivariance only under the stabilizer). Let `G` act properly on `M`, let `K` be the stabilizer of
`σ 0`, an embedded Lie subgroup whose Lie algebra contains the isotropy algebra `𝔤_{σ 0}`, and let
`V` be a Banach space on which `K` acts continuously and linearly. Let `σ : V → M` be smooth and
`K`-equivariant near `0`, with differential at `0` injective with range a complement of the orbit
tangent space `𝔤 · σ 0`. Then `σ` restricts to a linear slice at `σ 0` on some `K`-invariant open
neighbourhood `W` of `0`.

In finite dimensions the conditions on `K` hold for every proper action
(`TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer`,
`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`). -/
theorem exists_isLinearSlice_of_eventually [ProperSMul G M] (d : Lie.EmbeddedLieSubgroupData I K F)
    {σ : V → M} (hσ : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) IM ∞ σ v)
    (hσK : ∀ᶠ v in 𝓝 0, ∀ k : K, σ (k • v) = (k : G) • σ v)
    (hK : (K : Set G) = stabilizer G (σ 0))
    (hiso : let _ := d.chartedSpace
      ((InfinitesimalAction.fundamental I G IM M).isotropy (σ 0)).toSubmodule ≤
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range)
    (hinj : Injective (mfderiv 𝓘(ℝ, V) IM σ 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (σ 0))
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM σ 0).toLinearMap)) :
    ∃ W : Set V, IsLinearSlice I IM K σ W := by
  let _ := d.chartedSpace
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hK ▸ ProperSMul.isCompact_stabilizer (G := G) (σ 0))
  have hKx (k : K) : (k : G) • σ 0 = σ 0 := by
    rw [← mem_stabilizer_iff, ← SetLike.mem_coe, ← hK]
    exact k.property
  -- A local section `χ : 𝔪 → G` of `G → G ⧸ K`, defined on an open neighbourhood `t` of `0`.
  obtain ⟨𝔪, χ, t, h𝔪c, h𝔪, ht, h0t, hχ, hχ0, hdχ, hU⟩ := d.exists_isCompl_mul_mem_nhds_one
  have : CompleteSpace 𝔪 := h𝔪c.completeSpace_coe
  -- `(m, v) ↦ χ m • σ v` is a diffeomorphism `Φ` near `(0, 0)`, on a product `O × W₀`.
  obtain ⟨Φ, hsrc, -, hΦ⟩ := (isLocalDiffeomorphAt_smul_of_isCompl d h𝔪 hχ ht h0t hχ0 hdχ hσ hKx
    hiso hinj hcompl).exists_partialDiffeomorph_eqOn Filter.univ_mem
  obtain ⟨O₀, hO₀, W₀, hW₀, hOW₀⟩ := mem_nhds_prod_iff.1 (Φ.open_source.mem_nhds hsrc)
  set O : Set 𝔪 := interior O₀ ∩ t
  have hO : IsOpen O := isOpen_interior.inter ht
  have h0O : (0 : 𝔪) ∈ O := ⟨mem_interior_iff_mem_nhds.2 hO₀, h0t⟩
  /- By properness, some neighbourhood `W'` of `σ 0` is moved to meet itself only by elements
  `k * χ m` with `m ∈ O`. Let `W` be a `K`-invariant open neighbourhood of `0` inside `W₀`, on which
  `σ` is equivariant and takes values in `W'`. -/
  obtain ⟨W', hW', hW'U⟩ :=
    ProperSMul.exists_mem_nhds_subset_stabilizer_mul (x := σ 0) (hU O (hO.mem_nhds h0O))
  obtain ⟨W, hW, h0W, hWK, hWsub⟩ := exists_isOpen_forall_smul_mem_subset (G := K)
    (fun k ↦ smul_zero k) (inter_mem (inter_mem hW₀ hσK)
      (hσ.self_of_nhds.continuousAt.preimage_mem_nhds hW'))
  have hOW : O ×ˢ W ⊆ Φ.source := fun p hp ↦ hOW₀ ⟨interior_subset hp.1.1, (hWsub hp.2).1.1⟩
  refine ⟨W, hW, h0W, hWK, fun k v hv ↦ (hWsub hv).1.2 k, ?_, ?_⟩
  · -- (SL2): `g • σ v = σ w` forces `g = k * χ m` with `Ψ (m, v) = Ψ (0, k⁻¹ • w)`, so `m = 0`.
    intro g v hv w hw hgvw
    have hg : g ∈ {g : G | (g • W' ∩ W').Nonempty} :=
      ⟨σ w, hgvw ▸ smul_mem_smul_set (show σ v ∈ W' from (hWsub hv).2), (hWsub hw).2⟩
    obtain ⟨g₁, hg₁, _, ⟨k₂, m, hm, rfl⟩, hgeq⟩ := hW'U hg
    let k : K := ⟨g₁, by rw [← SetLike.mem_coe, hK]; exact hg₁⟩ * k₂
    obtain rfl : g = (k : G) * χ m := by rw [← hgeq]; simp [k, mul_assoc]
    have hΨ : χ m • σ v = χ 0 • σ (k⁻¹ • w) := by
      rw [hχ0, one_smul, (hWsub hw).1.2 k⁻¹, ← hgvw, mul_smul, InvMemClass.coe_inv,
        inv_smul_smul]
    have hmv : (m, v) ∈ O ×ˢ W := ⟨hm, hv⟩
    have hkw : ((0 : 𝔪), k⁻¹ • w) ∈ O ×ˢ W := ⟨h0O, hWK k⁻¹ w hw⟩
    have heq := Φ.toPartialEquiv.injOn (hOW hmv) (hOW hkw)
      ((hΦ (hOW hmv)).symm.trans (hΨ.trans (hΦ (hOW hkw))))
    rw [show m = 0 from congrArg Prod.fst heq, hχ0, mul_one]
    exact k.property
  · -- (SL3): `Φ` restricted to `O × W`.
    refine ⟨𝔪, χ, O, Φ.restrOpen (O ×ˢ W) (hO.prod hW), hO, h0O, hχ0,
      hχ.mono inter_subset_right, ?_, fun p hp ↦ ?_⟩
    · rw [PartialDiffeomorph.restrOpen_source, inter_eq_right.2 hOW]
    · rw [PartialDiffeomorph.coe_restrOpen]
      exact (hΦ (hOW hp)).symm

/-- **The slice theorem for proper actions of finite-dimensional Lie groups.** Let a
finite-dimensional Lie group `G` act properly on a Banach manifold `M`, let `K` be the
stabilizer of `σ 0`, and let `V` be a Banach space on which `K` acts continuously and linearly. Let
`σ : V → M` be smooth and `K`-equivariant near `0`, with differential at `0` injective with range a
complement of the orbit tangent space `𝔤 · σ 0`. Then `σ` restricts to a linear slice at `σ 0` on
some `K`-invariant open neighbourhood `W` of `0`.

This is `TauCeti.exists_isLinearSlice_of_eventually`, whose conditions on `K` hold here: the
stabilizer is closed, hence an embedded Lie subgroup by the closed-subgroup theorem
(`TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer`), with Lie algebra the isotropy algebra
(`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`). -/
theorem exists_isLinearSlice_of_finiteDimensional [FiniteDimensional ℝ E] [ProperSMul G M]
    {σ : V → M} (hσ : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) IM ∞ σ v)
    (hσK : ∀ᶠ v in 𝓝 0, ∀ k : K, σ (k • v) = (k : G) • σ v)
    (hK : (K : Set G) = stabilizer G (σ 0)) (hinj : Injective (mfderiv 𝓘(ℝ, V) IM σ 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (σ 0))
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM σ 0).toLinearMap)) :
    ∃ W : Set V, IsLinearSlice I IM K σ W := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  obtain rfl : K = stabilizer G (σ 0) := SetLike.coe_injective hK
  obtain ⟨F', _, _, ⟨d⟩⟩ :=
    Lie.isEmbeddedLieSubgroup_iff.1 (Lie.isEmbeddedLieSubgroup_stabilizer (G := G) I (σ 0))
  exact exists_isLinearSlice_of_eventually d hσ hσK rfl
    (Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := IM) d).ge hinj hcompl

end SliceTheorem

end TauCeti
