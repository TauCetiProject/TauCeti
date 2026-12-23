/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Topology.Homeomorph.PreservingSet
public import TauCeti.Topology.Spectral.LocallySpectral
public import TauCeti.Topology.Spectral.Taut
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.Spectral.Prespectral
import TauCeti.Topology.Spectral.Quotient

/-!
# Quotients by contracting homeomorphisms

Let `γ` be a homeomorphism of a topological space `X`. It is *contracting to its fixed points* if
its fixed locus `X₀` is quasi-compact, every forward orbit eventually enters every open
neighbourhood of `X₀`, and every backward orbit starting outside `X₀` eventually leaves every
quasi-compact open subset. On a taut locally spectral space such a homeomorphism behaves away from
`X₀` like multiplication by `p` on `ℚ_[p] ∖ {0}`: `X₀` is closed, the powers of `γ` act freely and
properly discontinuously on `X ∖ X₀`, and the orbit space of `X ∖ X₀` is spectral. If moreover the
generalizations of each point form a chain, as they do in an analytic adic space, then the orbit map
is a covering map.

The results rest on a *trapping region*: a quasi-compact open neighbourhood `W` of `X₀` with
`γ(W) ⊆ W`. By tautness its closure is quasi-compact, hence is carried into `W` by some power of
`γ`. A quasi-compact subset `K` of `X ∖ X₀` is therefore contained in `γ⁻ᵃ(W) ∖ γᵇ(closure W)` for
some `a` and `b`, and `γⁿ(K)` is disjoint from `K` for all large `n`.

The space `X` need not be Hausdorff, and the orbit relation on `X ∖ X₀` need not be closed in the
product topology. So proper discontinuity alone does not provide open subsets with pairwise disjoint
translates. This is where the chain condition enters: it shows that a moved point and its translates
have no common generalization, and so have disjoint neighbourhoods. The orbit space is spectral
without the chain condition.

## Main definitions

* `Homeomorph.IsContractingToFixedPoints`: the contraction condition.

## Main results

* `Homeomorph.IsContractingToFixedPoints.isClosed_fixedPoints`: the fixed locus is closed.
* `Homeomorph.IsContractingToFixedPoints.zpow_apply_eq_self_iff`: no nontrivial power of `γ` fixes a
  point outside the fixed locus.
* `Homeomorph.IsContractingToFixedPoints.properlyDiscontinuousSMul`: the powers of `γ` act properly
  discontinuously on the complement of the fixed locus.
* `Homeomorph.IsContractingToFixedPoints.exists_isWanderingOpen`: if generalizations form chains,
  every point outside the fixed locus has an open neighbourhood whose translates by the powers of
  `γ` are pairwise disjoint.
* `Homeomorph.IsContractingToFixedPoints.isQuotientCoveringMap`: if generalizations form chains, the
  orbit map on the complement of the fixed locus is a covering map, hence a local homeomorphism.
* `Homeomorph.IsContractingToFixedPoints.spectralSpace_quotient`: the orbit space of the complement
  of the fixed locus is spectral.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Lemma II.2.17.
-/

public section

open Filter Function Set TauCeti Topology TopologicalSpace

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {γ : X ≃ₜ X} {K L W : Set X} {x : X}

/-- A homeomorphism `γ` is **contracting to its fixed points** if its fixed locus is quasi-compact,
every forward orbit eventually enters every open neighbourhood of the fixed locus, and the backward
orbit of every point outside the fixed locus eventually leaves every quasi-compact open subset.

On a taut locally spectral space the fixed locus is then a spectral space; see
`Homeomorph.IsContractingToFixedPoints.spectralSpace_fixedPoints`. -/
structure IsContractingToFixedPoints (γ : X ≃ₜ X) : Prop where
  /-- The fixed locus is quasi-compact. -/
  isCompact_fixedPoints : IsCompact (fixedPoints γ)
  /-- Forward orbits eventually enter every open neighbourhood of the fixed locus. -/
  eventually_iterate_mem (x : X) {U : Set X} : IsOpen U → fixedPoints γ ⊆ U →
    ∀ᶠ n in atTop, γ^[n] x ∈ U
  /-- Backward orbits of moved points eventually leave every quasi-compact open subset. -/
  eventually_symm_iterate_notMem {x : X} (hx : x ∉ fixedPoints γ) {U : Set X} : IsOpen U →
    IsCompact U → ∀ᶠ n in atTop, γ.symm^[n] x ∉ U

namespace IsContractingToFixedPoints

variable (hγ : γ.IsContractingToFixedPoints)
include hγ

/-- A homeomorphism of a nonempty space that is contracting to its fixed points has a fixed
point. -/
theorem nonempty_fixedPoints [Nonempty X] : (fixedPoints γ).Nonempty := by
  by_contra! h
  obtain ⟨_, hn⟩ := (hγ.eventually_iterate_mem (Classical.arbitrary X) isOpen_empty h.subset).exists
  exact hn

/-! ### Freeness -/

/-- The periodic points of a homeomorphism that is contracting to its fixed points are fixed. -/
theorem periodicPts_eq_fixedPoints [PrespectralSpace X] : periodicPts γ = fixedPoints γ := by
  refine Subset.antisymm (fun x ⟨n, hn, hx⟩ ↦ ?_) fun x hx ↦ ⟨1, one_pos, hx.isPeriodicPt 1⟩
  by_contra hxf
  obtain ⟨U, ⟨hUo, hUc⟩, hxU, -⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  obtain ⟨k, hk⟩ := ((tendsto_id.const_mul_atTop' hn).eventually
    (hγ.eventually_symm_iterate_notMem hxf hUo hUc)).exists
  have hx' : IsFixedPt γ.symm^[n * k] x :=
    (hx.mul_const k).to_leftInverse (LeftInverse.iterate γ.symm_apply_apply _)
  exact hk (hx'.eq.symm ▸ hxU)

/-- A nontrivial power of a homeomorphism that is contracting to its fixed points fixes no other
point. -/
theorem zpow_apply_eq_self_iff [PrespectralSpace X] (hx : x ∉ fixedPoints γ) {n : ℤ} :
    (γ ^ n) x = x ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hnat {k : ℕ} (hk : (γ ^ k) x = x) : k = 0 := by
    by_contra hk0
    exact hx (hγ.periodicPts_eq_fixedPoints ▸
      mk_mem_periodicPts (Nat.pos_of_ne_zero hk0) (by rwa [coe_pow] at hk))
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hnat (by simpa using h)
  · have hk := congrArg (γ ^ (k : ℤ)) h
    rw [← zpow_add_apply, add_neg_cancel, zpow_zero, one_apply, zpow_natCast] at hk
    simpa using hnat hk.symm

/-! ### Trapping regions -/

/-- A homeomorphism that is contracting to its fixed points has a **trapping region**: its fixed
locus has a quasi-compact open neighbourhood that it maps into itself. -/
theorem exists_isOpen_isCompact_mapsTo [PrespectralSpace X] :
    ∃ W, IsOpen W ∧ IsCompact W ∧ fixedPoints γ ⊆ W ∧ MapsTo γ W W := by
  obtain ⟨U, hfU, hUc⟩ := hγ.isCompact_fixedPoints.exists_isCompact_open_superset
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun n : ℕ ↦ γ^[n + 1] ⁻¹' U)
    (fun n ↦ U.isOpen.preimage (γ.continuous.iterate _)) fun x _ ↦ by
      obtain ⟨n, hn⟩ := ((tendsto_add_atTop_nat 1).eventually
        (hγ.eventually_iterate_mem x U.isOpen hfU)).exists
      exact mem_iUnion_of_mem n hn
  -- every point of `U` returns to `U` after at most `N` steps, so `N` translates of `U` suffice
  obtain ⟨N, hN⟩ := t.exists_nat_subset_range
  have hret : ∀ x ∈ U, ∃ n < N, γ^[n + 1] x ∈ U := fun x hx ↦ by
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨n, Finset.mem_range.1 (hN hn), hx⟩
  refine ⟨⋃ i ∈ Finset.range N, γ^[i] '' U,
    isOpen_biUnion fun i _ ↦ IsOpenMap.iterate γ.isOpenMap i _ U.isOpen,
    (Finset.range N).isCompact_biUnion fun i _ ↦ hUc.image (γ.continuous.iterate i), ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, -⟩ := hret x (hfU hx)
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hn)) ⟨x, hfU hx, (hx.iterate n).eq⟩
  · intro y hy
    simp only [mem_iUnion₂, Finset.mem_range, exists_prop] at hy ⊢
    obtain ⟨i, hi, u, hu, rfl⟩ := hy
    obtain h | rfl := (Nat.succ_le_of_lt hi).lt_or_eq
    · exact ⟨i + 1, h, u, hu, iterate_succ_apply' ..⟩
    · obtain ⟨n, hn, hun⟩ := hret u hu
      refine ⟨i - n, by lia, _, hun, ?_⟩
      rw [← iterate_add_apply, ← iterate_succ_apply' (f := γ)]
      congr 1
      lia

/-- If `W` is a trapping region of `γ` in a taut prespectral space, every quasi-compact set of moved
points lies in `γ⁻ᵃ(W) ∖ F` for some `a`, where `F` is the closed set `γᵇ(closure W)` for some
`b`. -/
theorem exists_mapsTo_disjoint_image_closure [PrespectralSpace X] [TautSpace X]
    (hWo : IsOpen W) (hWc : IsCompact W) (hfW : fixedPoints γ ⊆ W) (hW : MapsTo γ W W)
    (hK : IsCompact K) (hKf : Disjoint K (fixedPoints γ)) :
    ∃ a b : ℕ, MapsTo γ^[a] K W ∧ IsClosed (γ^[b] '' closure W) ∧
      Disjoint K (γ^[b] '' closure W) := by
  have hmono : Monotone fun n ↦ γ^[n] ⁻¹' W := monotone_nat_of_le_succ fun n x hx ↦ by
    rw [mem_preimage, iterate_succ_apply']
    exact hW hx
  have habs {C : Set X} (hC : IsCompact C) : ∃ n, MapsTo γ^[n] C W :=
    hC.elim_directed_cover (fun n ↦ γ^[n] ⁻¹' W) (fun n ↦ hWo.preimage (γ.continuous.iterate n))
      (fun x _ ↦ mem_iUnion.2 (hγ.eventually_iterate_mem x hWo hfW).exists) hmono.directed_le
  obtain ⟨a, ha⟩ := habs hK
  obtain ⟨m, hm⟩ := habs hWc.closure_of_tautSpace
  have hanti : Antitone fun n ↦ γ^[n] '' closure W := antitone_nat_of_succ_le fun n ↦ by
    rw [iterate_succ, image_comp]
    exact image_mono (hW.closure γ.continuous).image_subset
  have hclosed (n : ℕ) : IsClosed (γ^[n] '' closure W) := by
    rw [← coe_pow]
    exact (γ ^ n).isClosedMap _ isClosed_closure
  obtain ⟨b, hb⟩ := hK.elim_directed_cover (fun n ↦ (γ^[n] '' closure W)ᶜ)
    (fun n ↦ (hclosed n).isOpen_compl) (fun x hx ↦ by
      obtain ⟨n, hn⟩ := (hγ.eventually_symm_iterate_notMem (disjoint_left.1 hKf hx) hWo hWc).exists
      refine mem_iUnion.2 ⟨n + m, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rw [iterate_add_apply, (LeftInverse.iterate γ.symm_apply_apply n) _] at hn
      exact hn (hm hy)) (directed_of_isDirected_le fun _ _ h ↦
        compl_subset_compl.2 (hanti h))
  exact ⟨a, b, ha, hclosed b, subset_compl_iff_disjoint_right.1 hb⟩

/-! ### The fixed locus -/

/-- The fixed locus of a homeomorphism of a taut prespectral space that is contracting to its fixed
points is closed. -/
theorem isClosed_fixedPoints [PrespectralSpace X] [TautSpace X] : IsClosed (fixedPoints γ) := by
  obtain ⟨W, hWo, hWc, hfW, hW⟩ := hγ.exists_isOpen_isCompact_mapsTo
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  obtain ⟨-, b, -, hcl, hb⟩ := hγ.exists_mapsTo_disjoint_image_closure hWo hWc hfW hW
    isCompact_singleton (disjoint_singleton_left.2 hx)
  filter_upwards [hcl.isOpen_compl.mem_nhds (disjoint_singleton_left.1 hb)] with y hy hyf
  exact hy ⟨y, subset_closure (hfW hyf), (hyf.iterate b).eq⟩

/-- The fixed locus of a homeomorphism of a taut locally spectral space that is contracting to its
fixed points is a spectral space. -/
theorem spectralSpace_fixedPoints [TautSpace X] (hX : IsLocallySpectralSpace X) :
    SpectralSpace (fixedPoints γ) := by
  have := hX.prespectralSpace
  obtain ⟨U, hfU, hUc⟩ := hγ.isCompact_fixedPoints.exists_isCompact_open_superset
  have hU := U.isOpen.isOpenEmbedding_subtypeVal
  have : SpectralSpace U := spectralSpace_iff_isLocallySpectralSpace.2
    ⟨hU.isLocallySpectralSpace hX, isCompact_iff_compactSpace.1 hUc, .of_isOpenEmbedding hU⟩
  have := isCompact_iff_compactSpace.1 hγ.isCompact_fixedPoints
  have := (hγ.isClosed_fixedPoints.preimage (continuous_subtypeVal (p := (· ∈ U)))).spectralSpace
  exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange fun x hx ↦ ⟨⟨x, hfU hx⟩, rfl⟩).symm
    |>.isOpenEmbedding.spectralSpace

/-! ### Proper discontinuity -/

/-- Large iterates of a homeomorphism that is contracting to its fixed points move a quasi-compact
set of moved points off any other such set. -/
theorem eventually_disjoint_image_iterate [PrespectralSpace X] [TautSpace X] (hK : IsCompact K)
    (hL : IsCompact L) (hKf : Disjoint K (fixedPoints γ)) (hLf : Disjoint L (fixedPoints γ)) :
    ∀ᶠ n in atTop, Disjoint (γ^[n] '' K) L := by
  obtain ⟨W, hWo, hWc, hfW, hW⟩ := hγ.exists_isOpen_isCompact_mapsTo
  obtain ⟨a, -, ha, -⟩ := hγ.exists_mapsTo_disjoint_image_closure hWo hWc hfW hW hK hKf
  obtain ⟨-, b, -, -, hb⟩ := hγ.exists_mapsTo_disjoint_image_closure hWo hWc hfW hW hL hLf
  filter_upwards [eventually_ge_atTop (b + a)] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine disjoint_left.2 (forall_mem_image.2 fun x hx hxL ↦ disjoint_left.1 hb hxL
    ⟨γ^[j] (γ^[a] x), subset_closure (hW.iterate j (ha hx)), ?_⟩)
  rw [← iterate_add_apply, ← iterate_add_apply, add_right_comm]

/-- Every moved point has a quasi-compact open neighbourhood `K` that is disjoint from its images
under all large iterates of a homeomorphism that is contracting to its fixed points. -/
theorem exists_isOpen_isCompact_eventually_disjoint [PrespectralSpace X] [TautSpace X]
    (hx : x ∉ fixedPoints γ) :
    ∃ K, IsOpen K ∧ IsCompact K ∧ x ∈ K ∧ ∀ᶠ n in atTop, Disjoint (γ^[n] '' K) K := by
  obtain ⟨K, ⟨hKo, hKc⟩, hxK, hK⟩ := PrespectralSpace.isTopologicalBasis
    |>.exists_subset_of_mem_open (mem_compl hx) hγ.isClosed_fixedPoints.isOpen_compl
  have hKf : Disjoint K (fixedPoints γ) := subset_compl_iff_disjoint_right.1 hK
  exact ⟨K, hKo, hKc, hxK, hγ.eventually_disjoint_image_iterate hKc hKc hKf hKf⟩

/-- **Proper discontinuity.** The powers of a homeomorphism of a taut prespectral space that is
contracting to its fixed points act properly discontinuously on the complement of the fixed
locus. -/
theorem properlyDiscontinuousSMul [PrespectralSpace X] [TautSpace X] :
    ProperlyDiscontinuousSMul (Subgroup.zpowers γ.restrictComplFixedPoints)
      ((fixedPoints γ)ᶜ : Set X) where
  finite_disjoint_inter_image {K L} hK hL := by
    let δ := γ.restrictComplFixedPoints
    have hdisj (K : Set ((fixedPoints γ)ᶜ : Set X)) :
        Disjoint (Subtype.val '' K) (fixedPoints γ) :=
      disjoint_left.2 (forall_mem_image.2 fun x _ ↦ x.property)
    have key {K L : Set ((fixedPoints γ)ᶜ : Set X)} (hK : IsCompact K) (hL : IsCompact L) :
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ K, (δ ^ (n : ℤ)) x ∉ L := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hγ.eventually_disjoint_image_iterate
        (hK.image continuous_subtypeVal) (hL.image continuous_subtypeVal) (hdisj K) (hdisj L))
      refine ⟨N, fun n hn x hx hxL ↦ disjoint_left.1 (hN n hn)
        (mem_image_of_mem _ (mem_image_of_mem _ hx)) ⟨_, hxL, ?_⟩⟩
      rw [coe_restrictComplFixedPoints_zpow_apply, zpow_natCast, coe_pow]
    obtain ⟨N, hN⟩ := key hK hL
    obtain ⟨M, hM⟩ := key hL hK
    refine ((finite_Icc (-M : ℤ) N).image fun n ↦
      (⟨δ ^ n, n, rfl⟩ : Subgroup.zpowers δ)).subset ?_
    rintro ⟨_, n, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hxL⟩
    simp only [Subgroup.smul_def, Homeomorph.smul_def] at hxL
    refine ⟨n, ⟨?_, ?_⟩, rfl⟩
    · by_contra! hn
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by lia⟩
      have hkx : (δ ^ (k : ℤ)) ((δ ^ (-k : ℤ)) x) = x := by
        rw [← zpow_add_apply, add_neg_cancel, zpow_zero, one_apply]
      exact hM k (by lia) _ hxL (by rwa [← hkx] at hx)
    · by_contra! hn
      lift n to ℕ using by lia
      exact hN n (by lia) x hx hxL

/-! ### Wandering neighbourhoods and the orbit map -/

/-- Suppose that the generalizations of each point of a taut locally spectral space form a chain. If
`γ` is contracting to its fixed points, a moved point and its image under a positive iterate of `γ`
have disjoint neighbourhoods. -/
theorem disjoint_nhds_nhds_iterate [TautSpace X] (hX : IsLocallySpectralSpace X)
    (hchain : ∀ x : X, IsChain (· ⤳ ·) {y | y ⤳ x}) (hx : x ∉ fixedPoints γ) {n : ℕ}
    (hn : 0 < n) : Disjoint (𝓝 x) (𝓝 (γ^[n] x)) := by
  have := hX.prespectralSpace
  have hiter {g : X → X} (hg : Continuous g) {z : X} (hz : g z ⤳ z) (k : ℕ) : g^[k] z ⤳ z := by
    induction k with
    | zero => exact specializes_rfl
    | succ k ih => exact iterate_succ_apply g k z ▸ (hz.map (hg.iterate k)).trans ih
  -- a common generalization `z` is comparable with `γ⁻ⁿ z`, which also generalizes `x`
  refine hX.disjoint_nhds_nhds_iff.2 fun z hz hzn ↦ ?_
  have hzf : z ∉ fixedPoints γ := fun h ↦ hx (hz.mem_closed hγ.isClosed_fixedPoints h)
  obtain ⟨K, hKo, hKc, hzK, hK⟩ := hγ.exists_isOpen_isCompact_eventually_disjoint hzf
  have hw : γ.symm^[n] z ⤳ x := by
    simpa only [(LeftInverse.iterate γ.symm_apply_apply n) x] using
      hzn.map (γ.symm.continuous.iterate n)
  have htend : Tendsto (n * ·) atTop atTop := tendsto_id.const_mul_atTop' hn
  -- either way, one of the two semi-orbits of `z` returns to every neighbourhood of `z`
  obtain h | h := (hchain x).total hz hw
  · obtain ⟨k, hk⟩ := (htend.eventually hK).exists
    refine disjoint_left.1 hk (mem_image_of_mem _ hzK) ?_
    rw [iterate_mul]
    refine (hiter (γ.continuous.iterate n) ?_ k).mem_open hKo hzK
    simpa only [(RightInverse.iterate γ.apply_symm_apply n) z] using
      h.map (γ.continuous.iterate n)
  · obtain ⟨k, hk⟩ := (htend.eventually (hγ.eventually_symm_iterate_notMem hzf hKo hKc)).exists
    rw [iterate_mul] at hk
    exact hk ((hiter (γ.symm.continuous.iterate n) h k).mem_open hKo hzK)

/-- **Wandering neighbourhoods.** Suppose that the generalizations of each point of a taut locally
spectral space form a chain. If `γ` is contracting to its fixed points, every point outside the
fixed locus lies in a wandering open set of `γ`, that is, in an open set whose translates by the
powers of `γ` are pairwise disjoint (`Homeomorph.isWanderingOpen_iff_pairwise_disjoint_zpow`). -/
theorem exists_isWanderingOpen [TautSpace X] (hX : IsLocallySpectralSpace X)
    (hchain : ∀ x : X, IsChain (· ⤳ ·) {y | y ⤳ x}) (hx : x ∉ fixedPoints γ) :
    ∃ U, IsWanderingOpen γ U ∧ x ∈ U := by
  have := hX.prespectralSpace
  obtain ⟨K, hKo, -, hxK, hK⟩ := hγ.exists_isOpen_isCompact_eventually_disjoint hx
  -- all but finitely many translates of `K` avoid `K`; shrink `K` to deal with the others
  obtain ⟨N, hN⟩ := eventually_atTop.1 hK
  have hsmall : ∀ᶠ U in (𝓝 x).smallSets, ∀ n ∈ Iio N, 0 < n → Disjoint (γ^[n] '' U) U := by
    refine (eventually_all_finite (finite_Iio N)).2 fun n _ ↦
      eventually_imp_distrib_left.2 fun hn ↦ ?_
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      Filter.disjoint_iff.1 (hγ.disjoint_nhds_nhds_iterate hX hchain hx hn)
    refine eventually_smallSets.2 ⟨A ∩ γ^[n] ⁻¹' B,
      inter_mem hA ((γ.continuous.iterate n).continuousAt hB), fun U hU ↦ ?_⟩
    exact hAB.symm.mono (image_subset_iff.2 (hU.trans inter_subset_right))
      (hU.trans inter_subset_left)
  obtain ⟨U, hU, hUd⟩ := eventually_smallSets.1 hsmall
  refine ⟨interior U ∩ K, ⟨isOpen_interior.inter hKo, fun n hn ↦ ?_⟩,
    mem_interior_iff_mem_nhds.2 hU, hxK⟩
  obtain hnN | hnN := lt_or_ge n N
  · exact hUd _ (inter_subset_left.trans interior_subset) n hnN hn
  · exact (hN n hnN).mono (image_mono inter_subset_right) inter_subset_right

/-- If generalizations form chains, the non-wandering set of a homeomorphism of a taut locally
spectral space that is contracting to its fixed points is the fixed locus. -/
theorem nonwanderingSet_eq_fixedPoints [TautSpace X] (hX : IsLocallySpectralSpace X)
    (hchain : ∀ x : X, IsChain (· ⤳ ·) {y | y ⤳ x}) : nonwanderingSet γ = fixedPoints γ :=
  Subset.antisymm (fun _ hx ↦ by_contra fun hxf ↦
      notMem_nonwanderingSet_iff.2 (hγ.exists_isWanderingOpen hX hchain hxf) hx)
    fun _ hx ↦ hx.mem_nonwanderingSet

/-- **The orbit map is a covering map.** Suppose that the generalizations of each point of a taut
locally spectral space form a chain. If `γ` is contracting to its fixed points, the quotient map of
the complement of the fixed locus by the powers of `γ` is a covering map, and in particular a local
homeomorphism (`IsQuotientCoveringMap.isLocalHomeomorph`). -/
theorem isQuotientCoveringMap [TautSpace X] (hX : IsLocallySpectralSpace X)
    (hchain : ∀ x : X, IsChain (· ⤳ ·) {y | y ⤳ x}) :
    IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers γ.restrictComplFixedPoints)
        ((fixedPoints γ)ᶜ : Set X)))
      (Subgroup.zpowers γ.restrictComplFixedPoints) := by
  refine isQuotientCoveringMap_quotientMk_of_nonwanderingSet_eq_empty _
    (eq_empty_of_forall_notMem fun x ↦ ?_)
  obtain ⟨U, hU, hxU⟩ := hγ.exists_isWanderingOpen hX hchain x.property
  exact notMem_nonwanderingSet_iff.2 ⟨_, hU.preimage continuous_subtypeVal fun x ↦
    coe_restrictComplFixedPoints_apply γ x, hxU⟩

/-! ### The orbit space -/

/-- The orbit of a moved point under a homeomorphism `γ` that is contracting to its fixed points
passes through `W ∖ γ(W)`, for every quasi-compact open neighbourhood `W` of the fixed locus. -/
theorem exists_zpow_apply_mem_diff_image (hWo : IsOpen W) (hWc : IsCompact W)
    (hfW : fixedPoints γ ⊆ W) (hx : x ∉ fixedPoints γ) :
    ∃ m : ℤ, (γ ^ m) x ∈ W \ γ '' W := by
  have hbdd : ∃ b : ℤ, ∀ m : ℤ, (γ ^ m) x ∈ W → b ≤ m := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hγ.eventually_symm_iterate_notMem hx hWo hWc)
    refine ⟨-N, fun m hm ↦ ?_⟩
    by_contra! hlt
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -k := ⟨m.natAbs, by lia⟩
    exact hN k (by lia) (by simpa [← coe_pow] using hm)
  obtain ⟨n, hn⟩ := (hγ.eventually_iterate_mem x hWo hfW).exists
  -- take the first time at which the orbit is in `W`
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨n, by simpa using hn⟩
  refine ⟨m, hm, ?_⟩
  rintro ⟨v, hv, hvm⟩
  have hv' : (γ ^ (m - 1)) x = v := by
    rw [sub_eq_neg_add, zpow_add_apply, ← hvm]
    simp
  exact absurd (hmin (m - 1) (hv' ▸ hv)) (by lia)

/-- The orbit space of the complement of the fixed locus is quasi-compact, for a homeomorphism of a
prespectral space that is contracting to its fixed points. -/
theorem compactSpace_quotient [PrespectralSpace X] :
    CompactSpace (Quotient (MulAction.orbitRel (Subgroup.zpowers γ.restrictComplFixedPoints)
      ((fixedPoints γ)ᶜ : Set X))) := by
  obtain ⟨W, hWo, hWc, hfW, -⟩ := hγ.exists_isOpen_isCompact_mapsTo
  have hD : IsCompact (Subtype.val ⁻¹' (W \ γ '' W) : Set ((fixedPoints γ)ᶜ : Set X)) := by
    refine IsInducing.subtypeVal.isCompact_preimage' (hWc.diff (γ.isOpenMap _ hWo)) fun x hx ↦ ?_
    exact ⟨⟨x, fun hxf ↦ hx.2 ⟨x, hfW hxf, mem_fixedPoints_iff.1 hxf⟩⟩, rfl⟩
  refine ⟨(hD.image continuous_quotient_mk').of_isClosed_subset isClosed_univ fun y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  obtain ⟨m, hm⟩ := hγ.exists_zpow_apply_mem_diff_image hWo hWc hfW x.property
  exact ⟨(γ.restrictComplFixedPoints ^ m) x, by simpa using hm,
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨_, m, rfl⟩, by
      simp only [Subgroup.smul_def, Homeomorph.smul_def]⟩)⟩

/-- **The orbit space is spectral.** If `γ` is a homeomorphism of a taut locally spectral space that
is contracting to its fixed points, then the orbit space of the complement of the fixed locus by the
powers of `γ` is spectral. This is the last assertion of Fargues–Scholze, Lemma II.2.17; it does not
need the generalizations of a point to form a chain. -/
theorem spectralSpace_quotient [TautSpace X] (hX : IsLocallySpectralSpace X) :
    SpectralSpace (Quotient (MulAction.orbitRel (Subgroup.zpowers γ.restrictComplFixedPoints)
      ((fixedPoints γ)ᶜ : Set X))) := by
  have := hX.prespectralSpace
  have := hγ.properlyDiscontinuousSMul
  have hemb := hγ.isClosed_fixedPoints.isOpen_compl.isOpenEmbedding_subtypeVal
  have hX' := hemb.isLocallySpectralSpace hX
  have := QuasiSeparatedSpace.of_isOpenEmbedding hemb
  exact spectralSpace_iff_isLocallySpectralSpace.2
    ⟨isLocallySpectralSpace_quotient_orbitRel _ hX', hγ.compactSpace_quotient,
      quasiSeparatedSpace_quotient_orbitRel _ hX'⟩

end IsContractingToFixedPoints

end Homeomorph
