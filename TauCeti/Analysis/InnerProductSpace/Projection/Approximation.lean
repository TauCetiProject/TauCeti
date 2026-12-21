/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Approximation and expansion by orthogonal projections

Let `U i` be subspaces of an inner product space `E`, indexed along a filter `l`, such that every
vector is a limit along `l` of vectors `w i ∈ U i`; the subspaces need not be nested, as in a
sequence of finite-element spaces on refined meshes. By the best-approximation property, the
orthogonal projections onto `U i` then converge pointwise to the identity, and since they have
norm at most `1`, they also map convergent families to convergent families. Mathlib's
`Submodule.starProjection_tendsto_self` is the case of a monotone family with dense union.

For mutually orthogonal subspaces `V i` that admit orthogonal projections, every vector in the
closure of `⨆ i, V i` is the unconditional sum of its projections onto the `V i`. This expansion
requires no completeness assumption on `E` and yields the Wiener chaos expansion when applied
to the Wiener chaoses.

## Main results

* `Submodule.tendsto_starProjection_self_of_exists_tendsto`: if `v` is a limit of
  vectors of `U i`, the projections of `v` onto `U i` converge to `v`.
* `Submodule.tendsto_starProjection_of_tendsto`: if the projections onto `U i` converge to `v`
  at `v` and `v i → v`, then the projections of `v i` converge to `v`.
* `Submodule.tendsto_starProjection_self_of_tendsto_infDist`: if the distance of `v` to `U i`
  tends to `0`, the projections of `v` onto `U i` converge to `v`.
* `OrthogonalFamily.hasSum_starProjection`: for an orthogonal family of subspaces `V i`, every
  vector in the closure of their span is the sum of its projections onto the `V i`.
* `OrthogonalFamily.sum_norm_sq_starProjection_le` and
  `OrthogonalFamily.summable_norm_sq_starProjection`: Bessel's inequality for the projections of
  any vector onto an orthogonal family of subspaces.
* `TauCeti.tendsto_starProjection_span_finset_atTop`: the projections onto the spans of finite
  sets of vectors, directed by inclusion, converge strongly to the identity.
* `TauCeti.exists_finset_subset_forall_norm_sub_starProjection_span_lt`: on a compact set, the
  projections onto the spans of finite subsets of a set with dense span approximate the identity
  uniformly.

The lemmas `tendsto_starProjection_self_of_exists_tendsto` and
`tendsto_starProjection_of_tendsto` are adapted from local steps of
`tendsto_inner_galerkinCovariance` in
`MSSS/Lattice/SPDE.lean` of https://github.com/bjbraams/lean-MSSS.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace Submodule

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {l : Filter ι} {U : ι → Submodule 𝕜 E} [∀ i, (U i).HasOrthogonalProjection]

/-- If `v` is a limit along `l` of vectors `w i ∈ U i`, then the orthogonal projections
of `v` onto `U i` converge to `v`. -/
theorem tendsto_starProjection_self_of_exists_tendsto {v : E}
    (hv : ∃ w : ι → E, (∀ i, w i ∈ U i) ∧ Tendsto w l (𝓝 v)) :
    Tendsto (fun i ↦ (U i).starProjection v) l (𝓝 v) := by
  obtain ⟨w, hw, hlim⟩ := hv
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  calc ‖(U i).starProjection v - v‖ = ‖v - (U i).starProjection v‖ := norm_sub_rev _ _
    _ = ⨅ x : U i, ‖v - (x : E)‖ := starProjection_minimal v
    _ ≤ ‖v - w i‖ :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨w i, hw i⟩ : U i)
    _ = ‖w i - v‖ := norm_sub_rev _ _

/-- If the distance of `v` to `U i` tends to `0`, then the orthogonal projections of `v` onto
`U i` converge to `v`. -/
theorem tendsto_starProjection_self_of_tendsto_infDist {v : E}
    (hv : Tendsto (fun i ↦ Metric.infDist v (U i : Set E)) l (𝓝 0)) :
    Tendsto (fun i ↦ (U i).starProjection v) l (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_comm _ v, dist_starProjection_eq_infDist] using hv

/-- If the orthogonal projections onto `U i` converge to `v` at `v` and `v i → v`, then the
projections of `v i` onto `U i` converge to `v`. -/
theorem tendsto_starProjection_of_tendsto {v : ι → E} {v₀ : E}
    (hU : Tendsto (fun i ↦ (U i).starProjection v₀) l (𝓝 v₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ (U i).starProjection (v i)) l (𝓝 v₀) := by
  have herr : Tendsto (fun i ↦ (U i).starProjection (v i - v₀)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hv ⊢
    simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (U i).norm_starProjection_apply_le _) hv
  simpa only [map_sub, sub_add_cancel, zero_add] using herr.add hU

/-- **Expansion along an orthogonal family of subspaces.** If the subspaces `V i` are mutually
orthogonal and admit orthogonal projections, every vector `x` in the closure of their span is the
unconditional sum of its projections onto the `V i`. No completeness of `E` is needed: the
partial sum over a finite set `s` is the best approximation of `x` in `⨆ i ∈ s, V i`. -/
theorem _root_.OrthogonalFamily.hasSum_starProjection {V : ι → Submodule 𝕜 E}
    [∀ i, (V i).HasOrthogonalProjection]
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) {x : E}
    (hx : x ∈ (⨆ i, V i).topologicalClosure) :
    HasSum (fun i ↦ (V i).starProjection x) x := by
  classical
  -- For `v ∈ V i` with `i ∈ s`, `⟪v, ∑ j ∈ s, P_j x⟫ = ⟪v, P_i x⟫ = ⟪v, x⟫`.
  have horth (s : Finset ι) {u : E} (hu : u ∈ ⨆ i ∈ s, V i) :
      ⟪u, x - ∑ j ∈ s, (V j).starProjection x⟫_𝕜 = 0 := by
    rw [iSup_subtype'] at hu
    refine Submodule.iSup_induction _
      (motive := fun u ↦ ⟪u, x - ∑ j ∈ s, (V j).starProjection x⟫_𝕜 = 0) hu (fun i v hv ↦ ?_)
      (inner_zero_left _) fun u w hu hw ↦ by rw [inner_add_left, hu, hw, add_zero]
    rw [inner_sub_right, _root_.inner_sum, Finset.sum_eq_single_of_mem _ i.property fun j _ hj ↦ ?_,
      ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hv,
      sub_self]
    have := hV.eq_ite (i := i) (j := j) ⟨v, hv⟩ ((V j).orthogonalProjectionOnto x)
    rw [ite_eq_right (fun h ↦ hj h.symm)] at this
    simpa only [Submodule.starProjection_apply, Submodule.coe_subtypeₗᵢ,
      Submodule.subtype_apply] using this
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
  obtain ⟨a, ha, hxa⟩ := hx ε hε
  obtain ⟨s₀, has₀⟩ := Submodule.mem_iSup_iff_exists_finset.1 ha
  refine ⟨s₀, fun s hs ↦ ?_⟩
  set y := ∑ j ∈ s, (V j).starProjection x
  have hy : y ∈ ⨆ i ∈ s, V i := Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
    (Submodule.mem_iSup_of_mem hj (Submodule.starProjection_apply_mem _ x))
  have has : a ∈ ⨆ i ∈ s, V i :=
    (biSup_mono fun i hi ↦ hs hi : ⨆ i ∈ s₀, V i ≤ ⨆ i ∈ s, V i) has₀
  -- Pythagoras: `‖x - a‖ ^ 2 = ‖x - y‖ ^ 2 + ‖y - a‖ ^ 2`.
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (x - y) (y - a)
    (by rw [inner_eq_zero_symm]; exact horth s (Submodule.sub_mem _ hy has))
  rw [sub_add_sub_cancel] at hpyth
  rw [dist_eq_norm] at hxa
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - a), sq_nonneg ‖y - a‖]

/-- **Bessel's inequality for an orthogonal family of subspaces**, for finite sums: the squared
norms of the projections of `x` onto finitely many members add up to at most `‖x‖²`. -/
theorem _root_.OrthogonalFamily.sum_norm_sq_starProjection_le {V : ι → Submodule 𝕜 E}
    [∀ i, (V i).HasOrthogonalProjection]
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) (x : E) (s : Finset ι) :
    ∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set y := ∑ i ∈ s, (V i).starProjection x
  -- `(V i).subtypeₗᵢ` sends `orthogonalProjectionOnto x` to `starProjection x`, of the same norm
  have hy : ‖y‖ ^ 2 = ∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2 := by
    simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, ← Submodule.norm_coe,
      Submodule.coe_orthogonalProjectionOnto_apply] using
      hV.norm_sum (fun i ↦ (V i).orthogonalProjectionOnto x) s
  have hyx : ‖y‖ ^ 2 = RCLike.re ⟪y, x⟫_𝕜 := by
    rw [hy, _root_.sum_inner, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((V i).re_inner_starProjection_eq_normSq x).symm
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := hyx ▸ re_inner_le_norm y x
  rw [← hy]
  nlinarith [sq_nonneg (‖y‖ - ‖x‖)]

/-- **Bessel's inequality for an orthogonal family of subspaces**: the squared norms of the
projections of `x` onto the members are summable. -/
theorem _root_.OrthogonalFamily.summable_norm_sq_starProjection {V : ι → Submodule 𝕜 E}
    [∀ i, (V i).HasOrthogonalProjection]
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) (x : E) :
    Summable fun i ↦ ‖(V i).starProjection x‖ ^ 2 :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (hV.sum_norm_sq_starProjection_le x)

end Submodule

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open Filter Topology in
/-- The orthogonal projections onto the spans of finite sets of vectors, directed by inclusion,
converge strongly to the identity. -/
theorem tendsto_starProjection_span_finset_atTop (x : E) :
    Tendsto (fun s : Finset E ↦ (Submodule.span 𝕜 (s : Set E)).starProjection x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop {x}] with s hs
  exact (Submodule.starProjection_eq_self_iff.2
    (Submodule.subset_span (Finset.singleton_subset_iff.1 hs))).symm

/-- **Projections onto finite spans approximate uniformly on compact sets.** If a set `S` of
vectors spans a dense subspace of `E`, then for every compact set `K` and every `ε > 0` there is a
finite set `s ⊆ S` such that every `y ∈ K` lies within `ε` of its orthogonal projection onto the
span of `s`. Applied to the closure of the image of the unit ball under a compact operator `T`,
this shows that `T` is the uniform limit of the finite-rank operators `Π_s T`, with `Π_s` the
projections onto spans of vectors of `S`. -/
theorem exists_finset_subset_forall_norm_sub_starProjection_span_lt {S : Set E}
    (hS : Dense (Submodule.span 𝕜 S : Set E)) {K : Set E} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s : Finset E, (s : Set E) ⊆ S ∧
      ∀ y ∈ K, ‖y - (Submodule.span 𝕜 (s : Set E)).starProjection y‖ < ε := by
  classical
  -- Cover `K` by finitely many balls of radius `ε / 2`, and approximate each centre within `ε / 2`
  -- by a vector of the span of a finite subset of `S`.
  obtain ⟨t, -, ht, hKt⟩ := finite_cover_balls_of_compact hK (half_pos hε)
  have hz (x : E) : ∃ s : Finset E, (s : Set E) ⊆ S ∧
      ∃ z ∈ Submodule.span 𝕜 (s : Set E), ‖x - z‖ < ε / 2 := by
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hS.closure_eq.symm ▸ Set.mem_univ x) _
      (half_pos hε)
    obtain ⟨s, hsS, hzs⟩ := Submodule.mem_span_finite_of_mem_span hz
    exact ⟨s, hsS, z, hzs, by rwa [← dist_eq_norm]⟩
  choose s hsS z hzs hxz using hz
  refine ⟨ht.toFinset.biUnion s, by simpa using fun x _ ↦ hsS x, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hKt hy)
  -- The projection is the best approximation in the span, which contains `z x`.
  have hzx : z x ∈ Submodule.span 𝕜
      ((ht.toFinset.biUnion s : Finset E) : Set E) :=
    Submodule.span_mono
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem s (ht.mem_toFinset.2 hx))) (hzs x)
  rw [Submodule.starProjection_minimal]
  calc ⨅ w : Submodule.span 𝕜 ((ht.toFinset.biUnion s : Finset E) : Set E), ‖y - w‖
      ≤ ‖y - z x‖ :=
        ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨z x, hzx⟩ : Submodule.span 𝕜 _)
    _ ≤ ‖y - x‖ + ‖x - z x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [← dist_eq_norm]) (hxz x)
    _ = ε := add_halves ε

end TauCeti
