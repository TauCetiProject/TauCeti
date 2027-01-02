/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Normed.Module.FiniteDimension.Separable

/-!
# Approximation and expansion by orthogonal projections

Let `U i` be subspaces of an inner product space `E`, indexed along a filter `l`, such that every
vector is a limit along `l` of vectors `w i ∈ U i`; the subspaces need not be nested, as in a
sequence of finite-element spaces on refined meshes. By the best-approximation property, the
orthogonal projections onto `U i` then converge pointwise to the identity, and since they have
norm at most `1`, they also map convergent families to convergent families. Mathlib's
`Submodule.starProjection_tendsto_self` is the case of a monotone family with dense union. For
every separable set there is an increasing sequence of finite-dimensional subspaces whose
projections converge pointwise to the identity on its closure.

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
* `TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_starProjection`:
  for a separable set `S`, the projections onto the members of some increasing sequence of
  finite-dimensional subspaces converge to the identity at every point of the closure
  of `S`.
* `OrthogonalFamily.hasSum_starProjection`: for an orthogonal family of subspaces `V i`, every
  vector in the closure of their span is the sum of its projections onto the `V i`.
* `OrthogonalFamily.starProjection_eq_of_hasSum`: if `x` is the sum of vectors `f i ∈ V i`, then
  `f i` is the projection of `x` onto `V i`.
* `OrthogonalFamily.sum_norm_sq_starProjection_le` and
  `OrthogonalFamily.summable_norm_sq_starProjection`: Bessel's inequality for the projections of
  any vector onto an orthogonal family of subspaces.
* `Orthonormal.hasSum_inner_smul_of_mem_topologicalClosure`: every vector in the closed span of an
  orthonormal family `v` is the sum of `⟪v i, x⟫ • v i`.
* `Orthonormal.hasSum_norm_sq_inner_starProjection`: the squares `‖⟪v i, x⟫‖ ^ 2` sum to the squared
  norm of the projection of `x` onto the closed span of `v`.
* `TauCeti.tendsto_starProjection_span_finset_atTop`: the projections onto the spans of finite
  sets of vectors, directed by inclusion, converge strongly to the identity.

The lemmas `tendsto_starProjection_self_of_exists_tendsto` and
`tendsto_starProjection_of_tendsto` are adapted from local steps of
`tendsto_inner_galerkinCovariance` in
`MSSS/Lattice/SPDE.lean` of https://github.com/bjbraams/lean-MSSS.
The statement of
`TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_starProjection` is
adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne.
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

/-- **Finite-dimensional approximation of a separable set.** For a separable subset `S` of an inner
product space, there is an increasing sequence of finite-dimensional subspaces such that the
orthogonal projections onto them converge pointwise to the identity on the closure of `S`. -/
theorem _root_.TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_starProjection
    {S : Set E} (hS : TopologicalSpace.IsSeparable S) :
    ∃ (V : ℕ → Submodule 𝕜 E) (_ : ∀ n, FiniteDimensional 𝕜 (V n)), Monotone V ∧
      ∀ x ∈ closure S, Tendsto (fun n ↦ (V n).starProjection x) atTop (𝓝 x) := by
  obtain ⟨V, hV, hfin, hlim⟩ := hS.exists_monotone_finiteDimensional_tendsto_infDist 𝕜
  exact ⟨V, hfin, hV, fun x hx ↦ tendsto_starProjection_self_of_tendsto_infDist (hlim x hx)⟩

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

/-- **Uniqueness of the expansion along an orthogonal family of subspaces.** If the subspaces `V i`
are mutually orthogonal and `x` is the sum of vectors `f i ∈ V i`, then `f i` is the projection of
`x` onto `V i`. -/
theorem _root_.OrthogonalFamily.starProjection_eq_of_hasSum {V : ι → Submodule 𝕜 E}
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) {f : ι → E}
    (hf : ∀ i, f i ∈ V i) {x : E} (hx : HasSum f x) (i : ι) [(V i).HasOrthogonalProjection] :
    (V i).starProjection x = f i := by
  refine (hx.mapL (V i).starProjection).unique ?_
  rw [← starProjection_eq_self_iff.2 (hf i)]
  refine hasSum_single i fun j hj ↦ (starProjection_apply_eq_zero_iff _).2 ?_
  exact (hV.isOrtho hj).le (hf j)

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

/-- **Orthonormal expansion on the closed span.** Every vector `x` in the closure of the span of an
orthonormal family `v` is the unconditional sum `∑ i, ⟪v i, x⟫ • v i`. The space need not be
complete, and its seminorm need not be a norm. -/
theorem _root_.Orthonormal.hasSum_inner_smul_of_mem_topologicalClosure {F : Type*}
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] {v : ι → F}
    (hv : Orthonormal 𝕜 v) {x : F} (hx : x ∈ (span 𝕜 (Set.range v)).topologicalClosure) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x := by
  -- Orthogonal projections need a norm, so the expansion is proved in the separation quotient.
  let q := SeparationQuotient.mkCLM 𝕜 F
  have hq : Topology.IsInducing q := SeparationQuotient.isInducing_mk
  have hinner (y z : F) : ⟪q y, q z⟫_𝕜 = ⟪y, z⟫_𝕜 := SeparationQuotient.inner_mk_mk y z
  have hqv : Orthonormal 𝕜 (q ∘ v) :=
    ⟨hv.1, fun i j hij ↦ (hinner _ _).trans (hv.2 hij)⟩
  have hqx : q x ∈ (span 𝕜 (Set.range (q ∘ v))).topologicalClosure := by
    rw [Set.range_comp]
    exact map_mem_closure q.continuous hx fun y hy ↦
      (map_span q.toLinearMap _).le (mem_map_of_mem hy)
  have hV := TauCeti.orthogonalFamily_span_singleton_iff.2 hqv.2
  rw [span_range_eq_iSup] at hqx
  refine (hq.hasSum_iff _ _).1 ((hV.hasSum_starProjection hqx).congr_fun fun i ↦ ?_)
  rw [starProjection_unit_singleton 𝕜 (hqv.1 i)]
  simp [hinner]

/-- **Parseval's identity for the projection onto the closed span.** For an orthonormal family `v`
and every vector `x`, the squares `‖⟪v i, x⟫‖ ^ 2` sum to the squared norm of the orthogonal
projection of `x` onto the closed span of `v`. -/
theorem _root_.Orthonormal.hasSum_norm_sq_inner_starProjection {v : ι → E}
    [(span 𝕜 (Set.range v)).topologicalClosure.HasOrthogonalProjection]
    (hv : Orthonormal 𝕜 v) (x : E) :
    HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)
      (‖(span 𝕜 (Set.range v)).topologicalClosure.starProjection x‖ ^ 2) := by
  set U := (span 𝕜 (Set.range v)).topologicalClosure
  have hvU (i : ι) : v i ∈ U := le_topologicalClosure _ (subset_span ⟨i, rfl⟩)
  have hcoeff (i : ι) : ⟪v i, U.starProjection x⟫_𝕜 = ⟪v i, x⟫_𝕜 := by
    rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 (hvU i)]
  have h := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
    (fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hv.2 hij])
    (hv.hasSum_inner_smul_of_mem_topologicalClosure (U.starProjection_apply_mem x))
  simpa only [norm_smul, hv.1, mul_one, hcoeff] using h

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

end TauCeti
