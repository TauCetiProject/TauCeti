/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Analysis.InnerProductSpace.SkewPartBasis
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LieGroup
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent.Continuous

/-!
# The dimension of the isometry group of a compact Riemannian manifold

Let `M` be a compact smooth boundaryless Riemannian manifold of dimension `n`, whose distance is
the Riemannian distance. Its isometry group `M ≃ᵢ M`, with the compact-open topology, is a Lie
group (`IsometryEquiv.exists_lieGroup`). This file bounds its dimension: if `M` has `k` connected
components, every model space `F` of a charted-space structure on `M ≃ᵢ M` has
`finrank ℝ F ≤ k * (n * (n + 1) / 2)`
(`IsometryEquiv.finrank_le_card_connectedComponents_mul`). For connected `M` this is the classical
bound `n * (n + 1) / 2` (`IsometryEquiv.finrank_le_of_preconnectedSpace`), attained by the round
sphere, whose isometry group is the orthogonal group `O(n + 1)`. In particular the isometry group
of a compact Riemannian manifold is a Lie group of dimension at most `k * (n * (n + 1) / 2)`
(`IsometryEquiv.exists_le_card_connectedComponents_mul_lieGroup`), and at most `n * (n + 1) / 2`
when `M` is connected (`IsometryEquiv.exists_le_lieGroup_of_preconnectedSpace`).

The factor `k` is needed: the disjoint union of two unit round `2`-spheres has the isometry group
`(O(3) × O(3)) ⋊ C₂`, of dimension `6 = 2 * 3`. The Riemannian distance between points of different
components is `⊤`, so `M` is an `EMetricSpace` here; in a `MetricSpace` it would have at most one
component.

## Main results

* `IsometryEquiv.finrank_le_card_connectedComponents_mul`: the dimension of the isometry group is
  at most the number of connected components times `n * (n + 1) / 2`.
* `IsometryEquiv.finrank_le_of_preconnectedSpace`: on a connected manifold it is at most
  `n * (n + 1) / 2`.
* `IsometryEquiv.exists_le_card_connectedComponents_mul_lieGroup`: the isometry group of a compact
  Riemannian manifold is a Lie group of dimension at most the number of connected components times
  `n * (n + 1) / 2`.
* `IsometryEquiv.exists_le_lieGroup_of_preconnectedSpace`: the isometry group of a compact connected
  Riemannian manifold is a Lie group of dimension at most `n * (n + 1) / 2`.

## Implementation notes

The bound is invariance of dimension (`IsOpen.finrank_le_of_continuousOn_of_injOn`) applied to
an explicit continuous map from a neighbourhood of the identity in `M ≃ᵢ M` to a real vector space
of dimension `k * (n + n * (n - 1) / 2)`, which is injective near the identity. Pick a point `p`
in each component and an orthonormal basis `b` of `T_p M`. An isometry `g` near the identity sends
`p` into the chart at `p`, and its differential at `p`, read in the tangent trivialization at `p`,
is an endomorphism `L g` of `T_p M` close to the identity. Record the chart coordinates of `g p`
(`n` numbers) and the entries `⟪b i, L g (b j)⟫ - ⟪b j, L g (b i)⟫` with `i < j` of the
skew-adjoint part of `L g` (`n * (n - 1) / 2` numbers).

If two isometries `g` and `h` near the identity give the same data, then `g p = h p`, and
`L g = L h ∘ A` for the orthogonal map `A = (dh_p)⁻¹ ∘ dg_p` of `T_p M`. With `L h = 1 + X` and
`A = 1 + Y`, orthogonality says that the self-adjoint part of `Y` is `-Y⋆Y / 2`, quadratic in
`Y`, and equality of the skew-adjoint parts of `L g` and `L h` says that the skew-adjoint part of
`Y` equals that of `-X Y` (`Module.Basis.inner_sub_inner_eq_of_forall_lt` recovers the whole
skew-adjoint part from its upper triangular entries). Hence `‖Y‖` is bounded by a multiple of
`(‖X‖ + ‖Y‖) * ‖Y‖`, which forces `Y = 0` when `X` and `Y` are small. So `g` and `h` agree on a
frame at `p`, and an isometry is determined by its values on one frame in each component
(`IsometryEquiv.exists_orthonormalBasis_isClosedEmbedding_tangentMap`).

## References

* S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer, 1972, Ch. II, §§1
  and 3 (the isometry group of a connected Riemannian manifold of dimension `n` is a Lie group of
  dimension at most `n * (n + 1) / 2`, through its free action on the orthonormal frame bundle).
* S. B. Myers and N. E. Steenrod, *The group of isometries of a Riemannian manifold*, Ann. of
  Math. (2) 40 (1939), 400–416.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold InnerProductSpace

/-- If `T` and `T ∘ A` are both within `1 / 4` of the identity, then `A` is within `2 / 3` of the
identity. -/
private theorem norm_sub_one_le_of_norm_comp_sub_one_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T A : V →L[ℝ] V} (hT : ‖T - 1‖ ≤ 1 / 4) (hTA : ‖T ∘L A - 1‖ ≤ 1 / 4) :
    ‖A - 1‖ ≤ 2 / 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
  -- `T (A - 1) = (T ∘ A - 1) - (T - 1)` is small, and `T` is close to the identity.
  have h1 : T ((A - 1) w) = (T ∘L A - 1) w - (T - 1) w := by simp
  have h2 : ‖T ((A - 1) w)‖ ≤ 1 / 4 * ‖w‖ + 1 / 4 * ‖w‖ := by
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add ((T ∘L A - 1).le_of_opNorm_le hTA w)
      ((T - 1).le_of_opNorm_le hT w))
  have h3 : ‖(T - 1) ((A - 1) w)‖ ≤ 1 / 4 * ‖(A - 1) w‖ := (T - 1).le_of_opNorm_le hT _
  have h4 : ‖(A - 1) w‖ ≤ ‖T ((A - 1) w)‖ + ‖(T - 1) ((A - 1) w)‖ := by
    simpa using norm_sub_le (T ((A - 1) w)) ((T - 1) ((A - 1) w))
  linarith

/-- An orthogonal map `A` such that `T` and `T ∘ A` are both within `1 / 4` of the identity and
have the same skew-adjoint part is the identity. -/
private theorem eq_one_of_inner_sub_inner_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {T A : V →L[ℝ] V} (hA : ∀ u w, ⟪A u, A w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hT : ‖T - 1‖ ≤ 1 / 4) (hTA : ‖T ∘L A - 1‖ ≤ 1 / 4)
    (hskew : ∀ u w, ⟪u, T (A w)⟫_ℝ - ⟪w, T (A u)⟫_ℝ = ⟪u, T w⟫_ℝ - ⟪w, T u⟫_ℝ) :
    A = 1 := by
  have hYle := norm_sub_one_le_of_norm_comp_sub_one_le hT hTA
  set X := T - 1
  set Y := A - 1 with hY
  have hTv (v : V) : T v = v + X v := by simp [X]
  have hAv (v : V) : A v = v + Y v := by simp [Y]
  -- The two hypotheses combine to `2 ⟪u, Y w⟫ = ⟪w, X (Y u)⟫ - ⟪u, X (Y w)⟫ - ⟪Y u, Y w⟫`.
  have key (u w : V) :
      2 * ⟪u, Y w⟫_ℝ = ⟪w, X (Y u)⟫_ℝ - ⟪u, X (Y w)⟫_ℝ - ⟪Y u, Y w⟫_ℝ := by
    have h1 := hskew u w
    have h2 := hA u w
    have hTA (v : V) : T (A v) = T v + Y v + X (Y v) := by
      rw [hAv, map_add, hTv (Y v)]
      abel
    rw [hTA, hTA] at h1
    rw [hAv, hAv] at h2
    simp only [inner_add_left, inner_add_right] at h1 h2
    rw [real_inner_comm w (Y u)] at h2
    linarith
  -- Hence `‖Y‖ ≤ ‖Y‖ / 4 + ‖Y‖ ^ 2 / 2`, which forces `Y = 0` as `‖Y‖ ≤ 2 / 3`.
  set y := ‖Y‖
  have hXY (v : V) : ‖X (Y v)‖ ≤ 1 / 4 * (y * ‖v‖) :=
    (X.le_of_opNorm_le hT (Y v)).trans
      (mul_le_mul_of_nonneg_left (Y.le_opNorm v) (by norm_num))
  have hbound : y ≤ y / 4 + y ^ 2 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hk := key (Y w) w
    rw [real_inner_self_eq_norm_sq] at hk
    have e1 : ⟪w, X (Y (Y w))⟫_ℝ ≤ ‖w‖ * (1 / 4 * (y * ‖Y w‖)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hXY (Y w)) (norm_nonneg w))
    have e2 : -⟪Y w, X (Y w)⟫_ℝ ≤ ‖Y w‖ * (1 / 4 * (y * ‖w‖)) := by
      rw [← inner_neg_right]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left (hXY w) (norm_nonneg _)
    have e3 : -⟪Y (Y w), Y w⟫_ℝ ≤ (y * ‖Y w‖) * (y * ‖w‖) := by
      rw [← inner_neg_right]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul (Y.le_opNorm _) (Y.le_opNorm _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq : 2 * ‖Y w‖ ^ 2 ≤ (y / 2 + y ^ 2) * ‖w‖ * ‖Y w‖ := by nlinarith
    rcases (norm_nonneg (Y w)).eq_or_lt with h | h
    · rw [← h]
      positivity
    · nlinarith [hsq]
  have hy0 : y = 0 := by nlinarith [norm_nonneg Y]
  have : Y = 0 := norm_eq_zero.1 hy0
  rwa [hY, sub_eq_zero] at this

namespace IsometryEquiv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

variable (I) in
/-- The differential at `p` of an isometry `g`, read in the tangent trivialization at `p`, as an
endomorphism of `T_p M`. It is meaningful when `g p` lies in the chart at `p`. -/
private def tangentCoord (p : M) (g : M ≃ᵢ M) : TangentSpace I p →L[ℝ] TangentSpace I p :=
  ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (g p)).comp
    (mfderiv I I g p)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem tangentCoord_apply_of_mem (p : M) {g : M ≃ᵢ M}
    (hg : g p ∈ (chartAt H p).source) (v : TangentSpace I p) :
    tangentCoord I p g v = ((trivializationAt E (TangentSpace I) p) (tangentMap I I g ⟨p, v⟩)).2 :=
  Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (F := E)
    (trivializationAt E (TangentSpace I) p) hg (mfderiv I I g p v)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem tangentCoord_one (p : M) : tangentCoord I p 1 = 1 := by
  simp only [tangentCoord, coe_one, mfderiv_id, id_eq]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H p),
    mfderiv_extChartAt_self]
  rfl

private theorem continuousOn_tangentCoord_apply (p : M) (v : TangentSpace I p) :
    ContinuousOn (fun g ↦ tangentCoord I p g v) {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} := by
  have hc : Continuous fun g : M ≃ᵢ M ↦ tangentMap I I g ⟨p, v⟩ :=
    (continuous_tangentMap (I := I) (J := I)).comp (continuous_id.prodMk continuous_const)
  refine (((trivializationAt E (TangentSpace I) p).continuousOn.comp hc.continuousOn
    fun g hg ↦ ?_).snd).congr fun g hg ↦ tangentCoord_apply_of_mem p hg v
  exact (trivializationAt E (TangentSpace I) p).mem_source.2 hg

private theorem continuousOn_tangentCoord (p : M) :
    ContinuousOn (tangentCoord I p) {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} :=
  (continuousOn_clm_apply (𝕜 := ℝ) (E := TangentSpace I p) (F := TangentSpace I p)).2
    (continuousOn_tangentCoord_apply p)

private theorem isOpen_setOf_apply_mem_chart_source (p : M) :
    IsOpen {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} :=
  (chartAt H p).open_source.preimage (continuous_eval_const p)

variable (I) in
/-- The isometries `g` with `g p` in the chart at `p` and differential at `p` within `1 / 4` of
the identity, read in the tangent trivialization at `p`. -/
private def frameNhd (p : M) : Set (M ≃ᵢ M) :=
  {g | g p ∈ (chartAt H p).source ∧ ‖tangentCoord I p g - 1‖ ≤ 1 / 4}

private theorem frameNhd_mem_nhds (p : M) : frameNhd I p ∈ 𝓝 (1 : M ≃ᵢ M) := by
  have hmem : (1 : M ≃ᵢ M) ∈ {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} := by simp
  have ho := (isOpen_setOf_apply_mem_chart_source p).mem_nhds hmem
  have hc : ContinuousAt (tangentCoord I p) 1 := (continuousOn_tangentCoord p).continuousAt ho
  have hlim : Tendsto (fun g ↦ ‖tangentCoord I p g - 1‖) (𝓝 (1 : M ≃ᵢ M)) (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero
      (E := TangentSpace I p →L[ℝ] TangentSpace I p)).1 hc
    simpa only [tangentCoord_one] using this
  filter_upwards [ho, hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with g hg hg'
  exact ⟨hg, hg'⟩

/-- The index set of the strictly upper triangular entries of an `n × n` matrix. -/
private abbrev UpperPairs (n : ℕ) := {x : Fin n × Fin n // x.1 < x.2}

private theorem finrank_upperPairs (n : ℕ) : finrank ℝ (UpperPairs n → ℝ) = n * (n - 1) / 2 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_product_filter_lt,
    Fintype.card_fin, Nat.choose_two_right]

/-- The frame coordinates at `k` points take values in a space of dimension
`k * (n * (n + 1) / 2)`. -/
private theorem finrank_pi_prod_upperPairs (k : ℕ) :
    finrank ℝ (Fin k → E × (UpperPairs (finrank ℝ E) → ℝ)) =
      k * (finrank ℝ E * (finrank ℝ E + 1) / 2) := by
  rw [Module.finrank_pi_fintype, Module.finrank_prod, finrank_upperPairs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm (finrank ℝ E) (finrank ℝ E + 1)]
  have h := Nat.triangle_succ (finrank ℝ E)
  rw [Nat.add_sub_cancel] at h
  exact congrArg (k * ·) (h.trans (add_comm _ _)).symm

variable (I) in
/-- The frame coordinates of an isometry `g` at `p`, relative to an orthonormal basis `b` of
`T_p M`: the chart coordinates of `g p`, and the strictly upper triangular entries of the
skew-adjoint part of the differential of `g` at `p`, read in the tangent trivialization at `p`. -/
private def frameCoord (p : M) (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I p))
    (g : M ≃ᵢ M) : E × (UpperPairs (finrank ℝ E) → ℝ) :=
  (extChartAt I p (g p), fun ij ↦
    ⟪b ij.val.1, tangentCoord I p g (b ij.val.2)⟫_ℝ -
      ⟪b ij.val.2, tangentCoord I p g (b ij.val.1)⟫_ℝ)

private theorem continuousOn_frameCoord (p : M)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I p)) :
    ContinuousOn (frameCoord I p b) {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} := by
  have hp : ContinuousOn (fun g : M ≃ᵢ M ↦ extChartAt I p (g p))
      {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} :=
    (continuousOn_extChartAt p).comp (continuous_eval_const p).continuousOn
      fun g hg ↦ by simpa using hg
  have hL (i j : Fin (finrank ℝ E)) : ContinuousOn (fun g ↦ ⟪b i, tangentCoord I p g (b j)⟫_ℝ)
      {g : M ≃ᵢ M | g p ∈ (chartAt H p).source} :=
    continuousOn_const.inner (continuousOn_tangentCoord_apply p (b j))
  exact hp.prodMk (continuousOn_pi.2 fun ij ↦ (hL _ _).sub (hL _ _))

/-- Two isometries in `frameNhd I p` with the same frame coordinates at `p` agree at `p`, with the
same differential there. -/
private theorem tangentMap_eq_of_frameCoord_eq (p : M)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I p)) {g h : M ≃ᵢ M}
    (hg : g ∈ frameNhd I p) (hh : h ∈ frameNhd I p) (he : frameCoord I p b g = frameCoord I p b h)
    (v : TangentSpace I p) : tangentMap I I g ⟨p, v⟩ = tangentMap I I h ⟨p, v⟩ := by
  have hq : g p = h p :=
    (extChartAt I p).injOn (by simpa using hg.1) (by simpa using hh.1) (congrArg Prod.fst he)
  -- `A = (dh_p)⁻¹ ∘ dg_p` is an orthogonal endomorphism of `T_p M` with `L g = L h ∘ A`.
  have hgloc := (g.toRiemannianIsometry I I).isLocalRiemannianIsometry
  have hhloc := (h.toRiemannianIsometry I I).isLocalRiemannianIsometry
  rw [coe_toRiemannianIsometry] at hgloc hhloc
  obtain ⟨e, he'⟩ := hhloc.exists_linearIsometryEquiv_eq_mfderiv p
  let A : TangentSpace I p →L[ℝ] TangentSpace I p :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (mfderiv I I g p)
  have hA : ∀ u w, ⟪A u, A w⟫_ℝ = ⟪u, w⟫_ℝ := by
    intro u w
    have h1 := e.symm.inner_map_map (mfderiv I I g p u) (mfderiv I I g p w)
    have h2 := hgloc.inner_mfderiv p u w
    rw [hq] at h2
    exact h1.trans h2
  have hLA : tangentCoord I p h ∘L A = tangentCoord I p g := by
    ext v
    have h3 : mfderiv I I h p (e.symm (mfderiv I I g p v)) = mfderiv I I g p v := by
      rw [← he']
      exact e.apply_symm_apply _
    change (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (h p)
        (mfderiv I I h p (e.symm (mfderiv I I g p v))) =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (g p) (mfderiv I I g p v)
    -- Rewriting `g p` to `h p` is type-correct as all the tangent spaces are `E`.
    rw [h3, hq]
  have hskew := b.toBasis.inner_sub_inner_eq_of_forall_lt (S := tangentCoord I p g)
    (T := tangentCoord I p h) fun i j hij ↦ by
      simpa only [frameCoord, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using
        congrFun (congrArg Prod.snd he) ⟨(i, j), hij⟩
  have hA1 : A = 1 := eq_one_of_inner_sub_inner_eq hA hh.2 (hLA ▸ hg.2) fun u w ↦ by
    simpa only [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply, hLA] using
      hskew u w
  have hL : tangentCoord I p g v = tangentCoord I p h v := by
    rw [← hLA, hA1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  rw [tangentCoord_apply_of_mem p hg.1, tangentCoord_apply_of_mem p hh.1] at hL
  have hsrc (k : M ≃ᵢ M) (hk : k p ∈ (chartAt H p).source) :
      tangentMap I I k ⟨p, v⟩ ∈ (trivializationAt E (TangentSpace I) p).source :=
    (trivializationAt E (TangentSpace I) p).mem_source.2 (by rwa [tangentMap_proj])
  refine (trivializationAt E (TangentSpace I) p).injOn (hsrc g hg.1) (hsrc h hh.1) ?_
  refine Prod.ext ?_ hL
  rw [Trivialization.coe_coe, Trivialization.coe_fst _ (hsrc g hg.1),
    Trivialization.coe_fst _ (hsrc h hh.1), tangentMap_proj, tangentMap_proj]
  exact hq

variable [CompactSpace M]

variable (I) in
include I in
/-- **The dimension of the isometry group of a compact Riemannian manifold.** If `M` has dimension
`n` and `k` connected components, then every model space `F` of a charted-space structure on the
isometry group `M ≃ᵢ M`, with the compact-open topology, has `finrank ℝ F ≤ k * (n * (n + 1) / 2)`.
For connected `M`, see `IsometryEquiv.finrank_le_of_preconnectedSpace`. -/
theorem finrank_le_card_connectedComponents_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F (M ≃ᵢ M)] :
    finrank ℝ F ≤
      Nat.card (ConnectedComponents M) * (finrank ℝ E * (finrank ℝ E + 1) / 2) := by
  obtain ⟨k, p, b, hp, hemb⟩ :=
    exists_orthonormalBasis_isClosedEmbedding_tangentMap (I := I) (M := M)
  -- Frame coordinates at one point of each component are continuous and injective near `1`.
  let U : Set (M ≃ᵢ M) := ⋂ c, frameNhd I (p c)
  have hU : U ∈ 𝓝 (1 : M ≃ᵢ M) := iInter_mem.2 fun c ↦ frameNhd_mem_nhds (p c)
  let Φ (g : M ≃ᵢ M) (c : Fin k) : E × (UpperPairs (finrank ℝ E) → ℝ) :=
    frameCoord I (p c) (b c) g
  have hΦc : ContinuousOn Φ U := continuousOn_pi.2 fun c ↦
    (continuousOn_frameCoord (p c) (b c)).mono fun g hg ↦ (mem_iInter.1 hg c).1
  have hΦi : InjOn Φ U := by
    intro g hg h hh hgh
    have key (c : Fin k) (v : TangentSpace I (p c)) :=
      tangentMap_eq_of_frameCoord_eq (p c) (b c) (mem_iInter.1 hg c) (mem_iInter.1 hh c)
        (congrFun hgh c) v
    have heval : (fun c ↦ (g (p c), fun i ↦ tangentMap I I g ⟨p c, b c i⟩)) =
        (fun c ↦ (h (p c), fun i ↦ tangentMap I I h ⟨p c, b c i⟩)) :=
      funext fun c ↦ Prod.ext (congrArg TotalSpace.proj (key c 0)) (funext fun i ↦ key c _)
    exact hemb.injective heval
  -- Read them in the chart of `M ≃ᵢ M` at `1` and apply invariance of dimension.
  let φ := chartAt F (1 : M ≃ᵢ M)
  have h1 : (1 : M ≃ᵢ M) ∈ φ.source := mem_chart_source F 1
  let V := φ.target ∩ φ.symm ⁻¹' interior U
  have hV : IsOpen V := φ.isOpen_inter_preimage_symm isOpen_interior
  have hVne : V.Nonempty :=
    ⟨φ 1, φ.map_source h1, by
      simpa only [mem_preimage, φ.left_inv h1] using mem_interior_iff_mem_nhds.2 hU⟩
  have hle := hV.finrank_le_of_continuousOn_of_injOn hVne (f := Φ ∘ φ.symm)
    (hΦc.comp (φ.continuousOn_symm.mono inter_subset_left) fun y hy ↦ interior_subset hy.2)
    fun y hy z hz hyz ↦ φ.symm.injOn hy.1 hz.1
      (hΦi (interior_subset hy.2) (interior_subset hz.2) hyz)
  rw [finrank_pi_prod_upperPairs] at hle
  rwa [← Nat.card_eq_of_bijective _ hp, Nat.card_eq_fintype_card, Fintype.card_fin]

variable (I) in
include I in
/-- **The dimension of the isometry group of a compact connected Riemannian manifold** is at most
`n * (n + 1) / 2`, where `n` is the dimension of the manifold: every model space `F` of a
charted-space structure on the isometry group `M ≃ᵢ M`, with the compact-open topology, has
`finrank ℝ F ≤ n * (n + 1) / 2`. The round sphere `Sⁿ` attains the bound. -/
theorem finrank_le_of_preconnectedSpace [PreconnectedSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F (M ≃ᵢ M)] :
    finrank ℝ F ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 :=
  (finrank_le_card_connectedComponents_mul I).trans <| by
    simpa using Nat.mul_le_mul_right (finrank ℝ E * (finrank ℝ E + 1) / 2)
      (Finite.card_le_one_iff_subsingleton.2 inferInstance :
        Nat.card (ConnectedComponents M) ≤ 1)

variable (I) in
include I in
/-- **The isometry group of a compact Riemannian manifold is a Lie group of dimension at most
`k * (n * (n + 1) / 2)`**, where `n` is the dimension of the manifold and `k` the number of its
connected components. For connected `M`, see
`IsometryEquiv.exists_le_lieGroup_of_preconnectedSpace`. -/
theorem exists_le_card_connectedComponents_mul_lieGroup :
    ∃ d ≤ Nat.card (ConnectedComponents M) * (finrank ℝ E * (finrank ℝ E + 1) / 2),
      ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin d)) (M ≃ᵢ M),
        letI := atlas
        LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (M ≃ᵢ M) := by
  obtain ⟨d, atlas, hG⟩ := exists_lieGroup I (M := M)
  let := atlas
  refine ⟨d, ?_, atlas, hG⟩
  simpa using finrank_le_card_connectedComponents_mul I (M := M) (F := EuclideanSpace ℝ (Fin d))

variable (I) in
include I in
/-- **The isometry group of a compact connected Riemannian manifold is a Lie group of dimension at
most `n * (n + 1) / 2`**, where `n` is the dimension of the manifold. -/
theorem exists_le_lieGroup_of_preconnectedSpace [PreconnectedSpace M] :
    ∃ d ≤ finrank ℝ E * (finrank ℝ E + 1) / 2,
      ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin d)) (M ≃ᵢ M),
        letI := atlas
        LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (M ≃ᵢ M) := by
  obtain ⟨d, hd, hG⟩ := exists_le_card_connectedComponents_mul_lieGroup I (M := M)
  refine ⟨d, hd.trans ?_, hG⟩
  simpa using Nat.mul_le_mul_right (finrank ℝ E * (finrank ℝ E + 1) / 2)
    (Finite.card_le_one_iff_subsingleton.2 inferInstance : Nat.card (ConnectedComponents M) ≤ 1)

end IsometryEquiv
