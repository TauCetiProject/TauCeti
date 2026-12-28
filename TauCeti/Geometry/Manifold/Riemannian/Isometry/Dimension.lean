/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Analysis.InnerProductSpace.SkewPart
public import TauCeti.Analysis.Normed.Ring.Units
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
`(‖X‖ + ‖Y‖) * ‖Y‖`, which forces `Y = 0` when `X` and `Y` are small
(`ContinuousLinearMap.eq_one_of_inner_sub_inner_eq`). So `g` and `h` agree on a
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
/-- The defining formula of `tangentCoord`, applied to a vector. The composition lemmas for
continuous linear maps do not rewrite `tangentCoord`, as the trivialization takes values in `E` and
`tangentCoord` in `T_p M`, which is `E` by definition. -/
private theorem tangentCoord_apply (p : M) (g : M ≃ᵢ M) (v : TangentSpace I p) :
    tangentCoord I p g v =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (g p) (mfderiv I I g p v) :=
  rfl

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
  ext v
  rw [tangentCoord_apply, coe_one, mfderiv_id, id_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H p),
    mfderiv_extChartAt_self]
  -- Both sides are now the identity applied to `v`. `ContinuousLinearMap.id_apply` does not rewrite
  -- the left side, whose outer identity map takes values in `E`; it is `v` as `T_p M` is `E` by
  -- definition.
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
    have hAv : A v = e.symm (mfderiv I I g p v) := ContinuousLinearMap.comp_apply _ _ v
    -- Rewriting `g p` to `h p` is type-correct as all the tangent spaces are `E`.
    rw [ContinuousLinearMap.comp_apply, tangentCoord_apply, tangentCoord_apply, hAv, h3, hq]
  have hskew := b.toBasis.inner_sub_inner_eq_of_forall_lt (S := tangentCoord I p g)
    (T := tangentCoord I p h) fun i j hij ↦ by
      simpa only [frameCoord, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using
        congrFun (congrArg Prod.snd he) ⟨(i, j), hij⟩
  have hAle : ‖A - 1‖ ≤ (1 / 4 + 1 / 4) / (1 - 1 / 4) :=
    NormedRing.norm_sub_one_le_of_norm_mul_sub_one_le (t := tangentCoord I p h) (by norm_num) hh.2
      (by rw [ContinuousLinearMap.mul_def, hLA]; exact hg.2)
  have hA1 : A = 1 := ContinuousLinearMap.eq_one_of_inner_sub_inner_eq (T := tangentCoord I p h) hA
    (by linarith [hh.2]) fun u w ↦ by
      simpa only [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply, hLA,
        real_inner_comm w] using hskew u w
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
  obtain ⟨d, atlas, hG⟩ := exists_lieGroup I (M := M)
  let := atlas
  refine ⟨d, ?_, atlas, hG⟩
  simpa using finrank_le_of_preconnectedSpace I (M := M) (F := EuclideanSpace ℝ (Fin d))

end IsometryEquiv
