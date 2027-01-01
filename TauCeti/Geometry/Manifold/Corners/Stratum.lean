/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Corners.Depth
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The depth strata of a manifold with corners

A manifold with corners `M` is partitioned by the depth of its points
(`ModelWithCorners.depth`): its *depth-`k` stratum* `I.depthStratum M k` is the set of points of
depth `k`. The depth-zero stratum is the interior and is open; on a manifold with boundary
modelled on the half-space the depth-one stratum is the boundary, and there are no strata of depth
greater than one. The strata of higher depth are the edges and vertices of the corners: on the
cube `[0, 1]³` the strata of depth `0, 1, 2, 3` are the open cube, the six open faces, the twelve
open edges and the eight vertices.

The main point of this file is that on a manifold over a *region model* every stratum is itself a
manifold, without boundary and of the expected dimension. A region model is a model with corners
`J` on `ℝⁿ` whose range is cut out by the nonnegativity of the coordinates of a set `S`:
`range J = {z | ∀ i ∈ S, 0 ≤ z i}`. The quadrant `[0, ∞)ⁿ` (`S` = everything) and the half-space
(`S = {0}`) are region models, and so is `[0, ∞)ᵏ × ℝⁿ⁻ᵏ`. On the quadrant `[0, ∞)²`
the boundary, an L-shaped union of two half-axes, is not a smooth submanifold of `ℝ²` at the
origin, where it has a corner, whereas its strata, the two open half-axes, of depth `1`, and the
origin, of depth `2`, are. The depth-`k` stratum of a `C^1` manifold over a region model on `ℝⁿ`
is a manifold modelled on `ℝⁿ⁻ᵏ` (`TauCeti.depthStratumChartedSpaceOfRangeEq`), of class `C^r`
whenever the ambient manifold is (`TauCeti.isManifold_depthStratum_of_range_eq`), and its
inclusion is a `C^r` smooth embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_depthStratum_of_range_eq`).
On the quadrant this structure is an instance (`TauCeti.depthStratumChartedSpace`,
`TauCeti.isManifold_depthStratum`, `TauCeti.isSmoothEmbedding_subtypeVal_depthStratum`). The
ambient `C^1` structure (`[IsManifold J 1 M]`) is needed already to form the charts: without it the
depth may depend on the chart. Its topology is the subspace topology, so it inherits Hausdorffness
and second countability from `M`. This is what lets
statements proved for manifolds without boundary, such as Sard's theorem, be applied to manifolds
with corners one stratum at a time.

The charts are read off the ambient charts. A point `p` of depth `k` is sent by the preferred
chart at `p`, read through `J`, to a point of the region with exactly `k` vanishing coordinates in
`S`. Near `p` the other coordinates of `S` stay positive, so there the points of depth `k` are
exactly those at which the same `k` coordinates vanish
(`ModelWithCorners.depth_eq_card_filter_chartAt_of_range_eq`, which uses the chart independence of
the depth). Deleting these coordinates gives a chart of the stratum at `p`; its inverse inserts
zeros and, to stay in the range of `J` off the chart target, clamps the coordinates of `S` at `0`. A
transition map between two such charts is an ambient transition map restricted to a coordinate face
and composed with linear coordinate maps, so it is `C^r`.

## Main definitions

* `ModelWithCorners.depthStratum`: the depth-`k` stratum of a manifold with corners.
* `TauCeti.depthStratumChartedSpaceOfRangeEq`: the charted-space structure on the depth-`k`
  stratum of a `C^1` manifold over a region model on `ℝⁿ`, modelled on
  `EuclideanSpace ℝ (Fin (n - k))`.
* `TauCeti.depthStratumChartedSpace`: the instance it gives on manifolds modelled on `[0, ∞)ⁿ`.

## Main results

* `ModelWithCorners.iUnion_depthStratum`, `ModelWithCorners.pairwise_disjoint_depthStratum`,
  `ModelWithCorners.depthStratum_eq_empty_of_finrank_lt`: the strata partition the manifold, and
  only the strata of depth at most its dimension are nonempty.
* `ModelWithCorners.depthStratum_zero`: the depth-zero stratum is the interior.
* `ModelWithCorners.depthStratum_modelWithCornersEuclideanHalfSpace_one`,
  `ModelWithCorners.depthStratum_modelWithCornersEuclideanHalfSpace_eq_empty_of_one_lt`: on a
  manifold modelled on the half-space, the depth-one stratum is the boundary and there are no
  strata of higher depth.
* `TauCeti.card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq`,
  `TauCeti.card_filter_chartAt_eq_of_mem_depthStratum`: on a `C^1` manifold over a region model, a
  point of the depth-`k` stratum has exactly `k` vanishing coordinates of `S` in its preferred
  chart; on the quadrant, exactly `k` vanishing coordinates.
* `TauCeti.depthStratumChartedSpaceOfRangeEq_atlas`,
  `TauCeti.depthStratumChartedSpaceOfRangeEq_chartAt_source` and its companions,
  `TauCeti.isManifold_depthStratum_of_range_eq`,
  `TauCeti.isImmersion_subtypeVal_depthStratum_of_range_eq`,
  `TauCeti.isSmoothEmbedding_subtypeVal_depthStratum_of_range_eq`: the charts of the stratum over a
  region model, and the stratum is a boundaryless `C^r` manifold whose inclusion is a `C^r` smooth
  embedding.
* `TauCeti.depthStratumChartedSpace_eq`: the quadrant instance is the charted space over the
  region model `𝓡c n`, so results over region models specialize to it.
* `TauCeti.depthStratumChartedSpace_atlas`, `TauCeti.depthStratumChartedSpace_chartAt_source` and
  its companions: the atlas of the stratum is the range of its preferred charts, which read the
  ambient preferred charts with the vanishing coordinates deleted.
* `TauCeti.isManifold_depthStratum`: the depth-`k` stratum of a `C^1` manifold modelled on the
  quadrant that is `C^r` is a `C^r` manifold without boundary.
* `TauCeti.isImmersion_subtypeVal_depthStratum`,
  `TauCeti.isSmoothEmbedding_subtypeVal_depthStratum`: under the same hypotheses its inclusion is a
  `C^r` immersion and a `C^r` smooth embedding.
* `TauCeti.mfderiv_subtypeVal_depthStratum_of_range_eq`,
  `TauCeti.mem_range_mfderiv_subtypeVal_depthStratum_iff_of_range_eq`: over a region model, the
  differential of the inclusion inserts zeros, and the tangent space of the stratum consists of the
  vectors whose coordinates vanish at every `i ∈ S` where those of the point do. On the quadrant
  these are `TauCeti.mfderiv_subtypeVal_depthStratum` and
  `TauCeti.mem_range_mfderiv_subtypeVal_depthStratum_iff`.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258, §2 (the depth stratification).

The formal construction of the stratum charts follows that of the boundary charts of a manifold
modelled on the half-space, `TauCeti.boundaryChartedSpace` in
`TauCeti.Geometry.Manifold.Boundary.Charts`: an ambient chart is restricted to a coordinate face
with `OpenPartialHomeomorph.subtypeCoord` and composed with the deletion of the vanishing
coordinates, and the transition maps are ambient transition maps precomposed with a coordinate
insertion and followed by a coordinate deletion. Here the face is cut out by the `k` coordinates of
`S` vanishing at the base point rather than by the zeroth coordinate of the half-space.
-/

public section

noncomputable section

open Function Set Topology Module

open scoped Manifold ContDiff Finset

namespace ModelWithCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The **depth-`k` stratum** of a manifold with corners `M`: the set of its points of depth `k`
(`ModelWithCorners.depth`). -/
def depthStratum (k : ℕ) : Set M :=
  {x | I.depth x = k}

variable {I M}

@[simp, grind =]
theorem mem_depthStratum {k : ℕ} {x : M} : x ∈ I.depthStratum M k ↔ I.depth x = k :=
  Iff.rfl

/-- A point of the depth-`k` stratum has depth `k`. -/
@[simp, grind =]
theorem depth_subtypeVal_depthStratum {k : ℕ} (p : I.depthStratum M k) : I.depth (p : M) = k :=
  p.prop

/-- Every point lies in the stratum of its depth. -/
@[simp]
theorem iUnion_depthStratum : ⋃ k, I.depthStratum M k = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨I.depth x, rfl⟩

/-- Distinct depth strata are disjoint. -/
theorem pairwise_disjoint_depthStratum : Pairwise (Disjoint on I.depthStratum M) :=
  fun _ _ hkl ↦ disjoint_left.2 fun _ hk hl ↦ hkl (hk.symm.trans hl)

/-- There are no points of depth larger than the dimension of the model. -/
theorem depthStratum_eq_empty_of_finrank_lt {k : ℕ} (hk : finrank ℝ E < k) :
    I.depthStratum M k = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by
    have := depth_le_finrank (I := I) x
    rw [mem_depthStratum] at hx
    omega

variable [FiniteDimensional ℝ E]

/-- The depth-zero stratum is the interior. -/
@[simp]
theorem depthStratum_zero : I.depthStratum M 0 = I.interior M := by
  ext x
  simp [ModelWithCorners.interior]

/-- The depth-zero stratum of a `C^r` manifold, `r ≠ 0`, is open. -/
theorem isOpen_depthStratum_zero {r : WithTop ℕ∞} [IsManifold I r M] (hr : r ≠ 0) :
    IsOpen (I.depthStratum M 0) :=
  depthStratum_zero (I := I) (M := M) ▸ I.isOpen_interior hr

/-- On a manifold modelled on the half-space, the depth-one stratum is the boundary. -/
@[simp]
theorem depthStratum_modelWithCornersEuclideanHalfSpace_one {d : ℕ} [NeZero d] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] :
    (𝓡∂ d).depthStratum M 1 = (𝓡∂ d).boundary M := by
  ext x
  simp [ModelWithCorners.boundary]

/-- On a manifold modelled on the half-space, there are no strata of depth larger than one. -/
theorem depthStratum_modelWithCornersEuclideanHalfSpace_eq_empty_of_one_lt {d k : ℕ} [NeZero d]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] (hk : 1 < k) :
    (𝓡∂ d).depthStratum M k = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by
    have := depth_modelWithCornersEuclideanHalfSpace_le_one (n := d) x
    rw [mem_depthStratum] at hx
    omega

end ModelWithCorners

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- The splitting `EuclideanSpace.finsetComplEquivProd` depends only on the set of coordinates, not
on the proof of its cardinality nor on its presentation. -/
theorem finsetComplEquivProd_congr {Z Z' : Finset (Fin n)} (h : Z = Z') (hZ : #Z = k)
    (hZ' : #Z' = k) : finsetComplEquivProd 𝕜 Z hZ = finsetComplEquivProd 𝕜 Z' hZ' := by
  subst h
  rfl

end EuclideanSpace

namespace TauCeti

section Region

open EuclideanSpace (finsetComplEquivProd finsetComplEquivProd_congr
  finsetComplEquivProd_symm_mk_fst_zero finsetComplEquivProd_symm_mk_zero_apply_of_mem
  forall_finsetComplEquivProd_symm_mk_zero_iff)

variable {n k : ℕ} {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {S : Set (Fin n)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open scoped Classical in
/-- Clamp the coordinates of `S` at `0` from below: a retraction of `EuclideanSpace ℝ (Fin n)` onto
the region `{z | ∀ i ∈ S, 0 ≤ z i}`. -/
private def regionClamp (S : Set (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then max (z i) 0 else z i

private theorem regionClamp_apply_of_mem (z : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ S) :
    regionClamp S z i = max (z i) 0 := by
  simp [regionClamp, hi]

private theorem regionClamp_eq_self {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ i ∈ S, 0 ≤ z i) :
    regionClamp S z = z := by
  ext i
  by_cases hi : i ∈ S
  · rw [regionClamp_apply_of_mem z hi, max_eq_left (hz i hi)]
  · simp [regionClamp, hi]

private theorem regionClamp_mem_range (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (z : EuclideanSpace ℝ (Fin n)) : regionClamp S z ∈ range J := by
  rw [hJ]
  intro i hi
  rw [regionClamp_apply_of_mem z hi]
  exact le_max_right _ _

private theorem continuous_regionClamp (S : Set (Fin n)) : Continuous (regionClamp S) := by
  classical
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i ∈ S
  · simpa [hi] using (PiLp.continuous_apply 2 _ i).max continuous_const
  · simpa [hi] using PiLp.continuous_apply 2 _ i

variable (J S) in
open scoped Classical in
/-- The coordinates of `S` vanishing at the image of `x` in its preferred chart, read in `J`. -/
private def zeroCoords (x : M) : Finset (Fin n) :=
  {i | i ∈ S ∧ J (chartAt H x x) i = 0}

variable (J S) in
open scoped Classical in
private theorem zeroCoords_eq (x : M) :
    zeroCoords J S x = ({i | i ∈ S ∧ J (chartAt H x x) i = 0} : Finset (Fin n)) :=
  rfl

private theorem mem_zeroCoords {x : M} {i : Fin n} :
    i ∈ zeroCoords J S x ↔ i ∈ S ∧ J (chartAt H x x) i = 0 := by
  simp [zeroCoords]

variable (J S) in
/-- The part of the preferred chart domain at `x` on which the coordinates of `S` that do not
vanish at `x` stay positive. -/
private def stratumDomain (x : M) : Set M :=
  (chartAt H x).source ∩ {y | ∀ i ∈ S, i ∉ zeroCoords J S x → 0 < J (chartAt H x y) i}

private theorem isOpen_stratumDomain (x : M) : IsOpen (stratumDomain J S x) := by
  have : IsOpen {h : H | ∀ i ∈ S, i ∉ zeroCoords J S x → 0 < J h i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp J.continuous)
  exact (chartAt _ x).continuousOn.isOpen_inter_preimage (chartAt _ x).open_source this

private theorem mem_stratumDomain (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (x : M) :
    x ∈ stratumDomain J S x := by
  refine ⟨mem_chart_source _ x, fun i hiS hiZ ↦ lt_of_le_of_ne ?_ (Ne.symm ?_)⟩
  · have h : J (chartAt H x x) ∈ range J := mem_range_self _
    rw [hJ] at h
    exact h i hiS
  · exact fun h ↦ hiZ (mem_zeroCoords.2 ⟨hiS, h⟩)

variable (J S) in
/-- The preferred chart at `x`, restricted to `stratumDomain J S x`. -/
private def stratumAmbientChart (x : M) : OpenPartialHomeomorph M H :=
  (chartAt H x).restrOpen _ (isOpen_stratumDomain (J := J) (S := S) x)

variable (J S k) in
/-- The parametrization of the stratum through `x` near `x`: insert a vector outside the
coordinates of `S` vanishing at `x`, clamp it into the region, and read it in the model space. -/
private def stratumParam (x : M) (hx : #(zeroCoords J S x) = k)
    (w : EuclideanSpace ℝ (Fin (n - k))) : H :=
  J.symm (regionClamp S ((finsetComplEquivProd ℝ (zeroCoords J S x) hx).symm (w, 0)))

variable (J S) in
/-- The coordinates of a point of the model space outside those of `S` vanishing at `x`. -/
private def stratumProj (x : M) (hx : #(zeroCoords J S x) = k) (h : H) :
    EuclideanSpace ℝ (Fin (n - k)) :=
  (finsetComplEquivProd ℝ (zeroCoords J S x) hx (J h)).1

private theorem apply_stratumParam (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} (w : EuclideanSpace ℝ (Fin (n - k))) :
    J (stratumParam k J S x hx w) =
      regionClamp S ((finsetComplEquivProd ℝ (zeroCoords J S x) hx).symm (w, 0)) :=
  J.right_inv (regionClamp_mem_range hJ _)

private theorem apply_stratumParam_of_mem (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} (w : EuclideanSpace ℝ (Fin (n - k))) {i : Fin n}
    (hi : i ∈ zeroCoords J S x) : J (stratumParam k J S x hx w) i = 0 := by
  rw [apply_stratumParam hJ, regionClamp_apply_of_mem _ (mem_zeroCoords.1 hi).1,
    finsetComplEquivProd_symm_mk_zero_apply_of_mem w hi, max_self]

private theorem coe_stratumAmbientChart (x : M) :
    ⇑(stratumAmbientChart J S x) = chartAt H x :=
  OpenPartialHomeomorph.coe_restrOpen _ _

private theorem coe_stratumAmbientChart_symm (x : M) :
    ⇑(stratumAmbientChart J S x).symm = (chartAt H x).symm :=
  OpenPartialHomeomorph.coe_restrOpen_symm _ _

private theorem stratumAmbientChart_source (x : M) :
    (stratumAmbientChart J S x).source = stratumDomain J S x := by
  rw [stratumAmbientChart, OpenPartialHomeomorph.restrOpen_source]
  exact inter_eq_right.2 inter_subset_left

private theorem mem_stratumAmbientChart_target {x : M} {h : H} :
    h ∈ (stratumAmbientChart J S x).target ↔
      h ∈ (chartAt H x).target ∧ (chartAt H x).symm h ∈ stratumDomain J S x := by
  simp [stratumAmbientChart, PartialEquiv.restr_target]

/-- A point of the restricted chart target in the image of the parametrization has positive
inserted coordinates in `S`. -/
private theorem pos_of_mem_target (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : stratumParam k J S x hx w ∈ (stratumAmbientChart J S x).target) {i : Fin n}
    (hiS : i ∈ S) (hiZ : i ∉ zeroCoords J S x) :
    0 < (finsetComplEquivProd ℝ (zeroCoords J S x) hx).symm (w, 0) i := by
  obtain ⟨h₁, h₂⟩ := mem_stratumAmbientChart_target.1 hw
  have h := h₂.2 i hiS hiZ
  rw [(chartAt H x).right_inv h₁, apply_stratumParam hJ, regionClamp_apply_of_mem _ hiS] at h
  simpa using h

private theorem nonneg_of_mem_target (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : stratumParam k J S x hx w ∈ (stratumAmbientChart J S x).target) :
    ∀ i ∈ S, 0 ≤ (finsetComplEquivProd ℝ (zeroCoords J S x) hx).symm (w, 0) i := by
  intro i hiS
  by_cases hiZ : i ∈ zeroCoords J S x
  · rw [finsetComplEquivProd_symm_mk_zero_apply_of_mem w hiZ]
  · exact (pos_of_mem_target hJ hw hiS hiZ).le

/-- On the chart target, the parametrization does not clamp. -/
private theorem stratumParam_eq_of_mem_target (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : stratumParam k J S x hx w ∈ (stratumAmbientChart J S x).target) :
    stratumParam k J S x hx w =
      J.symm ((finsetComplEquivProd ℝ (zeroCoords J S x) hx).symm (w, 0)) := by
  rw [stratumParam, regionClamp_eq_self (nonneg_of_mem_target hJ hw)]

private theorem stratumProj_stratumParam (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : stratumParam k J S x hx w ∈ (stratumAmbientChart J S x).target) :
    stratumProj J S x hx (stratumParam k J S x hx w) = w := by
  rw [stratumProj, apply_stratumParam hJ, regionClamp_eq_self (nonneg_of_mem_target hJ hw),
    ContinuousLinearEquiv.apply_symm_apply]

private theorem continuous_stratumParam (x : M) (hx : #(zeroCoords J S x) = k) :
    Continuous (stratumParam k J S x hx) :=
  J.continuous_symm.comp ((continuous_regionClamp S).comp
    ((finsetComplEquivProd ℝ _ _).symm.continuous.comp (Continuous.prodMk_left 0)))

private theorem continuous_stratumProj (x : M) (hx : #(zeroCoords J S x) = k) :
    Continuous (stratumProj J S x hx) :=
  continuous_fst.comp ((finsetComplEquivProd ℝ _ _).continuous.comp J.continuous)

private theorem leftInvOn_stratumProj_stratumParam (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (x : M) (hx : #(zeroCoords J S x) = k) :
    LeftInvOn (stratumProj J S x hx) (stratumParam k J S x hx)
      (stratumParam k J S x hx ⁻¹' (stratumAmbientChart J S x).target) :=
  fun _ hw ↦ stratumProj_stratumParam hJ hw

variable [IsManifold J 1 M]

private theorem card_zeroCoords (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (x : M) :
    #(zeroCoords J S x) = J.depth x :=
  (ModelWithCorners.depth_eq_card_filter_chartAt_of_range_eq one_ne_zero hJ
    (mem_chart_source _ x)).symm

/-- On `stratumDomain J S x`, the points of the depth of `x` are those whose image in the chart at
`x` vanishes on `zeroCoords J S x`. -/
private theorem depth_eq_iff (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x y : M}
    (hy : y ∈ stratumDomain J S x) :
    J.depth y = J.depth x ↔ ∀ i ∈ zeroCoords J S x, J (chartAt H x y) i = 0 := by
  classical
  rw [ModelWithCorners.depth_eq_card_filter_chartAt_of_range_eq one_ne_zero hJ hy.1,
    ← card_zeroCoords hJ]
  have hsub : ({i | i ∈ S ∧ J (chartAt H x y) i = 0} : Finset (Fin n)) ⊆ zeroCoords J S x :=
    fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      exact by_contra fun h ↦ (hy.2 i hi.2.1 h).ne' hi.2.2
  refine ⟨fun h i hi ↦ ?_, fun h ↦ congrArg _ <| hsub.antisymm fun i hi ↦ ?_⟩
  · rw [← Finset.eq_of_subset_of_card_le hsub h.ge, Finset.mem_filter] at hi
    exact hi.2.2
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_zeroCoords.1 hi).1, h i hi⟩

private theorem symm_stratumParam_mem (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : stratumParam k J S x hx w ∈ (stratumAmbientChart J S x).target) :
    (stratumAmbientChart J S x).symm (stratumParam k J S x hx w) ∈ J.depthStratum M k := by
  obtain ⟨h₁, h₂⟩ := mem_stratumAmbientChart_target.1 hw
  rw [coe_stratumAmbientChart_symm, ModelWithCorners.mem_depthStratum]
  refine ((depth_eq_iff hJ h₂).2 fun i hi ↦ ?_).trans ((card_zeroCoords hJ x).symm.trans hx)
  rw [(chartAt H x).right_inv h₁]
  exact apply_stratumParam_of_mem hJ w hi

private theorem stratumParam_stratumProj (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M}
    {hx : #(zeroCoords J S x) = k} {y : M} (hy : y ∈ (stratumAmbientChart J S x).source)
    (hyk : y ∈ J.depthStratum M k) :
    stratumParam k J S x hx (stratumProj J S x hx (stratumAmbientChart J S x y)) =
      stratumAmbientChart J S x y := by
  rw [stratumAmbientChart_source] at hy
  have hZ := (depth_eq_iff hJ hy).1 (hyk.trans (hx.symm.trans (card_zeroCoords hJ x)))
  have hR : J (chartAt H x y) ∈ range J := mem_range_self _
  rw [hJ] at hR
  rw [coe_stratumAmbientChart, stratumParam, stratumProj,
    finsetComplEquivProd_symm_mk_fst_zero hZ, regionClamp_eq_self hR, ModelWithCorners.left_inv]

private theorem card_zeroCoords_eq (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) : #(zeroCoords J S p.val) = k :=
  (card_zeroCoords hJ p.val).trans p.prop

/-- The chart of the depth-`k` stratum at `p`: the ambient chart at `p`, restricted to the stratum
near `p`, with the coordinates of `S` vanishing at `p` deleted. -/
private def stratumChart (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (p : J.depthStratum M k) :
    OpenPartialHomeomorph (J.depthStratum M k) (EuclideanSpace ℝ (Fin (n - k))) :=
  (stratumAmbientChart J S p.val).subtypeCoord _ ⟨p⟩
    (stratumParam k J S p.val (card_zeroCoords_eq hJ p))
    (stratumProj J S p.val (card_zeroCoords_eq hJ p)) (fun hw ↦ symm_stratumParam_mem hJ hw)
    (fun hy hyk ↦ stratumParam_stratumProj hJ hy hyk)
    (leftInvOn_stratumProj_stratumParam hJ _ _) (continuous_stratumParam _ _)
    (continuous_stratumProj _ _).continuousOn

private theorem stratumChart_apply (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p q : J.depthStratum M k) :
    stratumChart hJ p q =
      stratumProj J S p.val (card_zeroCoords_eq hJ p) (chartAt H p.val q.val) := by
  rw [← coe_stratumAmbientChart (J := J) (S := S), stratumChart]
  apply OpenPartialHomeomorph.subtypeCoord_apply
  exacts [symm_stratumParam_mem hJ, stratumParam_stratumProj hJ]

private theorem stratumChart_source (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) :
    (stratumChart hJ p).source = Subtype.val ⁻¹' stratumDomain J S p.val := by
  rw [← stratumAmbientChart_source, stratumChart]
  apply OpenPartialHomeomorph.subtypeCoord_source
  exacts [symm_stratumParam_mem hJ, stratumParam_stratumProj hJ]

private theorem stratumChart_target (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) :
    (stratumChart hJ p).target = stratumParam k J S p.val (card_zeroCoords_eq hJ p) ⁻¹'
      (stratumAmbientChart J S p.val).target := by
  rw [stratumChart]
  apply OpenPartialHomeomorph.subtypeCoord_target
  exacts [symm_stratumParam_mem hJ, stratumParam_stratumProj hJ]

private theorem coe_stratumChart_symm_apply (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : w ∈ (stratumChart hJ p).target) :
    ((stratumChart hJ p).symm w : M) =
      (chartAt H p.val).symm (stratumParam k J S p.val (card_zeroCoords_eq hJ p) w) := by
  rw [stratumChart_target] at hw
  rw [← coe_stratumAmbientChart_symm (J := J) (S := S), stratumChart]
  apply OpenPartialHomeomorph.coe_subtypeCoord_symm_apply
  exacts [symm_stratumParam_mem hJ, stratumParam_stratumProj hJ, hw]

/-- A point of the target of the stratum chart at `p` is sent into the target of the ambient
chart at `p`, where `J` reads it as a coordinate insertion. -/
private theorem stratumParam_mem_target_of_mem (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    {p : J.depthStratum M k} {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : w ∈ (stratumChart hJ p).target) :
    stratumParam k J S p.val (card_zeroCoords_eq hJ p) w ∈ (chartAt H p.val).target ∧
      J (stratumParam k J S p.val (card_zeroCoords_eq hJ p) w) =
        (finsetComplEquivProd ℝ (zeroCoords J S p.val) (card_zeroCoords_eq hJ p)).symm (w, 0) := by
  rw [stratumChart_target, mem_preimage] at hw
  exact ⟨(mem_stratumAmbientChart_target.1 hw).1,
    (apply_stratumParam hJ w).trans (regionClamp_eq_self (nonneg_of_mem_target hJ hw))⟩

/-- The transition maps between stratum charts are `C^r`: through the coordinate splittings at the
two base points they are the ambient transition maps, restricted to a coordinate face. -/
private theorem contDiffOn_stratumChart_symm_trans (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    {r : WithTop ℕ∞} [IsManifold J r M] (p q : J.depthStratum M k) :
    ContDiffOn ℝ r ((stratumChart hJ p).symm ≫ₕ stratumChart hJ q)
      ((stratumChart hJ p).symm ≫ₕ stratumChart hJ q).source := by
  have hg : (chartAt H p.val).symm ≫ₕ chartAt H q.val ∈ contDiffGroupoid r J :=
    StructureGroupoid.compatible _ (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
  -- The ambient transition map, read between the two coordinate splittings.
  set A := (ContinuousLinearMap.fst ℝ _ _).comp
    (finsetComplEquivProd ℝ (zeroCoords J S q.val) (card_zeroCoords_eq hJ q) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))
  set B := ((finsetComplEquivProd ℝ (zeroCoords J S p.val) (card_zeroCoords_eq hJ p)).symm :
      EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.inl ℝ _ _)
  refine ContDiffOn.congr (f := A ∘
      (J ∘ ((chartAt H p.val).symm ≫ₕ chartAt H q.val) ∘ J.symm) ∘ B)
    (A.contDiff.comp_contDiffOn (hg.1.comp B.contDiff.contDiffOn fun w hw ↦ ?_)) fun w hw ↦ ?_
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
    obtain ⟨hw₁, hw₂⟩ := hw
    rw [mem_preimage, stratumChart_source, mem_preimage, coe_stratumChart_symm_apply hJ p hw₁]
      at hw₂
    obtain ⟨hw₃, hw₄⟩ := stratumParam_mem_target_of_mem hJ hw₁
    rw [stratumParam_eq_of_mem_target hJ (by rwa [stratumChart_target] at hw₁)] at hw₂ hw₃ hw₄
    exact ⟨⟨hw₃, hw₂.1⟩, _, hw₄⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
    have hw₁ : w ∈ (stratumChart hJ p).target := hw.1
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, stratumChart_apply,
      coe_stratumChart_symm_apply hJ p hw₁,
      stratumParam_eq_of_mem_target hJ (by rwa [stratumChart_target] at hw₁)]
    simp [A, B, stratumProj]

variable (M k) in
/-- The charted-space structure on the depth-`k` stratum of a `C^1` manifold over a model `J` on
`ℝⁿ` whose range is cut out by the nonnegativity of the coordinates of `S`, modelled on `ℝⁿ⁻ᵏ`.
The chart at `p` is the preferred ambient chart at `p`, restricted to the points near `p` where the
coordinates of `S` positive at `p` stay positive, with the `k` coordinates of `S` vanishing at `p`
deleted. The implementation is opaque; use `TauCeti.depthStratumChartedSpaceOfRangeEq_atlas`,
`TauCeti.depthStratumChartedSpaceOfRangeEq_chartAt_source` and its companions. -/
@[irreducible] def depthStratumChartedSpaceOfRangeEq (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n - k))) (J.depthStratum M k) where
  atlas := range (stratumChart hJ)
  chartAt := stratumChart hJ
  mem_chart_source p := by
    rw [stratumChart_source]
    exact mem_stratumDomain hJ p.val
  chart_mem_atlas := mem_range_self

private theorem depthStratumChartedSpaceOfRangeEq_chartAt (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    chartAt (EuclideanSpace ℝ (Fin (n - k))) p = stratumChart hJ p := by
  unfold depthStratumChartedSpaceOfRangeEq
  rfl

variable (M k) in
/-- The atlas of the depth-`k` stratum is the range of its preferred charts. -/
theorem depthStratumChartedSpaceOfRangeEq_atlas (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    atlas (EuclideanSpace ℝ (Fin (n - k))) (J.depthStratum M k) =
      range (chartAt (EuclideanSpace ℝ (Fin (n - k)))) := by
  unfold atlas chartAt depthStratumChartedSpaceOfRangeEq
  rfl

/-- **The depth-`k` stratum of a `C^1` manifold over a region model that is `C^r` is a `C^r`
manifold without boundary**, modelled on `ℝⁿ⁻ᵏ`. -/
theorem isManifold_depthStratum_of_range_eq (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    {r : WithTop ℕ∞} [IsManifold J r M] :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) r (J.depthStratum M k) := by
  let _ := depthStratumChartedSpaceOfRangeEq k M hJ
  refine isManifold_of_contDiffOn _ r _ ?_
  rw [depthStratumChartedSpaceOfRangeEq_atlas]
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa [depthStratumChartedSpaceOfRangeEq_chartAt] using contDiffOn_stratumChart_symm_trans hJ p q

open scoped Classical in
/-- On a `C^1` manifold over a region model, a point of the depth-`k` stratum has exactly `k`
coordinates of `S` vanishing at its image in its preferred chart. -/
theorem card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {x : M} (hx : x ∈ J.depthStratum M k) :
    #{i | i ∈ S ∧ J (chartAt H x x) i = 0} = k :=
  (ModelWithCorners.depth_eq_card_filter_chartAt_of_range_eq one_ne_zero hJ
    (mem_chart_source _ x)).symm.trans hx

open scoped Classical in
/-- The source of the preferred chart of the depth-`k` stratum at `p` is the part of the stratum
that the preferred ambient chart at `p` sees and on which the coordinates of `S` not vanishing at
`p` stay positive. -/
theorem depthStratumChartedSpaceOfRangeEq_chartAt_source (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    (chartAt (EuclideanSpace ℝ (Fin (n - k))) p).source =
      Subtype.val ⁻¹' ((chartAt H p.val).source ∩
        {y | ∀ i ∈ S, i ∉ ({i | i ∈ S ∧ J (chartAt H p.val p.val) i = 0} : Finset (Fin n)) →
          0 < J (chartAt H p.val y) i}) := by
  rw [depthStratumChartedSpaceOfRangeEq_chartAt, stratumChart_source, stratumDomain, zeroCoords]

open scoped Classical in
/-- The target of the preferred chart of the depth-`k` stratum at `p`: the vectors whose insertion
outside the `k` coordinates of `S` vanishing at `p` is positive on the other coordinates of `S`
and lies, read through `J`, in the target of the preferred ambient chart at `p`. -/
theorem depthStratumChartedSpaceOfRangeEq_chartAt_target (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    (chartAt (EuclideanSpace ℝ (Fin (n - k))) p).target =
      {w | (∀ i ∈ S, i ∉ ({i | i ∈ S ∧ J (chartAt H p.val p.val) i = 0} : Finset (Fin n)) →
          0 < (finsetComplEquivProd ℝ _
            (card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq hJ p.prop)).symm (w, 0) i) ∧
        J.symm ((finsetComplEquivProd ℝ _
          (card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq hJ p.prop)).symm (w, 0)) ∈
          (chartAt H p.val).target} := by
  ext w
  rw [depthStratumChartedSpaceOfRangeEq_chartAt, stratumChart_target, mem_preimage]
  rw [finsetComplEquivProd_congr (zeroCoords_eq J S p.val).symm _ (card_zeroCoords_eq hJ p),
    ← zeroCoords_eq]
  refine ⟨fun hw ↦ ⟨fun i hiS hiZ ↦ pos_of_mem_target hJ hw hiS hiZ, ?_⟩, fun ⟨hpos, hw⟩ ↦ ?_⟩
  · rw [← stratumParam_eq_of_mem_target hJ hw]
    exact (mem_stratumAmbientChart_target.1 hw).1
  · have hnn : ∀ i ∈ S, 0 ≤ (finsetComplEquivProd ℝ (zeroCoords J S p.val)
        (card_zeroCoords_eq hJ p)).symm (w, 0) i := fun i hiS ↦ by
      by_cases hiZ : i ∈ zeroCoords J S p.val
      · rw [finsetComplEquivProd_symm_mk_zero_apply_of_mem w hiZ]
      · exact (hpos i hiS hiZ).le
    rw [stratumParam, regionClamp_eq_self hnn]
    refine mem_stratumAmbientChart_target.2 ⟨hw, (chartAt H p.val).map_target hw,
      fun i hiS hiZ ↦ ?_⟩
    rw [(chartAt H p.val).right_inv hw, J.right_inv (by rw [hJ]; exact hnn)]
    exact hpos i hiS hiZ

/-- The preferred chart of the depth-`k` stratum at `p` reads a point through the preferred
ambient chart at `p` and `J`, and deletes the `k` coordinates of `S` vanishing at `p`. -/
theorem depthStratumChartedSpaceOfRangeEq_chartAt_apply (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p q : J.depthStratum M k) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    chartAt (EuclideanSpace ℝ (Fin (n - k))) p q =
      (finsetComplEquivProd ℝ _
        (card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq hJ p.prop)
        (J (chartAt H p.val q.val))).1 := by
  rw [depthStratumChartedSpaceOfRangeEq_chartAt, stratumChart_apply, stratumProj,
    finsetComplEquivProd_congr (zeroCoords_eq J S p.val)]

/-- On its target, the inverse of the preferred chart of the depth-`k` stratum at `p` inserts zeros
at the `k` coordinates of `S` vanishing at `p` and applies the inverses of `J` and of the preferred
ambient chart at `p`. -/
theorem depthStratumChartedSpaceOfRangeEq_chartAt_symm_apply
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (p : J.depthStratum M k)
    {w : EuclideanSpace ℝ (Fin (n - k))} :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    w ∈ (chartAt (EuclideanSpace ℝ (Fin (n - k))) p).target →
      ((chartAt (EuclideanSpace ℝ (Fin (n - k))) p).symm w : M) =
        (chartAt H p.val).symm (J.symm ((finsetComplEquivProd ℝ _
          (card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq hJ p.prop)).symm (w, 0))) := by
  intro hw
  rw [depthStratumChartedSpaceOfRangeEq_chartAt] at hw ⊢
  rw [coe_stratumChart_symm_apply hJ p hw,
    stratumParam_eq_of_mem_target hJ (by rwa [stratumChart_target] at hw),
    finsetComplEquivProd_congr (zeroCoords_eq J S p.val)]

/-- The inclusion of the depth-`k` stratum of a `C^1` manifold over a region model that is `C^r` is
a `C^r` immersion. -/
theorem isImmersion_subtypeVal_depthStratum_of_range_eq (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    {r : WithTop ℕ∞} [IsManifold J r M] :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) J r
      (Subtype.val : J.depthStratum M k → M) := by
  let _ := depthStratumChartedSpaceOfRangeEq k M hJ
  have := isManifold_depthStratum_of_range_eq (k := k) (M := M) hJ (r := r)
  -- In the stratum chart and the ambient chart at a point, the inclusion is the coordinate
  -- insertion `ℝⁿ⁻ᵏ → ℝⁿ`, with complement `ℝᵏ`.
  apply Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin k))
  intro p
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtypeVal.continuousAt
    (finsetComplEquivProd ℝ (zeroCoords J S p.val) (card_zeroCoords_eq hJ p)).symm (chartAt _ p)
    (chartAt H p.val) (mem_chart_source _ p) (mem_chart_source _ p.val)
    (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas p.val)
  intro w hw
  rw [OpenPartialHomeomorph.extend_target, depthStratumChartedSpaceOfRangeEq_chartAt] at hw
  have hw₁ : w ∈ (stratumChart hJ p).target := by simpa using hw.1
  obtain ⟨hw₂, hw₃⟩ := stratumParam_mem_target_of_mem hJ hw₁
  simp only [comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, depthStratumChartedSpaceOfRangeEq_chartAt,
    coe_stratumChart_symm_apply hJ p hw₁]
  rw [(chartAt H p.val).right_inv hw₂, hw₃]

/-- The inclusion of the depth-`k` stratum of a `C^1` manifold over a region model that is `C^r` is
a `C^r` smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_depthStratum_of_range_eq
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) {r : WithTop ℕ∞} [IsManifold J r M] :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) J r
      (Subtype.val : J.depthStratum M k → M) :=
  let _ := depthStratumChartedSpaceOfRangeEq k M hJ
  ⟨isImmersion_subtypeVal_depthStratum_of_range_eq hJ, IsEmbedding.subtypeVal⟩

open scoped Classical in
/-- **The differential of the inclusion of a depth stratum** over a region model. In the preferred
charts at `p`, the differential of the inclusion of the depth-`k` stratum inserts zeros at the `k`
coordinates of `S` that vanish at `p`. -/
theorem mfderiv_subtypeVal_depthStratum_of_range_eq (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i})
    (p : J.depthStratum M k) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) J (Subtype.val : J.depthStratum M k → M) p =
      ((finsetComplEquivProd ℝ _
        (card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq hJ p.prop)).symm :
          EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) →L[ℝ]
            EuclideanSpace ℝ (Fin n)).comp (ContinuousLinearMap.inl ℝ _ _) := by
  let _ := depthStratumChartedSpaceOfRangeEq k M hJ
  rw [finsetComplEquivProd_congr (zeroCoords_eq J S p.val).symm _ (card_zeroCoords_eq hJ p)]
  set B := ((finsetComplEquivProd ℝ (zeroCoords J S p.val) (card_zeroCoords_eq hJ p)).symm :
    EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) →L[ℝ]
      EuclideanSpace ℝ (Fin n)).comp (ContinuousLinearMap.inl ℝ _ _)
  have heq : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) J p
      (Subtype.val : J.depthStratum M k → M) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) p p)] B := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin (n - k))) p).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin (n - k))) p).map_source (mem_chart_source _ p))] with w hw
    have hw₁ : w ∈ (stratumChart hJ p).target := by
      rwa [depthStratumChartedSpaceOfRangeEq_chartAt] at hw
    obtain ⟨hw₂, hw₃⟩ := stratumParam_mem_target_of_mem hJ hw₁
    simp only [writtenInExtChartAt, comp_apply, mfld_simps,
      depthStratumChartedSpaceOfRangeEq_chartAt, coe_stratumChart_symm_apply hJ p hw₁]
    rw [(chartAt H p.val).right_inv hw₂]
    -- The composite `B` sends `w` to the insertion of `(w, 0)`, by definition.
    exact hw₃
  apply HasMFDerivAt.mfderiv
  exact ⟨continuous_subtypeVal.continuousAt,
    (B.hasFDerivAt.congr_of_eventuallyEq heq).hasFDerivWithinAt⟩

/-- **The tangent space of a depth stratum** over a region model. A vector is tangent to the
depth-`k` stratum at `p`, that is, in the range of the differential of the inclusion, if and only if
its coordinates in the preferred chart at `p` vanish at every `i ∈ S` where those of `p` do. -/
theorem mem_range_mfderiv_subtypeVal_depthStratum_iff_of_range_eq
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (p : J.depthStratum M k)
    (v : EuclideanSpace ℝ (Fin n)) :
    letI := depthStratumChartedSpaceOfRangeEq k M hJ
    v ∈ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) J
      (Subtype.val : J.depthStratum M k → M) p).range ↔
        ∀ i ∈ S, J (chartAt H p.val p.val) i = 0 → v i = 0 := by
  classical
  rw [mfderiv_subtypeVal_depthStratum_of_range_eq]
  refine ⟨?_, fun hv ↦ ⟨(finsetComplEquivProd ℝ _
    (card_filter_chartAt_eq_of_mem_depthStratum_of_range_eq hJ p.prop) v).1,
      finsetComplEquivProd_symm_mk_fst_zero (by simpa using hv)⟩⟩
  rintro ⟨w, rfl⟩ i hiS hi
  exact finsetComplEquivProd_symm_mk_zero_apply_of_mem w (by simpa using ⟨hiS, hi⟩)

end Region

section Quadrant

open EuclideanSpace (finsetComplEquivProd finsetComplEquivProd_congr
  forall_finsetComplEquivProd_symm_mk_zero_iff)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (𝓡c n) 1 M]

/-- On a `C^1` manifold modelled on the quadrant, a point of the depth-`k` stratum has exactly `k`
coordinates vanishing at its image in its preferred chart. -/
theorem card_filter_chartAt_eq_of_mem_depthStratum {x : M} (hx : x ∈ (𝓡c n).depthStratum M k) :
    #{i | (chartAt (EuclideanQuadrant n) x x).val i = 0} = k :=
  (ModelWithCorners.depth_eq_card_filter_chartAt one_ne_zero (mem_chart_source _ x)).symm.trans hx

/-- The canonical charted-space structure on the depth-`k` stratum of a `C^1` manifold modelled
on the quadrant `[0, ∞)ⁿ`, modelled on `ℝⁿ⁻ᵏ`: the case of
`TauCeti.depthStratumChartedSpaceOfRangeEq` where every coordinate is cut out. The chart at `p` is
the preferred ambient chart at `p`, restricted to the points near `p` where the coordinates positive
at `p` stay positive, with the `k` coordinates vanishing at `p` deleted. The implementation is
opaque; use `TauCeti.depthStratumChartedSpace_atlas`,
`TauCeti.depthStratumChartedSpace_chartAt_source` and its companions,
`TauCeti.isManifold_depthStratum` and `TauCeti.isImmersion_subtypeVal_depthStratum`. -/
@[irreducible, instance] def depthStratumChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n - k))) ((𝓡c n).depthStratum M k) :=
  depthStratumChartedSpaceOfRangeEq k M
    (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq n)

variable (M k) in
/-- The charted space on the depth-`k` stratum of a manifold modelled on the quadrant is the one
over the region model `𝓡c n`, whose range is cut out by every coordinate. -/
theorem depthStratumChartedSpace_eq :
    depthStratumChartedSpace = depthStratumChartedSpaceOfRangeEq k M
      (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq n) := by
  unfold depthStratumChartedSpace
  rfl

variable (M k) in
/-- The atlas of the depth-`k` stratum is the range of its preferred charts. -/
theorem depthStratumChartedSpace_atlas :
    atlas (EuclideanSpace ℝ (Fin (n - k))) ((𝓡c n).depthStratum M k) =
      range (chartAt (EuclideanSpace ℝ (Fin (n - k)))) := by
  rw [depthStratumChartedSpace_eq]
  exact depthStratumChartedSpaceOfRangeEq_atlas k M _

/-- The source of the preferred chart of the depth-`k` stratum at `p` is the part of the stratum
that the preferred ambient chart at `p` sees and on which the coordinates not vanishing at `p` stay
positive. -/
theorem depthStratumChartedSpace_chartAt_source (p : (𝓡c n).depthStratum M k) :
    (chartAt (EuclideanSpace ℝ (Fin (n - k))) p).source =
      Subtype.val ⁻¹' ((chartAt (EuclideanQuadrant n) p.val).source ∩
        {y | ∀ i ∉ ({i | (chartAt (EuclideanQuadrant n) p.val p.val).val i = 0} : Finset (Fin n)),
          0 < (chartAt (EuclideanQuadrant n) p.val y).val i}) := by
  rw [depthStratumChartedSpace_eq]
  rw [depthStratumChartedSpaceOfRangeEq_chartAt_source]
  ext y
  simp [modelWithCornersEuclideanQuadrant_apply]

/-- The target of the preferred chart of the depth-`k` stratum at `p`: the vectors with positive
coordinates whose insertion outside the `k` coordinates vanishing at `p` lies in the target of the
preferred ambient chart at `p`. -/
theorem depthStratumChartedSpace_chartAt_target (p : (𝓡c n).depthStratum M k) :
    (chartAt (EuclideanSpace ℝ (Fin (n - k))) p).target =
      {w | (∀ j, 0 < w j) ∧ (𝓡c n).symm ((finsetComplEquivProd ℝ _
        (card_filter_chartAt_eq_of_mem_depthStratum p.prop)).symm (w, 0)) ∈
        (chartAt (EuclideanQuadrant n) p.val).target} := by
  rw [depthStratumChartedSpace_eq]
  rw [depthStratumChartedSpaceOfRangeEq_chartAt_target, finsetComplEquivProd_congr ?_ _
    (card_filter_chartAt_eq_of_mem_depthStratum p.prop)]
  · ext w
    refine and_congr_left' ?_
    rw [← forall_finsetComplEquivProd_symm_mk_zero_iff
      (hZ := card_filter_chartAt_eq_of_mem_depthStratum p.prop) (0 < ·) w]
    simp [modelWithCornersEuclideanQuadrant_apply]
  · ext i
    simp [modelWithCornersEuclideanQuadrant_apply]

/-- The preferred chart of the depth-`k` stratum at `p` reads a point through the preferred
ambient chart at `p` and deletes the `k` coordinates vanishing at `p`. -/
theorem depthStratumChartedSpace_chartAt_apply (p q : (𝓡c n).depthStratum M k) :
    chartAt (EuclideanSpace ℝ (Fin (n - k))) p q =
      (finsetComplEquivProd ℝ _ (card_filter_chartAt_eq_of_mem_depthStratum p.prop)
        ((𝓡c n) (chartAt (EuclideanQuadrant n) p.val q.val))).1 := by
  rw [depthStratumChartedSpace_eq]
  rw [depthStratumChartedSpaceOfRangeEq_chartAt_apply, finsetComplEquivProd_congr ?_ _
    (card_filter_chartAt_eq_of_mem_depthStratum p.prop)]
  ext i
  simp [modelWithCornersEuclideanQuadrant_apply]

/-- On its target, the inverse of the preferred chart of the depth-`k` stratum at `p` inserts zeros
at the `k` coordinates vanishing at `p` and applies the inverse of the preferred ambient chart at
`p`. -/
theorem depthStratumChartedSpace_chartAt_symm_apply (p : (𝓡c n).depthStratum M k)
    {w : EuclideanSpace ℝ (Fin (n - k))}
    (hw : w ∈ (chartAt (EuclideanSpace ℝ (Fin (n - k))) p).target) :
    ((chartAt (EuclideanSpace ℝ (Fin (n - k))) p).symm w : M) =
      (chartAt (EuclideanQuadrant n) p.val).symm
        ((𝓡c n).symm ((finsetComplEquivProd ℝ _
          (card_filter_chartAt_eq_of_mem_depthStratum p.prop)).symm (w, 0))) := by
  rw [depthStratumChartedSpace_eq] at hw ⊢
  rw [depthStratumChartedSpaceOfRangeEq_chartAt_symm_apply _ p hw, finsetComplEquivProd_congr ?_ _
    (card_filter_chartAt_eq_of_mem_depthStratum p.prop)]
  ext i
  simp [modelWithCornersEuclideanQuadrant_apply]

/-- **The depth-`k` stratum of a `C^1` manifold modelled on the quadrant `[0, ∞)ⁿ` that is `C^r`
is a `C^r` manifold without boundary**, modelled on `ℝⁿ⁻ᵏ`. Both `[IsManifold (𝓡c n) 1 M]` and
`[IsManifold (𝓡c n) r M]` are assumed. -/
instance isManifold_depthStratum {r : WithTop ℕ∞} [IsManifold (𝓡c n) r M] :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) r ((𝓡c n).depthStratum M k) := by
  rw [depthStratumChartedSpace_eq]
  exact isManifold_depthStratum_of_range_eq _

/-- The inclusion of the depth-`k` stratum of a `C^1` manifold modelled on the quadrant `[0, ∞)ⁿ`
that is `C^r` is a `C^r` immersion. -/
theorem isImmersion_subtypeVal_depthStratum {r : WithTop ℕ∞} [IsManifold (𝓡c n) r M] :
    Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) (𝓡c n) r
      (Subtype.val : (𝓡c n).depthStratum M k → M) := by
  rw [depthStratumChartedSpace_eq]
  exact isImmersion_subtypeVal_depthStratum_of_range_eq _

/-- The inclusion of the depth-`k` stratum of a `C^1` manifold modelled on the quadrant `[0, ∞)ⁿ`
that is `C^r` is a `C^r` smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_depthStratum {r : WithTop ℕ∞} [IsManifold (𝓡c n) r M] :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) (𝓡c n) r
      (Subtype.val : (𝓡c n).depthStratum M k → M) :=
  ⟨isImmersion_subtypeVal_depthStratum, IsEmbedding.subtypeVal⟩

/-- **The differential of the inclusion of a depth stratum.** In the preferred charts at `p`, the
differential of the inclusion of the depth-`k` stratum inserts zeros at the `k` coordinates that
vanish at `p`. -/
theorem mfderiv_subtypeVal_depthStratum (p : (𝓡c n).depthStratum M k) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) (𝓡c n)
      (Subtype.val : (𝓡c n).depthStratum M k → M) p =
        ((finsetComplEquivProd ℝ _ (card_filter_chartAt_eq_of_mem_depthStratum p.prop)).symm :
          EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) →L[ℝ]
            EuclideanSpace ℝ (Fin n)).comp (ContinuousLinearMap.inl ℝ _ _) := by
  rw [depthStratumChartedSpace_eq]
  rw [mfderiv_subtypeVal_depthStratum_of_range_eq, finsetComplEquivProd_congr ?_ _
    (card_filter_chartAt_eq_of_mem_depthStratum p.prop)]
  ext i
  simp [modelWithCornersEuclideanQuadrant_apply]

/-- **The tangent space of a depth stratum.** A vector is tangent to the depth-`k` stratum at `p`,
that is, in the range of the differential of the inclusion, if and only if its coordinates in the
preferred chart at `p` vanish wherever those of `p` do. -/
theorem mem_range_mfderiv_subtypeVal_depthStratum_iff (p : (𝓡c n).depthStratum M k)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) (𝓡c n)
      (Subtype.val : (𝓡c n).depthStratum M k → M) p).range ↔
        ∀ i, (chartAt (EuclideanQuadrant n) p.val p.val).val i = 0 → v i = 0 := by
  rw [depthStratumChartedSpace_eq]
  refine (mem_range_mfderiv_subtypeVal_depthStratum_iff_of_range_eq _ p v).trans ?_
  simp [modelWithCornersEuclideanQuadrant_apply]

end Quadrant

end TauCeti
