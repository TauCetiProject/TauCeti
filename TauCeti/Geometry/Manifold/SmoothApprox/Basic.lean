/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
public import Mathlib.Geometry.Manifold.SmoothApprox
public import TauCeti.Geometry.Manifold.Homotopy.TimeCollar
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Whitney approximation for maps into manifolds

A continuous map `f : N → M` between manifolds is homotopic to a smooth map. More precisely, if
`f` is already `C^n` on a neighbourhood of a closed set `S`, then it is homotopic relative to `S`
to a `C^n` map (`TauCeti.SmoothEmbedding.exists_contMDiff_homotopicRel`). This is the Whitney
approximation theorem for maps into manifolds, J. M. Lee, *Introduction to Smooth Manifolds*,
Theorem 6.26, here for a target `M` with a smooth embedding into a finite-dimensional real normed
space `V`. Consequently homotopic `C^n` maps are joined by a `C^n` homotopy
(`TauCeti.SmoothEmbedding.exists_contMDiff_homotopy`, Lee, Theorem 6.29), as needed to compare
integrals of closed forms along homotopic maps.

The homotopy can be kept close to `f`: for any neighbourhood `D` of the diagonal of `M`, it can be
chosen so that `(F (t, x), f x) ∈ D` at every time `t` and every point `x`
(`TauCeti.SmoothEmbedding.exists_contMDiff_homotopyRel`). Without such control the output is only
determined up to homotopy: on the circle, the identity and the antipodal map are homotopic, but
every homotopy between them moves some point a long way at some time. Constructions that cut a
target into pieces, such as smoothing maps into a non-compact manifold through a compact
neighbourhood of their image, need the homotopy to stay where the original map is.

No embedding is needed among the hypotheses when the image of `f` has compact closure in a
Hausdorff target `M` without boundary points, for instance when the source `N` is compact
(`ContinuousMap.exists_contMDiff_homotopyRel_of_isCompact_closure_range`). Such an image lies in
an open submanifold of `M` with a smooth embedding into a Euclidean space
(`IsCompact.exists_opens_nonempty_smoothEmbedding_euclidean`), and the embedded case applies there.
The model of `M` may have boundary, as long as `M` has no boundary points: charted in the model
vector space (`TauCeti.BoundarylessModel.interiorDiffeomorph`), `M` has a boundaryless model.
In particular this holds for every map into a compact manifold without boundary points
(`ContinuousMap.exists_contMDiff_homotopyRel`). Continuous maps from a compact manifold, such as
the singular manifolds representing homology classes, can therefore be replaced by homotopic
smooth ones in an arbitrary target without boundary points.

The proof follows Lee. The intrinsic normal bundle of a smooth embedding `e` is diffeomorphic to
an open neighbourhood `W` of its image
(`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`), so projecting to the base
gives a smooth retraction `r` of `W` onto the embedded manifold
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction`). The pairs `(x, v)` with `v ∈ W` and
`(r v, f x)` in the interior of `D` form an open set containing the graph of `e ∘ f`, so a
positive continuous radius `ε` around that graph stays in it
(`IsOpen.exists_continuous_pos_forall_dist_lt`). Mathlib's relative approximation theorem for
vector-valued maps (`Continuous.exists_contMDiff_approx_and_eqOn`) gives a `C^n` map `G : N → V`
equal to `e ∘ f` on `S` and `ε`-close to it, so that every segment from `e (f x)` to `G x` lies in
that open set. Then `r ∘ G` is `C^n`, and `(t, x) ↦ r (e (f x) + t (G x - e (f x)))` is a homotopy
from `f` to `r ∘ G` which is constant on `S` and stays in `D`.

The source `N` may have boundary or corners; it is Hausdorff and σ-compact, so that it has
smooth partitions of unity. The target `M` has no boundary points: the embedded theorems in
`TauCeti.SmoothEmbedding` assume that its model is boundaryless (`[J.Boundaryless]`), the
theorems in `ContinuousMap` only `[BoundarylessManifold J M]`.

For path and loop classes, the universal cover gives smooth representatives even for targets
with corners and without a separation assumption. See `Path.exists_homotopic_contMDiff_extend`
and `FundamentalGroup.exists_contMDiff_ofCurve_eq` in
`TauCeti.Geometry.Manifold.Instances.UniversalCover`.

## Main results

* `TauCeti.SmoothEmbedding.exists_contMDiff_homotopyRel`: relative Whitney approximation into a
  manifold with a boundaryless model and a smooth embedding into a finite-dimensional normed space,
  by a homotopy that stays in a prescribed neighbourhood of the diagonal.
* `TauCeti.SmoothEmbedding.exists_contMDiff_homotopicRel`: the same without control of the
  homotopy.
* `TauCeti.SmoothEmbedding.exists_contMDiff_homotopy`: homotopic `C^n` maps into such a manifold
  are `C^n` homotopic.
* `ContinuousMap.exists_contMDiff_homotopyRel_of_isCompact_closure_range`,
  `ContinuousMap.exists_contMDiff_homotopicRel_of_isCompact_closure_range`,
  `ContinuousMap.exists_contMDiff_homotopic_of_isCompact_closure_range`,
  `ContinuousMap.Homotopy.exists_contMDiff_homotopy_of_isCompact_closure_range`: the same for maps
  and homotopies whose image has compact closure in a Hausdorff target without boundary points,
  whose model may have boundary.
* `ContinuousMap.exists_contMDiff_homotopyRel`, `ContinuousMap.exists_contMDiff_homotopicRel`,
  `ContinuousMap.exists_contMDiff_homotopic`, `ContinuousMap.Homotopic.exists_contMDiff_homotopy`:
  the same for a compact Hausdorff target without boundary points.
* `ContinuousMap.Homotopic.exists_contMDiff_homotopy_Icc`: homotopic `C^n` maps from a compact
  manifold into a Hausdorff target without boundary points are joined by a `C^n` homotopy
  parametrized by `[0, 1]`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013,
  Theorems 6.21, 6.24, 6.26 and 6.29.
-/

public section

noncomputable section

open Bundle Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

section Approximation

variable {E F V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]

/-- **Relative Whitney approximation into an embedded manifold, near the original map.** Let `M` be
a manifold with a boundaryless model and a smooth embedding `e` into a finite-dimensional real
normed space, let `f : N → M` be continuous and `C^n` on a neighbourhood `U` of a closed set `S`,
and let `D` be a neighbourhood of the diagonal of `M`. Then `f` is homotopic relative to `S` to a
`C^n` map `g` by a homotopy `F` that stays `D`-close to `f`: `(F (t, x), f x) ∈ D` for every time
`t` and every `x`. -/
theorem exists_contMDiff_homotopyRel (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ M V) (n : ℕ∞)
    (f : C(N, M)) {S U : Set N} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContMDiffOn I J n f U) {D : Set (M × M)} (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ ∃ F : f.HomotopyRel g S, ∀ t x, (F (t, x), f x) ∈ D := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨f, fun x ↦ isEmptyElim x, .refl f S, fun _ x ↦ isEmptyElim x⟩
  have : Nonempty M := ⟨f hN.some⟩
  obtain ⟨W, hW, heW, -, r, hr, hre⟩ := e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let F : N → V := e ∘ f
  have hF : Continuous F := e.contMDiff.continuous.comp f.continuous
  have hrc : ContinuousOn r W := hr.continuousOn
  -- A continuous positive radius `ε` around `F` keeps points in `W` and `D`-close to `f`.
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨ε, hεpos, hεD⟩ := hW.exists_continuous_pos_forall_dist_lt_retraction hrc hF
    (fun x ↦ heW (mem_range_self (f x))) (fun x ↦ hre (f x)) hD
  obtain ⟨G, hGF, hGS, -⟩ := hF.exists_contMDiff_approx_and_eqOn I n ε.continuous hεpos hS hU
    (e.contMDiff.of_le (WithTop.coe_le_coe.2 le_top) |>.comp_contMDiffOn hfU)
  -- The segment from `F x` to `G x` stays within `ε x` of `F x`.
  let φ : unitInterval × N → V := fun p ↦ F p.2 + (p.1 : ℝ) • (G p.2 - F p.2)
  have hφ : Continuous φ := by fun_prop
  have hφD (p : unitInterval × N) : φ p ∈ W ∧ (r (φ p), f p.2) ∈ D := by
    refine hεD p.2 _ ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.1.property.1,
        ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg p.1.property.2).trans_lt (hGF p.2)
  have hφW (p : unitInterval × N) : φ p ∈ W := (hφD p).1
  have hGW (x : N) : G x ∈ W := by simpa [φ] using hφW (1, x)
  let g : C(N, M) := ⟨r ∘ G, hrc.comp_continuous G.contMDiff.continuous hGW⟩
  refine ⟨g, (hr.of_le (WithTop.coe_le_coe.2 le_top)).comp_contMDiff G.contMDiff hGW,
    { toFun := r ∘ φ
      continuous_toFun := hrc.comp_continuous hφ hφW
      map_zero_left := fun x ↦ by simp [φ, F, hre]
      map_one_left := fun x ↦ by simp [φ, g]
      prop' := fun t x hx ↦ by simp [φ, F, hGS hx, hre] },
    fun t x ↦ (hφD (t, x)).2⟩

/-- **Relative Whitney approximation into an embedded manifold.** Let `M` be a manifold with a
boundaryless model and a smooth embedding `e` into a finite-dimensional real normed space, and let
`f : N → M` be continuous and `C^n` on a neighbourhood `U` of a closed set `S`. Then `f` is
homotopic relative to `S` to a `C^n` map `g`; in particular `g = f` on `S`. -/
theorem exists_contMDiff_homotopicRel (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ M V) (n : ℕ∞)
    (f : C(N, M)) {S U : Set N} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContMDiffOn I J n f U) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ f.HomotopicRel g S :=
  let ⟨g, hg, F, _⟩ := e.exists_contMDiff_homotopyRel n f hS hU hfU Filter.univ_mem
  ⟨g, hg, ⟨F⟩⟩

/-- **Homotopic `C^n` maps into an embedded manifold are `C^n` homotopic.** Let `M` be a manifold
with a boundaryless model and a smooth embedding `e` into a finite-dimensional real normed space.
Two homotopic `C^n` maps `f₀ f₁ : N → M` are joined by a `C^n` map `K : N × ℝ → M` with
`K (x, 0) = f₀ x` and `K (x, 1) = f₁ x`. -/
theorem exists_contMDiff_homotopy (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ M V) (n : ℕ∞)
    {f₀ f₁ : C(N, M)} (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁)
    (h : f₀.Homotopic f₁) :
    ∃ K : N × ℝ → M, ContMDiff (I.prod 𝓘(ℝ, ℝ)) J n K ∧ (∀ x, K (x, 0) = f₀ x) ∧
      ∀ x, K (x, 1) = f₁ x := by
  obtain ⟨H⟩ := h
  obtain ⟨H', -, U, hU, hH'U, hH'⟩ := H.exists_timeCollar n hf₀ hf₁
  obtain ⟨K, hK, hK'⟩ := e.exists_contMDiff_homotopicRel n H'
    (isClosed_univ.prod (Finite.isClosed (by simp))) hU hH'U
  exact ⟨K, hK, fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (hH' x).1,
    fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (hH' x).2⟩

end Approximation

end TauCeti.SmoothEmbedding

namespace ContinuousMap

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

/-- The case of `exists_contMDiff_homotopyRel_of_isCompact_closure_range` for a globally
boundaryless model: the image lies in an open submanifold with a smooth embedding into a Euclidean
space, where the embedded case applies. -/
private theorem exists_contMDiff_homotopyRel_of_isCompact_closure_range_of_boundaryless
    [J.Boundaryless] (n : ℕ∞) (f : C(N, M)) (hf : IsCompact (closure (range f))) {S U : Set N}
    (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S) (hfU : ContMDiffOn I J n f U) {D : Set (M × M)}
    (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ ∃ F : f.HomotopyRel g S, ∀ t x, (F (t, x), f x) ∈ D := by
  obtain ⟨W, hW, -, _, ⟨e⟩⟩ := hf.exists_opens_nonempty_smoothEmbedding_euclidean (I := J)
  let f' : C(N, W) := ⟨_, f.continuous.subtype_mk fun x ↦ hW (subset_closure (mem_range_self x))⟩
  let i : C(W, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨g', hg', F', hF'⟩ := e.exists_contMDiff_homotopyRel n f' hS hU
    ((TauCeti.ContMDiffOn.subtypeVal_comp_iff W f' U).1 hfU)
    ((i.continuous.prodMap i.continuous).tendsto_nhdsSet mapsTo_prodMap_diagonal hD)
  have hif : i.comp f' = f := ext fun _ ↦ rfl
  exact ⟨i.comp g', contMDiff_subtypeVal.comp hg', (F'.compContinuousMap i).cast hif rfl,
    fun t x ↦ by simpa [i, f'] using hF' t x⟩

section Approximation

variable [BoundarylessManifold J M]

/-- **Relative Whitney approximation with relatively compact image, near the original map.** Let
`f` be a continuous map from a σ-compact Hausdorff manifold, possibly with corners, into a
Hausdorff manifold without boundary points, whose image has compact closure and which is `C^n` on
a neighbourhood `U` of a closed set `S`, and let `D` be a neighbourhood of the diagonal of the
target. Then `f` is homotopic relative to `S` to a `C^n` map by a homotopy `F` with
`(F (t, x), f x) ∈ D` for every time `t` and every `x`. The model of the target may have
boundary. -/
theorem exists_contMDiff_homotopyRel_of_isCompact_closure_range (n : ℕ∞) (f : C(N, M))
    (hf : IsCompact (closure (range f))) {S U : Set N} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContMDiffOn I J n f U) {D : Set (M × M)} (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ ∃ F : f.HomotopyRel g S, ∀ t x, (F (t, x), f x) ∈ D := by
  -- Charted in `F`, the manifold `M` has a boundaryless model; the identity map `Φ` to this copy
  -- is a diffeomorphism.
  let := TauCeti.BoundarylessModel.interiorChartedSpace J (M := M)
  let Φ := TauCeti.BoundarylessModel.interiorDiffeomorph J (M := M) ∞
  have : T2Space (TauCeti.BoundarylessModel J M) := Φ.toHomeomorph.t2Space
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  let φ : C(M, TauCeti.BoundarylessModel J M) := ⟨Φ, Φ.continuous⟩
  let ψ : C(TauCeti.BoundarylessModel J M, M) := ⟨Φ.symm, Φ.symm.continuous⟩
  have hφf : IsCompact (closure (range (φ.comp f))) := by
    have := Φ.toHomeomorph.isCompact_image.2 hf
    rwa [Homeomorph.image_closure, ← range_comp] at this
  obtain ⟨g, hg, F, hF⟩ := exists_contMDiff_homotopyRel_of_isCompact_closure_range_of_boundaryless
    n (φ.comp f) hφf hS hU ((Φ.contMDiffOn_diffeomorph_comp_iff hn).2 hfU)
    ((ψ.continuous.prodMap ψ.continuous).tendsto_nhdsSet mapsTo_prodMap_diagonal hD)
  refine ⟨ψ.comp g, (Φ.symm.contMDiff_diffeomorph_comp_iff hn).2 hg,
    (F.compContinuousMap ψ).cast (ext fun x ↦ Φ.symm_apply_apply (f x)) rfl, fun t x ↦ ?_⟩
  simpa [φ, ψ] using hF t x

/-- **Relative Whitney approximation with relatively compact image.** A continuous map `f` from a
σ-compact Hausdorff manifold, possibly with corners, into a Hausdorff manifold without boundary
points, whose image has compact closure and which is `C^n` on a neighbourhood `U` of a closed set
`S`, is homotopic relative to `S` to a `C^n` map. -/
theorem exists_contMDiff_homotopicRel_of_isCompact_closure_range (n : ℕ∞) (f : C(N, M))
    (hf : IsCompact (closure (range f))) {S U : Set N} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContMDiffOn I J n f U) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ f.HomotopicRel g S :=
  let ⟨g, hg, F, _⟩ :=
    f.exists_contMDiff_homotopyRel_of_isCompact_closure_range n hf hS hU hfU Filter.univ_mem
  ⟨g, hg, ⟨F⟩⟩

/-- **Whitney approximation with relatively compact image.** Every continuous map from a σ-compact
Hausdorff manifold, possibly with corners, into a Hausdorff manifold without boundary points, whose
image has compact closure, is homotopic to a `C^n` map. This applies to every continuous map from a
compact manifold. -/
theorem exists_contMDiff_homotopic_of_isCompact_closure_range (n : ℕ∞) (f : C(N, M))
    (hf : IsCompact (closure (range f))) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ f.Homotopic g := by
  obtain ⟨g, hg, hfg⟩ := f.exists_contMDiff_homotopicRel_of_isCompact_closure_range (I := I) n hf
    isClosed_empty (U := ∅) (by simp) (contMDiffOn_empty (I' := J))
  exact ⟨g, hg, hfg.homotopic⟩

/-- **Relative Whitney approximation into a compact manifold, near the original map.** Let `f` be
a continuous map from a σ-compact Hausdorff manifold, possibly with corners, into a compact
Hausdorff manifold without boundary points, `C^n` on a neighbourhood `U` of a closed set `S`, and
let `D` be a neighbourhood of the diagonal of the target. Then `f` is homotopic relative to `S` to
a `C^n` map by a homotopy `F` with `(F (t, x), f x) ∈ D` for every time `t` and every `x`. The
model of the target may have boundary. -/
theorem exists_contMDiff_homotopyRel [CompactSpace M] (n : ℕ∞) (f : C(N, M)) {S U : Set N}
    (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S) (hfU : ContMDiffOn I J n f U) {D : Set (M × M)}
    (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ ∃ F : f.HomotopyRel g S, ∀ t x, (F (t, x), f x) ∈ D :=
  f.exists_contMDiff_homotopyRel_of_isCompact_closure_range n isClosed_closure.isCompact hS hU
    hfU hD

/-- **Relative Whitney approximation into a compact manifold.** A continuous map `f` from a
σ-compact Hausdorff manifold, possibly with corners, into a compact Hausdorff manifold without
boundary points, which is `C^n` on a neighbourhood `U` of a closed set `S`, is homotopic relative to
`S` to a `C^n` map. -/
theorem exists_contMDiff_homotopicRel [CompactSpace M] (n : ℕ∞) (f : C(N, M)) {S U : Set N}
    (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S) (hfU : ContMDiffOn I J n f U) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ f.HomotopicRel g S :=
  f.exists_contMDiff_homotopicRel_of_isCompact_closure_range n
    isClosed_closure.isCompact hS hU hfU

/-- **Whitney approximation into a compact manifold.** Every continuous map from a σ-compact
Hausdorff manifold, possibly with corners, into a compact Hausdorff manifold without boundary
points is homotopic to a `C^n` map. -/
theorem exists_contMDiff_homotopic [CompactSpace M] (n : ℕ∞) (f : C(N, M)) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ f.Homotopic g :=
  f.exists_contMDiff_homotopic_of_isCompact_closure_range n isClosed_closure.isCompact

/-- **A `C^n` homotopy from a homotopy with relatively compact image.** If two `C^n` maps from a
σ-compact Hausdorff manifold, possibly with corners, into a Hausdorff manifold without boundary
points are joined by a homotopy whose image has compact closure, then they are joined by a `C^n` map
`K : N × ℝ → M` with `K (x, 0) = f₀ x` and `K (x, 1) = f₁ x`. This applies to every homotopy
between maps from a compact manifold. -/
theorem Homotopy.exists_contMDiff_homotopy_of_isCompact_closure_range {f₀ f₁ : C(N, M)}
    (H : f₀.Homotopy f₁) (hH : IsCompact (closure (range H))) (n : ℕ∞)
    (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁) :
    ∃ K : N × ℝ → M, ContMDiff (I.prod 𝓘(ℝ, ℝ)) J n K ∧ (∀ x, K (x, 0) = f₀ x) ∧
      ∀ x, K (x, 1) = f₁ x := by
  obtain ⟨H', hH'H, U, hU, hH'U, hH'⟩ := H.exists_timeCollar n hf₀ hf₁
  obtain ⟨K, hK, hK'⟩ := H'.exists_contMDiff_homotopicRel_of_isCompact_closure_range n
    (hH.of_isClosed_subset isClosed_closure (closure_mono hH'H))
    (isClosed_univ.prod (Finite.isClosed (by simp))) hU hH'U
  exact ⟨K, hK, fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (hH' x).1,
    fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (hH' x).2⟩

/-- **Homotopic `C^n` maps into a compact manifold are `C^n` homotopic.** Two homotopic `C^n` maps
from a σ-compact Hausdorff manifold, possibly with corners, into a compact Hausdorff manifold
without boundary points are joined by a `C^n` map `K : N × ℝ → M` with `K (x, 0) = f₀ x` and
`K (x, 1) = f₁ x`. -/
theorem Homotopic.exists_contMDiff_homotopy [CompactSpace M] {f₀ f₁ : C(N, M)}
    (h : f₀.Homotopic f₁) (n : ℕ∞) (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁) :
    ∃ K : N × ℝ → M, ContMDiff (I.prod 𝓘(ℝ, ℝ)) J n K ∧ (∀ x, K (x, 0) = f₀ x) ∧
      ∀ x, K (x, 1) = f₁ x :=
  let ⟨H⟩ := h
  H.exists_contMDiff_homotopy_of_isCompact_closure_range isClosed_closure.isCompact n hf₀ hf₁

/-- **Homotopic `C^n` maps from a compact manifold are `C^n` homotopic.** Two homotopic `C^n` maps
from a compact Hausdorff manifold, possibly with corners, into a Hausdorff manifold without boundary
points are joined by a `C^n` homotopy `F : N × [0, 1] → M` with `F (x, 0) = f₀ x` and
`F (x, 1) = f₁ x`. -/
theorem Homotopic.exists_contMDiff_homotopy_Icc [CompactSpace N] {f₀ f₁ : C(N, M)}
    (h : f₀.Homotopic f₁) (n : ℕ∞) (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁) :
    ∃ F : N × Icc (0 : ℝ) 1 → M, ContMDiff (I.prod (𝓡∂ 1)) J n F ∧ (∀ x, F (x, 0) = f₀ x) ∧
      ∀ x, F (x, 1) = f₁ x := by
  obtain ⟨H⟩ := h
  -- The image of the compact cylinder `N × [0, 1]` is compact, so `H` can be smoothed.
  obtain ⟨K, hK, hK₀, hK₁⟩ := H.exists_contMDiff_homotopy_of_isCompact_closure_range
    ((isCompact_range H.continuous).closure_of_subset Subset.rfl) n hf₀ hf₁
  exact ⟨fun p ↦ K (p.1, p.2), hK.comp (contMDiff_fst.prodMk
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)), fun x ↦ hK₀ x, fun x ↦ hK₁ x⟩

end Approximation

end ContinuousMap
