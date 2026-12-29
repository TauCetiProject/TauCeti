/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.Homotopy.TimeCollar
public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.AlgebraicTopology.FundamentalGroup.OfCurve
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
theorems in `ContinuousMap` and `Path` only `[BoundarylessManifold J M]`.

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
* `ContinuousMap.Homotopy.exists_contMDiff_homotopicWith_of_isCompact_closure_range`,
  `ContinuousMap.Homotopy.exists_contMDiff_homotopicWith`: a homotopy between `C^n` maps into a
  Hausdorff target without boundary points, whose image has compact closure (for instance because
  the target is compact), and which sends a compact set into an open set at every time, is
  homotopic through such homotopies to a `C^n` one.
* `ContinuousMap.Homotopic.exists_contMDiff_homotopy_Icc`: homotopic `C^n` maps from a compact
  manifold into a Hausdorff target without boundary points are joined by a `C^n` homotopy
  parametrized by `[0, 1]`.
* `Path.exists_homotopic_contMDiff_extend`: every path in a Hausdorff manifold without boundary
  points is homotopic, relative to its endpoints, to a path whose extension to `ℝ` is `C^n`.
* `FundamentalGroup.exists_contMDiff_ofCurve_eq`: every element of the fundamental group of
  such a manifold is the class of a `C^n` loop, so an invariant of homotopy classes which is known
  on smooth loops, such as the holonomy representation of a flat connection, is known everywhere.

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
  obtain ⟨c, hc₀, hc₁, U, hU, hH'U⟩ := H.exists_timeCollar n hf₀ hf₁
  let H' : C(N × ℝ, M) := ⟨fun p ↦ H (c p.2, p.1), by fun_prop⟩
  obtain ⟨K, hK, hK'⟩ := e.exists_contMDiff_homotopicRel n H'
    (isClosed_univ.prod (Finite.isClosed (by simp))) hU hH'U
  exact ⟨K, hK, fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (by simp [H', hc₀]),
    fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (by simp [H', hc₁])⟩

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
  obtain ⟨c, hc₀, hc₁, U, hU, hH'U⟩ := H.exists_timeCollar n hf₀ hf₁
  let H' : C(N × ℝ, M) := ⟨fun p ↦ H (c p.2, p.1), by fun_prop⟩
  obtain ⟨K, hK, hK'⟩ := H'.exists_contMDiff_homotopicRel_of_isCompact_closure_range n
    (hH.of_isClosed_subset isClosed_closure (closure_mono (range_subset_iff.2 fun _ ↦
      mem_range_self _)))
    (isClosed_univ.prod (Finite.isClosed (by simp))) hU hH'U
  exact ⟨K, hK, fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (by simp [H', hc₀]),
    fun x ↦ (hK'.fst_eq_snd (by simp)).symm.trans (by simp [H', hc₁])⟩

/-- **Smoothing a homotopy with relatively compact image, with control on a compact set.** Let `H`
be a homotopy between `C^n` maps `f₀` and `f₁` from a σ-compact Hausdorff manifold, possibly with
corners, into a Hausdorff manifold without boundary points, whose image has compact closure and
which sends a compact set `K` into an open set `U` at every time. Then `H` is homotopic, through
homotopies from `f₀` to `f₁` sending `K` into `U` at every time, to the restriction to `[0, 1]` of
a `C^n` family parametrized by `ℝ`. -/
theorem Homotopy.exists_contMDiff_homotopicWith_of_isCompact_closure_range {f₀ f₁ : C(N, M)}
    (H : f₀.Homotopy f₁) (hH : IsCompact (closure (range H))) (n : ℕ∞)
    (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁)
    {K : Set N} (hK : IsCompact K) {U : Set M} (hU : IsOpen U)
    (hHU : ∀ t, ∀ x ∈ K, H (t, x) ∈ U) :
    ∃ g : C(ℝ × N, M), ContMDiff (𝓘(ℝ).prod I) J n g ∧
      H.toContinuousMap.HomotopicWith
        (g.comp ((ContinuousMap.subtypeVal unitInterval).prodMap (.id N)))
        fun f ↦ (∀ x, f (0, x) = f₀ x) ∧ (∀ x, f (1, x) = f₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U := by
  obtain ⟨c, hc₀, hc₁, V, hV, hcV⟩ := H.exists_timeCollar n hf₀ hf₁
  let f : C(N × ℝ, M) := ⟨fun p ↦ H (c p.2, p.1), by fun_prop⟩
  -- Points close to the image of `K` under `H` lie in `U`.
  have hC : IsCompact (H '' univ ×ˢ K) := (isCompact_univ.prod hK).image H.continuous
  have hCU : H '' univ ×ˢ K ⊆ U := by
    rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    exact hHU t x hx.2
  have hD : {q : M × M | q.1 ∈ U ∨ q.2 ∉ H '' univ ×ˢ K} ∈ 𝓝ˢ (diagonal M) :=
    ((hU.preimage continuous_fst).union
      (hC.isClosed.isOpen_compl.preimage continuous_snd)).mem_nhdsSet.2 fun q hq ↦ by
        by_cases h : q.2 ∈ H '' univ ×ˢ K
        · exact .inl (show q.1 ∈ U from (mem_diagonal_iff.1 hq) ▸ hCU h)
        · exact .inr h
  obtain ⟨g, hg, G, hG⟩ := f.exists_contMDiff_homotopyRel_of_isCompact_closure_range n
    (hH.of_isClosed_subset isClosed_closure (closure_mono (range_subset_iff.2 fun _ ↦
      mem_range_self _)))
    (isClosed_univ.prod (Finite.isClosed (by simp))) hV hcV hD
  refine ⟨g.comp .prodSwap, hg.comp (contMDiff_snd.prodMk contMDiff_fst), ?_⟩
  -- First the time of `H` is reparametrized, then `G` smooths the result.
  let c' : C(unitInterval × unitInterval, unitInterval) :=
    ⟨fun p ↦ Icc.convexComb p.2 (c p.2) p.1, by fun_prop⟩
  let G₀ : H.toContinuousMap.HomotopyWith (f.comp (.comp .prodSwap
      ((ContinuousMap.subtypeVal unitInterval).prodMap (.id N))))
      fun f ↦ (∀ x, f (0, x) = f₀ x) ∧ (∀ x, f (1, x) = f₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U :=
    { toFun p := H (c' (p.1, p.2.1), p.2.2)
      map_zero_left p := by simp [c']
      map_one_left p := by simp [c', f]
      prop' s := ⟨fun x ↦ by simp [c', hc₀], fun x ↦ by simp [c', hc₁],
        fun t x hx ↦ hHU _ x hx⟩ }
  let G₁ : (f.comp (.comp .prodSwap
      ((ContinuousMap.subtypeVal unitInterval).prodMap (.id N)))).HomotopyWith
      ((g.comp .prodSwap).comp ((ContinuousMap.subtypeVal unitInterval).prodMap (.id N)))
      fun f ↦ (∀ x, f (0, x) = f₀ x) ∧ (∀ x, f (1, x) = f₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U :=
    { toFun p := G (p.1, (p.2.2, p.2.1))
      map_zero_left p := by simp
      map_one_left p := by simp
      prop' s := ⟨fun x ↦ (G.eq_fst s (x := (x, (0 : ℝ))) (by simp)).trans (by simp [f, hc₀]),
        fun x ↦ (G.eq_fst s (x := (x, (1 : ℝ))) (by simp)).trans (by simp [f, hc₁]),
        fun t x hx ↦ (hG s (x, t)).resolve_right fun h ↦ h ⟨(c t, x), ⟨mem_univ _, hx⟩, rfl⟩⟩ }
  exact ⟨G₀.trans G₁⟩

/-- **Smoothing a homotopy with control on a compact set.** Let `H` be a homotopy between `C^n`
maps `f₀` and `f₁` from a σ-compact Hausdorff manifold, possibly with corners, into a compact
Hausdorff manifold without boundary points, sending a compact set `K` into an open set `U` at every
time. Then `H` is homotopic, through homotopies from `f₀` to `f₁` sending `K` into `U` at every
time, to the restriction to `[0, 1]` of a `C^n` family parametrized by `ℝ`. -/
theorem Homotopy.exists_contMDiff_homotopicWith [CompactSpace M] {f₀ f₁ : C(N, M)}
    (H : f₀.Homotopy f₁) (n : ℕ∞) (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁)
    {K : Set N} (hK : IsCompact K) {U : Set M} (hU : IsOpen U)
    (hHU : ∀ t, ∀ x ∈ K, H (t, x) ∈ U) :
    ∃ g : C(ℝ × N, M), ContMDiff (𝓘(ℝ).prod I) J n g ∧
      H.toContinuousMap.HomotopicWith
        (g.comp ((ContinuousMap.subtypeVal unitInterval).prodMap (.id N)))
        fun f ↦ (∀ x, f (0, x) = f₀ x) ∧ (∀ x, f (1, x) = f₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U :=
  H.exists_contMDiff_homotopicWith_of_isCompact_closure_range isClosed_closure.isCompact n hf₀ hf₁
    hK hU hHU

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

namespace Path

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  [T2Space M] {x y : M}

/-- **Smooth representatives of path classes.** Every path in a Hausdorff manifold without boundary
points is homotopic, relative to its endpoints, to a path whose extension to `ℝ`, constant before
`0` and after `1`, is `C^n`. -/
theorem exists_homotopic_contMDiff_extend (n : ℕ∞) (γ : Path x y) :
    ∃ γ' : Path x y, γ.Homotopic γ' ∧ ContMDiff 𝓘(ℝ, ℝ) J n γ'.extend := by
  -- Run through `γ` on `[1/3, 2/3]`, so that the map is constant near `(-∞, 0] ∪ [1, ∞)`, and
  -- smooth it relative to that set.
  let f : C(ℝ, M) := ⟨fun t ↦ γ.extend (3 * t - 1), by fun_prop⟩
  have hf₀ {t : ℝ} (ht : t < 1 / 3) : f t = x := γ.extend_of_le_zero (by linarith)
  have hf₁ {t : ℝ} (ht : 2 / 3 < t) : f t = y := γ.extend_of_one_le (by linarith)
  set S : Set ℝ := Iic 0 ∪ Ici 1
  set U : Set ℝ := Iio (1 / 3) ∪ Ioi (2 / 3)
  have hSU : S ⊆ U := by
    rintro t (ht | ht)
    · exact Or.inl (lt_of_le_of_lt (mem_Iic.1 ht) (by norm_num))
    · exact Or.inr (lt_of_lt_of_le (by norm_num) (mem_Ici.1 ht))
  have hU : U ∈ 𝓝ˢ S := ((isOpen_Iio.union isOpen_Ioi).mem_nhdsSet).2 hSU
  have hfU : ContMDiffOn 𝓘(ℝ, ℝ) J n f U := by
    rintro t (ht | ht)
    · refine (contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
      filter_upwards [Iio_mem_nhds ht] with s hs using hf₀ hs
    · refine (contMDiffAt_const (c := y)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
      filter_upwards [Ioi_mem_nhds ht] with s hs using hf₁ hs
  have hrange : range f ⊆ range γ := by
    rintro _ ⟨t, rfl⟩
    exact γ.extend_range ▸ mem_range_self _
  obtain ⟨g, hg, hfg⟩ := f.exists_contMDiff_homotopicRel_of_isCompact_closure_range
    (I := 𝓘(ℝ, ℝ)) n ((isCompact_range γ.continuous).closure_of_subset hrange)
    (isClosed_Iic.union isClosed_Ici) hU hfU
  have hg₀ {t : ℝ} (ht : t ≤ 0) : g t = x :=
    (hfg.fst_eq_snd (Or.inl ht)).symm.trans (hf₀ (by linarith))
  have hg₁ {t : ℝ} (ht : 1 ≤ t) : g t = y :=
    (hfg.fst_eq_snd (Or.inr ht)).symm.trans (hf₁ (by linarith))
  let ι : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let γ' : Path x y := ⟨g.comp ι, hg₀ le_rfl, hg₁ le_rfl⟩
  have hext : γ'.extend = g := by
    ext t
    rcases le_or_gt t 0 with h₀ | h₀
    · rw [γ'.extend_of_le_zero h₀, hg₀ h₀]
    rcases le_or_gt 1 t with h₁ | h₁
    · rw [γ'.extend_of_one_le h₁, hg₁ h₁]
    exact γ'.extend_apply ⟨h₀.le, h₁.le⟩
  refine ⟨γ', ?_, hext ▸ hg⟩
  -- `f` on the unit interval is a reparametrization of `γ`, and it is homotopic to `γ'`.
  let ρ : C(unitInterval, unitInterval) :=
    ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * t - 1), by fun_prop⟩
  have hρ₀ : ρ 0 = 0 := Subtype.ext (by simp [ρ, projIcc_of_le_left])
  have hρ₁ : ρ 1 = 1 := Subtype.ext (by norm_num [ρ, projIcc_of_right_le])
  have hfx : f 0 = x := hf₀ (by norm_num)
  have hfy : f 1 = y := hf₁ (by norm_num)
  let γ₀ : Path x y := ⟨f.comp ι, hfx, hfy⟩
  have hfγ : γ.reparam ρ ρ.continuous hρ₀ hρ₁ = γ₀ :=
    -- `Path.extend` is defined as `IccExtend zero_le_one γ`, which `IccExtend_apply` rewrites as
    -- `γ ∘ projIcc 0 1 zero_le_one`; Mathlib proves `Path.extend_apply` in the same way.
    Path.ext (funext fun t ↦ by
      change γ (ρ t) = γ.extend (3 * t - 1)
      exact (IccExtend_apply zero_le_one γ _).symm)
  -- A homotopy of paths is by definition a homotopy relative to the endpoints `{0, 1}`.
  have hpath : γ₀.Homotopic γ' :=
    (hfg.precomp ι).mono fun t ht ↦ by
      rcases ht with rfl | rfl
      exacts [Or.inl le_rfl, Or.inr le_rfl]
  exact (hfγ ▸ ⟨Path.Homotopy.reparam γ ρ ρ.continuous hρ₀ hρ₁⟩ : γ.Homotopic γ₀).trans hpath

end Path

namespace TauCeti.FundamentalGroup

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] [TopologicalSpace M] [ChartedSpace G M]

variable (J : ModelWithCorners ℝ F G) [IsManifold J ∞ M] [BoundarylessManifold J M] [T2Space M] in
/-- **Smooth representatives of the fundamental group.** Every element of the fundamental group of
a Hausdorff finite-dimensional manifold without boundary points is the class of the restriction to
`[0, 1]` of a `C^n` curve, for every `n ≤ ∞`. -/
theorem _root_.FundamentalGroup.exists_contMDiff_ofCurve_eq (n : ℕ∞) {x : M}
    (c : _root_.FundamentalGroup M x) :
    ∃ (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J n γ) (h₀ : γ 0 = x) (h₁ : γ 1 = x),
      ofCurve hγ.continuous h₀ h₁ = c := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.toPath
  obtain ⟨p', h, hp'⟩ := p.exists_homotopic_contMDiff_extend (J := J) n
  refine ⟨p'.extend, hp', p'.extend_zero, p'.extend_one, ?_⟩
  -- The affine reparametrization `τ ↦ p'.extend (0 + τ (1 - 0))` of the loop class is `p'`.
  have hp'' : ofCurve hp'.continuous p'.extend_zero p'.extend_one = .fromPath (.mk p') := by
    rw [ofCurve_eq_fromPath]
    congr 2
    ext τ
    simp [Path.ofLine]
  rw [hp'', ← Path.Homotopic.Quotient.eq.2 h, hp]

end TauCeti.FundamentalGroup
