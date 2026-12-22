/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
public import TauCeti.Geometry.Manifold.Boundary.Neat.Basic
import TauCeti.Geometry.Manifold.Boundary.Orientation
import TauCeti.Geometry.Manifold.IsManifold.Interior.Boundary
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Neat embeddings are transverse to the boundary

Let `f : S → W` be a neat embedding (`TauCeti.IsNeatEmbedding`) of manifolds modelled on the
half-spaces `𝓡∂ (k + 1)` and `𝓡∂ (n + 1)`. At a boundary point `x` of `S`, the normal coordinate
`x⁰` of any chart of `W` at `f x`, pulled back along `f`, has nonzero differential
(`TauCeti.IsNeatEmbedding.mvfderiv_normal_comp_ne_zero`). Equivalently, the image of the
differential of `f` at `x` is not contained in the tangent space of the boundary of `W`, so that
`df_x (T_x S) + T_{f x} ∂W = T_{f x} W`. Consequently a boundary defining function of `W` pulls back
along `f` to a boundary defining function of `S`
(`TauCeti.IsBoundaryDefiningFunctionOn.comp_isNeatEmbedding`).

The hypothesis that `f` is an immersion in Mathlib's sense is essential. Mathlib defines immersions
by the normal form `u ↦ L (u, 0)` in charts of the maximal atlases, for a linear isomorphism `L`,
and at a boundary point this forces transversality. The arc `t ↦ (t²(1 - t)², t)` in the
half-plane is a topological embedding with injective derivative meeting the boundary line exactly
at its endpoints, but it is tangent to the boundary line there, so it is not an immersion in this
sense.

The proof reads `f` in the charts of its immersion normal form at `x`. There the normal coordinate
of the ambient chart pulled back along `f` is the linear functional `ν u = L (u, 0)⁰` applied to the
domain chart. By neatness it is positive at the interior points of the domain chart, which exist
near `x`, so `ν ≠ 0`, and the domain chart has invertible differential. The normal coordinate of
any other ambient chart has, at the boundary point `f x`, a differential which is a positive
multiple of that of the immersion chart (`TauCeti.exists_pos_mvfderiv_normal_eq_smul`).

## Main results

* `TauCeti.IsNeatEmbedding.mvfderiv_normal_comp_ne_zero`: transversality, in any chart of the
  maximal atlas of the target.
* `TauCeti.IsNeatEmbedding.mfderiv_boundaryCoord_ne_zero`: transversality, in the preferred
  extended chart of the target.
* `TauCeti.IsBoundaryDefiningFunctionOn.comp_isNeatEmbedding`: boundary defining functions pull
  back along neat embeddings.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 1, §4 (neat submanifolds are transverse to the boundary).
-/

public section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {k n : ℕ} {S W : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  {f : S → W}

namespace IsNeatEmbedding

/-- Transversality in the charts of an immersion normal form of a neat embedding at a boundary
point: the normal coordinate of the ambient chart, pulled back along the embedding, has nonzero
differential. -/
private theorem mvfderiv_normal_codChart_comp_ne_zero (hf : IsNeatEmbedding k n f) {x : S}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsImmersionAtOfComplement F (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f x) :
    mvfderiv (𝓡∂ (k + 1)) ((fun z ↦ (h.codChart z).val 0) ∘ f) x ≠ 0 := by
  have hφ : h.domChart ∈ IsManifold.maximalAtlas (𝓡∂ (k + 1)) 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas
  have hxφ : x ∈ h.domChart.source := h.mem_domChart_source
  -- The normal coordinate of the ambient chart, read on the image of the domain chart, is a linear
  -- functional `ν`.
  set ν : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin (n + 1))).comp
    (h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ F))
  have heq : ∀ y ∈ h.domChart.source,
      (h.codChart (f y)).val 0 = ν (h.domChart.extend (𝓡∂ (k + 1)) y) := by
    intro y hy
    have hy' : y ∈ (h.domChart.extend (𝓡∂ (k + 1))).source := by rwa [h.domChart.extend_source]
    have hw := h.writtenInCharts ((h.domChart.extend (𝓡∂ (k + 1))).map_source hy')
    rw [comp_apply, comp_apply, (h.domChart.extend (𝓡∂ (k + 1))).left_inv hy'] at hw
    -- The extended chart reads the half-space point as a vector, so its zeroth coordinate is the
    -- normal coordinate, definitionally.
    exact congr($hw 0)
  -- By neatness `ν` is positive at the image of an interior point of the domain chart.
  have hν : ν ≠ 0 := by
    obtain ⟨y, hyφ, hyint⟩ := (ModelWithCorners.dense_interior_of_finiteDimensional
      (I := 𝓡∂ (k + 1)) (M := S)).inter_open_nonempty h.domChart.source h.domChart.open_source
      ⟨x, hxφ⟩
    intro h0
    have hpos : 0 < (h.codChart (f y)).val 0 :=
      (ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
        (h.source_subset_preimage_source hyφ)).mp (hf.mem_interior_iff.2 hyint)
    rw [heq y hyφ, h0] at hpos
    simp at hpos
  -- The differential of `ν ∘ φ` is nonzero, since that of the domain chart `φ` is surjective.
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hν
  obtain ⟨u, hu⟩ := (isInvertible_mfderiv_extend hφ hxφ).surjective w
  have hev : (fun z ↦ (h.codChart z).val 0) ∘ f =ᶠ[𝓝 x] ν ∘ h.domChart.extend (𝓡∂ (k + 1)) :=
    eventually_of_mem (h.domChart.open_source.mem_nhds hxφ) heq
  intro h0
  have h' := ν.mvfderiv_comp_apply (I := 𝓡∂ (k + 1)) (h.domChart.mdifferentiableAt_extend hφ hxφ) u
  rw [← hev.mvfderiv_eq, h0, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
    (f := h.domChart.extend (𝓡∂ (k + 1))), NormedSpace.fromTangentSpace_apply, hu] at h'
  exact hw h'.symm

/-- **A neat embedding is transverse to the boundary.** At a boundary point `x` of the source, the
normal coordinate of a chart of the maximal atlas of the target at `f x`, pulled back along a neat
embedding `f`, has nonzero differential. -/
theorem mvfderiv_normal_comp_ne_zero (hf : IsNeatEmbedding k n f) {x : S}
    (hx : x ∈ (𝓡∂ (k + 1)).boundary S) {e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) 1 W) (hxe : f x ∈ e.source) :
    mvfderiv (𝓡∂ (k + 1)) ((fun z ↦ (e z).val 0) ∘ f) x ≠ 0 := by
  have h := (hf.isImmersion.isImmersionAt x).isImmersionAtOfComplement_complement
  have hψ₁ : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
  -- Compare the normal coordinate of `e` with that of the chart of the immersion normal form.
  obtain ⟨a, ha, hea⟩ := exists_pos_mvfderiv_normal_eq_smul he hψ₁
    (hf.mem_boundary_iff.2 hx) hxe h.mem_codChart_source
  have hfd : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x :=
    hf.contMDiff.mdifferentiableAt (by simp)
  rw [mvfderiv_comp x (mdifferentiableAt_normal he hxe) hfd, hea,
    ContinuousLinearMap.smul_comp, ← mvfderiv_comp x
      (mdifferentiableAt_normal hψ₁ h.mem_codChart_source) hfd]
  exact smul_ne_zero ha.ne' (mvfderiv_normal_codChart_comp_ne_zero hf h)

/-- **Transversality to the boundary** in the preferred extended chart: at a boundary point `x`
of the source, the boundary-defining coordinate of the preferred extended chart of the target at
`f x`, pulled back along a neat embedding `f`, has nonzero derivative at `x`. -/
theorem mfderiv_boundaryCoord_ne_zero (hf : IsNeatEmbedding k n f) {x : S}
    (hx : x ∈ (𝓡∂ (k + 1)).boundary S) :
    mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, ℝ)
      (fun y ↦ (extChartAt (𝓡∂ (n + 1)) (f x) (f y) : EuclideanSpace ℝ (Fin (n + 1))) 0) x ≠ 0 := by
  -- The preferred chart need not lie in the maximal atlas, so compare it directly with the chart
  -- of the immersion normal form: at the boundary point `f x` the normal coordinate of the latter
  -- has a local minimum, so its differential is a positive multiple of that of the former.
  have h := (hf.isImmersion.isImmersionAt x).isImmersionAtOfComplement_complement
  have hψ₁ : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
  have hfx : f x ∈ (𝓡∂ (n + 1)).boundary W := hf.mem_boundary_iff.2 hx
  obtain ⟨a, ha, hea⟩ := exists_pos_mvfderiv_eq_smul_chartAt_of_isLocalMin hfx
    (Eventually.of_forall (normal_le_of_mem_boundary hfx h.mem_codChart_source))
    (mvfderiv_normal_ne_zero hψ₁ h.mem_codChart_source)
  have hfd : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x :=
    hf.contMDiff.mdifferentiableAt (by simp)
  have hne := hf.mvfderiv_normal_comp_ne_zero hx hψ₁ h.mem_codChart_source
  rw [mvfderiv_comp x (mdifferentiableAt_normal hψ₁ h.mem_codChart_source) hfd, hea,
    ContinuousLinearMap.smul_comp, ← mvfderiv_comp x (mdifferentiableAt_chartAt_normal (f x)) hfd,
    smul_ne_zero_iff_right ha.ne'] at hne
  intro h0
  apply hne
  -- The normal coordinate of the preferred chart is the zeroth coordinate of the extended chart.
  have hfun : (fun z ↦ (chartAt (EuclideanHalfSpace (n + 1)) (f x) z).val 0) ∘ f =
      fun y ↦ (extChartAt (𝓡∂ (n + 1)) (f x) (f y) : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    funext y
    simp
  rw [hfun]
  simp only [mvfderiv, h0, ContinuousLinearMap.comp_zero]

end IsNeatEmbedding

/-- **Boundary defining functions pull back along neat embeddings.** If `ρ` is a boundary defining
function on an open set `U` of `W` and `f : S → W` is a neat embedding, then `ρ ∘ f` is a boundary
defining function on `f ⁻¹' U`. -/
theorem IsBoundaryDefiningFunctionOn.comp_isNeatEmbedding [IsManifold (𝓡∂ (n + 1)) ∞ W]
    {ρ : W → ℝ} {U : Set W}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) (hf : IsNeatEmbedding k n f) :
    IsBoundaryDefiningFunctionOn k (ρ ∘ f) (f ⁻¹' U) where
  isOpen := hρ.isOpen.preimage hf.continuous
  contMDiffOn := hρ.contMDiffOn.comp hf.contMDiff.contMDiffOn (mapsTo_preimage f U)
  pos x hx hint := hρ.pos (f x) hx (hf.mem_interior_iff.2 hint)
  eq_zero x hx hb := hρ.eq_zero (f x) hx (hf.mem_boundary_iff.2 hb)
  mvfderiv_ne_zero x hx hb := by
    -- At the boundary point `f x`, `dρ` and the differential of the normal coordinate of the
    -- preferred chart both have kernel the tangent space of the boundary of `W`.
    set q : (𝓡∂ (n + 1)).boundary W := ⟨f x, hf.mem_boundary_iff.2 hb⟩
    set e := chartAt (EuclideanHalfSpace (n + 1)) (f x)
    have he := isBoundaryDefiningFunctionOn_normal (n := n)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ (n + 1)) (f x))
    have hker : LinearMap.ker (mvfderiv (𝓡∂ (n + 1)) ρ (f x)).toLinearMap =
        LinearMap.ker (mvfderiv (𝓡∂ (n + 1)) (fun z ↦ (e z).val 0) (f x)).toLinearMap :=
      (hρ.ker_mvfderiv (q := q) hx).trans (he.ker_mvfderiv (q := q) (mem_chart_source _ _)).symm
    have hfd : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x :=
      hf.contMDiff.mdifferentiableAt (by simp)
    intro h0
    apply hf.mvfderiv_normal_comp_ne_zero hb (IsManifold.chart_mem_maximalAtlas (f x))
      (mem_chart_source _ (f x))
    rw [mvfderiv_comp x (hρ.mdifferentiableAt hx) hfd] at h0
    rw [mvfderiv_comp x (he.mdifferentiableAt (mem_chart_source _ _)) hfd]
    ext v
    have hv : mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x v ∈
        LinearMap.ker (mvfderiv (𝓡∂ (n + 1)) ρ (f x)).toLinearMap := by
      simpa using congr($h0 v)
    rw [hker] at hv
    simpa using hv

end TauCeti
