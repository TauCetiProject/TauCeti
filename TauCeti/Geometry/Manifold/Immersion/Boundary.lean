/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.FlatSeam
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Orientation
import TauCeti.Geometry.Manifold.Boundary.Seeley
import TauCeti.Geometry.Manifold.IsManifold.RangePreserving
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Immersions at boundary points

Let `S` and `W` be manifolds modelled on the half-spaces `𝓡∂ (k + 1)` and `𝓡∂ (n + 1)`, and let
`f : S → W` be `C^m`, `1 ≤ m`, near a boundary point `x` of `S`. At an interior point, injectivity
of the differential gives an immersion by the local immersion theorem
(`ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint`). This file proves the same
statement at a boundary point `x`, provided that `f` sends nearby boundary points to boundary
points and is transverse to the boundary at `x`
(`ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_mem_boundary`). Transversality cannot be
dropped: the arc `t ↦ (t², t)` of the half-plane, defined for `t ≥ 0`, has injective derivative
and sends its boundary point to the boundary, but it is tangent to the boundary line there, so no
chart of the half-plane straightens it into a linear inclusion.

Read `f` in the preferred charts at `x` and `f x` and extend it to a smooth map `G` of the model
vector spaces near the chart image of `x` (Seeley's extension). Since `f` sends boundary points to
boundary points, `G` sends the boundary hyperplane into the boundary hyperplane, and transversality
says that the normal component of its derivative is a positive multiple of the normal coordinate.
So the immersion normal form at a flat seam
(`TauCeti.exists_openPartialHomeomorph_apply_eq_of_flatSeam`) gives a smooth change of
coordinates of the target model space preserving the half-space, in which `G` is linear; by
`OpenPartialHomeomorph.IsImage.exists_mem_maximalAtlas_extend_eq` it is a chart of the maximal
atlas of `W`.

## Main results

* `ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_mem_boundary`: a smooth map with injective
  differential at a boundary point, sending nearby boundary points to boundary points and
  transverse to the boundary, is an immersion there.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 1, §4.
-/

public section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {k n : ℕ} {S W : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  {f : S → W} {x : S}

/-- Transversality at a boundary point, read in the preferred charts: if `D` is the derivative at
`x` of `f` read in the preferred chart of `W` at `f x`, the normal component of `D` is a positive
multiple of the normal coordinate. -/
private theorem exists_pos_apply_zero_eq_mul_of_hasMFDerivAt
    (hx : x ∈ (𝓡∂ (k + 1)).boundary S) (hfx : f x ∈ (𝓡∂ (n + 1)).boundary W)
    {D : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hD : HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (extChartAt (𝓡∂ (n + 1)) (f x) ∘ f) x D)
    (htr : mvfderiv (𝓡∂ (k + 1))
      ((fun z ↦ (chartAt (EuclideanHalfSpace (n + 1)) (f x) z).val 0) ∘ f) x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ w, D w 0 = a * w 0 := by
  set c := chartAt (EuclideanHalfSpace (n + 1)) (f x)
  have hfx0 : (c (f x)).val 0 = 0 :=
    (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ _)).1 hfx
  -- The normal coordinate of `c` along `f` has a local minimum `0` at `x`.
  obtain ⟨a, ha, haeq⟩ := exists_pos_mvfderiv_eq_smul_chartAt_of_isLocalMin hx
    (Eventually.of_forall fun y ↦ by
      simpa only [comp_apply, hfx0] using (c (f y)).property) htr
  -- Both normal coordinates are zeroth coordinates of the preferred extended charts. The `_abuse`
  -- variants only retype the derivatives, identifying the tangent spaces of the model vector
  -- spaces with the spaces themselves; the eventual equalities hold by unfolding `extChartAt`.
  have hν : HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ, ℝ) ((fun z ↦ (c z).val 0) ∘ f) x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp D) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.hasMFDerivAt).comp x
      hD).congr_of_eventuallyEq_abuse (Eventually.of_forall fun _ ↦ rfl)
  have hχ : HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ, ℝ)
      (fun y ↦ (chartAt (EuclideanHalfSpace (k + 1)) x y).val 0) x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).comp (ContinuousLinearMap.id ℝ _)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).hasFDerivAt.hasMFDerivAt).comp x
      (hasMFDerivAt_extChartAt_self x)).congr_of_eventuallyEq_abuse
      (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨a, ha, fun w ↦ ?_⟩
  rw [mvfderiv, mvfderiv, hν.mfderiv, hχ.mfderiv] at haeq
  -- The identifications of the tangent spaces of `ℝ` with `ℝ` are the identity.
  exact congr($haeq w)

/-- If a map of the model spaces agrees with `f` read in the preferred charts near a boundary
point `x`, and `f` sends nearby boundary points to boundary points, then the map sends the
boundary hyperplane near the chart image of `x` into the boundary hyperplane. -/
private theorem eventually_apply_zero_eq_zero_of_eventuallyEq (hcont : ContinuousAt f x)
    {G : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hGeq : G ∘ extChartAt (𝓡∂ (k + 1)) x =ᶠ[𝓝 x] extChartAt (𝓡∂ (n + 1)) (f x) ∘ f)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary S → f y ∈ (𝓡∂ (n + 1)).boundary W) :
    ∀ᶠ u in 𝓝 (extChartAt (𝓡∂ (k + 1)) x x), u 0 = 0 → G u 0 = 0 := by
  set φ := extChartAt (𝓡∂ (k + 1)) x
  have h := (hGeq.and hb).and (hcont.preimage_mem_nhds
    ((chartAt (EuclideanHalfSpace (n + 1)) (f x)).open_source.mem_nhds (mem_chart_source _ _)))
  rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ (k + 1)) x, eventually_map] at h
  filter_upwards [eventually_nhdsWithin_iff.1 (h.and (extChartAt_target_mem_nhdsWithin x))]
    with u hu hu0
  have hur : u ∈ range (𝓡∂ (k + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hu0.symm.le
  obtain ⟨⟨⟨hGy, hby⟩, hcy⟩, hut⟩ := hu hur
  have hφy : φ (φ.symm u) = u := φ.right_inv hut
  have hys : φ.symm u ∈ (chartAt (EuclideanHalfSpace (k + 1)) x).source := by
    simpa [φ] using φ.map_target hut
  -- The point `φ.symm u` lies on the boundary of `S`, since its chart image `u` does.
  have hyb := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hys).2
    (by rw [← hφy] at hu0; exact hu0)
  rw [← hφy, ← comp_apply (f := G), hGy]
  exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hcy).1 (hby hyb)

/-- If `f`, read in the preferred charts near `x`, agrees with a map `G` of the model spaces that a
change of coordinates `κ` of the target, preserving the half-space, turns into the linear inclusion
`u ↦ L (u, 0)`, then `f` is an immersion at `x`. -/
private theorem isImmersionAt_of_eventuallyEq_comp_extChartAt {m : ℕ∞}
    [IsManifold (𝓡∂ (k + 1)) m S] [IsManifold (𝓡∂ (n + 1)) m W] (hcont : ContinuousAt f x)
    {G : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hGeq : G ∘ extChartAt (𝓡∂ (k + 1)) x =ᶠ[𝓝 x] extChartAt (𝓡∂ (n + 1)) (f x) ∘ f)
    {C : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (L : (EuclideanSpace ℝ (Fin (k + 1)) × C) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {κ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    (hκIm : κ.IsImage (range (𝓡∂ (n + 1))) (range (𝓡∂ (n + 1))))
    (hκ : ContDiffOn ℝ m κ κ.source) (hκs : ContDiffOn ℝ m κ.symm κ.target)
    (hκG : ∀ᶠ u in 𝓝 (extChartAt (𝓡∂ (k + 1)) x x), G u ∈ κ.source ∧ κ (G u) = L (u, 0)) :
    IsImmersionAt (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) m f x := by
  set c := chartAt (EuclideanHalfSpace (n + 1)) (f x)
  set φ := extChartAt (𝓡∂ (k + 1)) x
  -- The chart `κ ∘ c` of the maximal atlas of `W`.
  obtain ⟨ψ, hψ, hψs, hψe⟩ := hκIm.exists_mem_maximalAtlas_extend_eq (n := m)
    (IsManifold.chart_mem_maximalAtlas (f x)) (hκ.mono inter_subset_left)
    (hκs.mono inter_subset_left)
  have hcV : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
    hcont.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 <|
    (hGeq.and hcV).and ((continuousAt_extChartAt x).eventually hκG)
  have hmem (y : S) (hy : y ∈ V) : f y ∈ ψ.source ∧
      ψ.extend (𝓡∂ (n + 1)) (f y) = L (φ y, 0) := by
    obtain ⟨⟨hGy, hcy⟩, hκy, hLy⟩ := hV y hy
    have hcG : c.extend (𝓡∂ (n + 1)) (f y) = G (φ y) := by
      simpa only [extChartAt, comp_apply] using hGy.symm
    have hs : f y ∈ ψ.source := hψs ▸ ⟨hcy, by rw [mem_preimage, hcG]; exact hκy⟩
    exact ⟨hs, by rw [hψe _ hs, hcG, hLy]⟩
  -- The preferred chart of `S` at `x`, restricted to `V`.
  set e := (chartAt (EuclideanHalfSpace (k + 1)) x).restr V
  have he : e.source = (chartAt (EuclideanHalfSpace (k + 1)) x).source ∩ V := by
    rw [OpenPartialHomeomorph.restr_source, hVo.interior_eq]
  refine (IsImmersionAtOfComplement.mk_of_continuousAt hcont L e ψ
    (he ▸ ⟨mem_chart_source _ x, hxV⟩) (hmem x hxV).1
    (restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hVo) hψ
    fun u hu ↦ ?_).isImmersionAt
  have hy := (e.extend (𝓡∂ (k + 1))).map_target hu
  rw [e.extend_source, he] at hy
  have hext : φ ((e.extend (𝓡∂ (k + 1))).symm u) = u := (e.extend (𝓡∂ (k + 1))).right_inv hu
  simp only [comp_apply, (hmem _ hy.2).2, hext]

/-- **Immersions at boundary points.** Let `f` be `C^m`, `1 ≤ m`, near a boundary point `x` of a
manifold modelled on a half-space, with values in another one. If `f` sends boundary points near
`x` to boundary points, has injective differential at `x`, and is transverse to the boundary at
`x` (the normal coordinate of the preferred chart at `f x`, pulled back along `f`, has nonzero
differential), then `f` is an immersion at `x`. -/
theorem _root_.ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_mem_boundary {m : ℕ∞}
    [IsManifold (𝓡∂ (k + 1)) m S] [IsManifold (𝓡∂ (n + 1)) m W] {s : Set S}
    (hf : ContMDiffOn (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) m f s) (hs : IsOpen s) (hxs : x ∈ s)
    (hm : 1 ≤ m) (hx : x ∈ (𝓡∂ (k + 1)).boundary S)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary S → f y ∈ (𝓡∂ (n + 1)).boundary W)
    (hdf : Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x))
    (htr : mvfderiv (𝓡∂ (k + 1))
      ((fun z ↦ (chartAt (EuclideanHalfSpace (n + 1)) (f x) z).val 0) ∘ f) x ≠ 0) :
    IsImmersionAt (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) m f x := by
  have hm' : (m : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hm).ne'
  set u₀ := extChartAt (𝓡∂ (k + 1)) x x
  have hcont : ContinuousAt f x := hf.continuousOn.continuousAt (hs.mem_nhds hxs)
  -- A smooth extension `G` of `f` read in the preferred charts.
  obtain ⟨G, hG, hGeq⟩ := ContMDiffOn.exists_contDiff_comp_extChartAt_eventuallyEq_halfSpace
    (g := extChartAt (𝓡∂ (n + 1)) (f x) ∘ f)
    ((contMDiffOn_extChartAt (n := m)).comp (hf.mono inter_subset_left) fun _ hy ↦ hy.2)
    (inter_mem (hs.mem_nhds hxs) (hcont.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace (n + 1)) (f x)).open_source.mem_nhds (mem_chart_source _ _))))
  -- The derivative of `G` at the chart image of `x` is the differential of `f`. The `_abuse`
  -- variant identifies the tangent spaces of the model vector spaces with the spaces themselves.
  have hcomp : HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (extChartAt (𝓡∂ (n + 1)) (f x) ∘ f) x (fderiv ℝ G u₀) :=
    ((hG.differentiable hm').differentiableAt.hasFDerivAt.hasMFDerivAt.comp x
      (hasMFDerivAt_extChartAt_self x)).congr_of_eventuallyEq_abuse hGeq.symm
  have hinj : Injective (fderiv ℝ G u₀) := by
    have hDG : (fderiv ℝ G u₀ : _ →L[ℝ] _) = mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x := by
      rw [← mfderiv_extChartAt_comp_self hcont, hcomp.mfderiv]
      -- The two sides differ only by the identification of tangent spaces with model spaces.
      rfl
    exact hDG ▸ hdf
  obtain ⟨a, ha, hnormal⟩ := exists_pos_apply_zero_eq_mul_of_hasMFDerivAt hx
    (hb.self_of_nhds hx) hcomp htr
  have hpos : 0 < fderiv ℝ G u₀ (EuclideanSpace.single 0 1) 0 := by
    have h := hnormal (EuclideanSpace.single 0 1)
    simp only [PiLp.single_apply, ite_true, mul_one] at h
    exact lt_of_lt_of_eq ha h.symm
  -- `G` preserves the boundary hyperplane and is transverse to it, so it has a linear normal form.
  obtain ⟨N, hN, hNo, hu₀N⟩ :=
    eventually_nhds_iff.1 (eventually_apply_zero_eq_zero_of_eventuallyEq hcont hGeq hb)
  obtain ⟨C, L, κ, hκIm, hκ, hκs, hκG⟩ := exists_openPartialHomeomorph_apply_eq_of_flatSeam hm
    (ρ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1)))
    (σ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (v := EuclideanSpace.single 0 1)
    (by simp) hNo hu₀N
    ((ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ x)).1 hx)
    hG.contDiffOn hN hinj hpos
  have hrange : range (𝓡∂ (n + 1)) =
      {y | 0 ≤ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) y} := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    ext y
    simp
  exact isImmersionAt_of_eventuallyEq_comp_extChartAt hcont hGeq L (hrange ▸ hκIm) hκ hκs hκG

end TauCeti
