/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Calculus in the charts of a manifold modelled on its own model space

Let `M` be a manifold modelled on a normed space `E` over `𝕜` with the trivial model `𝓘(𝕜, E)`, so
that a chart `e` of the maximal atlas is an honest map `M → E`. If `f = h ∘ e` on the source of `e`
for a map `f : M → F` into a normed space `F`, then the differential of `f` is the Fréchet
derivative of `h` composed with the derivative of the chart, which is invertible, so the
differential of `f` vanishes at a point in the source of `e` if and only if the Fréchet derivative
of `h` vanishes at its image under `e`. This file records these facts and their consequences in the
preferred chart: the coordinate expression of a `C^n` map is `C^n`, the differential of a
differentiable map vanishes at a point if and only if the Fréchet derivative of its coordinate
expression vanishes there, and the points where the differential of a `C^1` map is nonzero form an
open set.

## Main results

* `TauCeti.mfderiv_eq_fderiv_comp_of_eqOn`: `df_y = dh_{e y} ∘ de_y` where `f = h ∘ e`.
* `TauCeti.mvfderiv_apply_eq_fderiv_comp_symm`: the chain rule through a chart of the maximal
  atlas, `dg_y v = d(g ∘ e⁻¹)_{e y} (de_y v)`.
* `TauCeti.mvfderiv_mfderiv_apply_of_eqOn`: if `e ∘ ι = G ∘ c` for a chart `c` of the source of
  `ι`, then `de (dι_y v) = dG_{c y} (dc_y v)`.
* `TauCeti.bijective_mvfderiv_iff_bijective_fderiv_comp_symm`: the derivative of `g` at `y` is
  bijective exactly when that of `g ∘ e⁻¹` at `e y` is.
* `TauCeti.isInvertible_mfderiv_chart`: the derivative of a chart of the `C^1` maximal atlas is
  invertible, and so is the derivative of its inverse (`TauCeti.isInvertible_mfderiv_chart_symm`)
  and the derivative read in the model space (`TauCeti.isInvertible_mvfderiv_chart`).
* `TauCeti.mfderiv_chart_symm_apply_eq_symm_apply`: the derivative of the inverse chart inverts the
  derivative of the chart, and `TauCeti.continuousOn_mk_mfderiv_chart_symm`: the tangent vector
  which a chart reads as a fixed vector of the model space varies continuously along its source.
* `TauCeti.hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm`: a map into a normed space has a given
  derivative if and only if its expression in the preferred chart does.
* `TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas`: a transition map between two charts of the
  `C^n` maximal atlas is `C^n` at every point of its source
  (`TauCeti.contDiffOn_symm_trans_of_mem_maximalAtlas`: on its source), and
  `TauCeti.contDiffAt_symm_trans_symm_of_mem_maximalAtlas`: its inverse is `C^n` on its target.
* `TauCeti.exists_hasFDerivAt_symm_trans`: such a transition map, for `n ≠ 0`, has an invertible
  derivative at each point of its source, which is strict over `ℝ` or `ℂ`
  (`TauCeti.exists_hasStrictFDerivAt_symm_trans`), so the determinant of its derivative is nonzero
  (`TauCeti.det_fderiv_symm_trans_ne_zero`), and the inverse of its derivative is `C^m` for
  `m + 1 ≤ n` (`TauCeti.contDiffAt_ringInverse_fderiv_symm_trans`).
* `TauCeti.exists_hasFDerivAt_symm_trans_of_mem_atlas` and, over `ℝ` or `ℂ`,
  `TauCeti.exists_hasStrictFDerivAt_symm_trans_of_mem_atlas`: the same when the first chart is in
  the atlas, which avoids needing `IsManifold` to know that it lies in the maximal atlas; they rest
  on `TauCeti.contDiffAt_of_mem_contDiffGroupoid`.
* `TauCeti.fderiv_symm_trans_comp_eq`: the chain rule for transitions between open partial
  homeomorphisms into the model space, read through the preferred chart.
* `TauCeti.trans_mem_maximalAtlas_of_contDiffAt`: a chart of the `C^n` maximal atlas followed by a
  `C^n` chart of the model space with `C^n` inverse is again in the maximal atlas.
* `TauCeti.exists_trans_mem_maximalAtlas_of_contDiffOn`: in particular, so is a chart of the
  maximal atlas followed by a `C^n` partial diffeomorphism between other normed spaces, conjugated
  by linear isomorphisms and composed with a translation.
* `TauCeti.mfderiv_eq_zero_iff_of_eqOn`: on the source of `e`, the differential of `f` vanishes at
  `y` if and only if the Fréchet derivative of `h` vanishes at `e y`.
* `TauCeti.isOpen_setOf_mfderiv_ne_zero`: the points where the differential of a `C^1` map is
  nonzero form an open set.
* `TauCeti.trivializationAt_tangentSpace_apply_eq_mvfderiv_chartAt`: the preferred trivialization
  of the tangent bundle reads tangent vectors through the derivative of the preferred chart.
* `TauCeti.toDual_symm_comp_inverse_mvfderiv`: on a manifold modelled on a real Hilbert space, the
  frequency in a chart `e₂` of the covector `⟪η, ·⟫ ∘ de₁_x` read in a chart `e₁` is the image of
  `η` under the inverse adjoint of the derivative of the transition `e₂ ∘ e₁⁻¹`, the
  transformation law of covectors; and
  `TauCeti.innerSL_toDual_symm_comp_inverse_mvfderiv`: a covector `ξ ∈ T*ₓM` is `⟪η, ·⟫ ∘ de_x`
  for the frequency `η` dual to `ξ ∘ (de_x)⁻¹`, which is nonzero when `ξ` is
  (`TauCeti.toDual_symm_comp_inverse_mvfderiv_ne_zero`).
* `TauCeti.innerSL_adjoint_ringInverse_comp_mvfderiv`: the same transformation law for the
  covector `⟪η, ·⟫ ∘ de` itself, which is `⟪(dτ⁻¹)† η, ·⟫ ∘ de'` for the transition `τ = e' ∘ e⁻¹`.
* `TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le`: on a compact set in the
  sources of two charts, every real power of the frequency in one chart of a covector with unit
  frequency in the other is bounded. Hence the frequencies of a covector in the two charts are
  comparable there (`TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul`), with
  one constant for finitely many charts and compact sets
  (`TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite`).
* `TauCeti.toDual_symm_mvfderiv_comp_inverse_eq_gradient`: the frequency dual to the differential
  `df_x` read in a chart `e` is the gradient of `f ∘ e⁻¹` at `e x`.
* `TauCeti.adjoint_ringInverse_fderiv_comp_symm_eq_one`: the inverse adjoint of the derivative of
  the transition from a chart to itself is the identity on the chart target.
* `OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff`: in an open partial
  homeomorphism `c` into a real Hilbert space, smooth with smooth inverse, a covector at a point of
  the source is read as zero exactly when it is zero.
* `OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv`,
  `OpenPartialHomeomorph.toDual_toDual_symm_comp_mfderiv_symm_comp_mfderiv`: in such a `c`,
  reading covectors at a point of the source is inverse to `v ↦ ⟪v, ·⟫ ∘ D c`.
* `OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`: for a map `f` read in
  open partial homeomorphisms `c`, `c'` into real Hilbert spaces, the transpose of the derivative of
  `c' ∘ f ∘ c⁻¹` pulls a covector `η` read in `c'` back to `η ∘ df` read in `c`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → F} {e : OpenPartialHomeomorph M E} {h : E → F}

/-- If `f = h ∘ e` on the source of a chart `e` of the `C^1` maximal atlas, then
`df_y = dh_{e y} ∘ de_y`. -/
theorem mfderiv_eq_fderiv_comp_of_eqOn (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hfh : EqOn f (h ∘ e) e.source) {y : M} (hy : y ∈ e.source) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f y =
      (fderiv 𝕜 h (e y) : E →L[𝕜] F).comp (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y) := by
  have hev : f =ᶠ[𝓝 y] h ∘ e := Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hy) hfh
  by_cases hh : DifferentiableAt 𝕜 h (e y)
  · rw [hev.mfderiv_eq,
      mfderiv_comp y hh.mdifferentiableAt (mdifferentiableAt_of_mem_maximalAtlas he hy),
      mfderiv_eq_fderiv]
    -- `EventuallyEq.mfderiv_eq` inserts `tangentSpaceCast` between the tangent spaces of `F` at
    -- `f y` and at `h (e y)`, which are both `F`, so the cast is the identity.
    rfl
  -- If `h` is not differentiable at `e y`, then `f` is not differentiable at `y` either, and both
  -- sides vanish by convention.
  have hf : ¬MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f y := fun hfd ↦ hh <| by
    have hsymm := mdifferentiableAt_symm_of_mem_maximalAtlas he (e.map_source hy)
    have hfd' : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f (e.symm (e y)) := by rwa [e.left_inv hy]
    refine (mdifferentiableAt_iff_differentiableAt.1
      (hfd'.comp (e y) hsymm)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with w hw
    simp only [comp_apply]
    exact (congrArg h (e.right_inv hw)).symm.trans (hfh (e.map_target hw)).symm
  rw [mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt hh]
  exact (ContinuousLinearMap.zero_comp _).symm

/-- **The chain rule through a chart of the maximal atlas.** For a chart `e` of the `C^1` maximal
atlas and `y` in its source, the derivative of `g` at `y` along a tangent vector `v` is the Fréchet
derivative of `g ∘ e⁻¹` at `e y` along the image of `v` under the derivative of `e`. This is the
maximal-atlas form of `TauCeti.mvfderiv_comp_chartAt_apply`. -/
theorem mvfderiv_apply_eq_fderiv_comp_symm (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {y : M} (hy : y ∈ e.source) (g : M → F) (v : TangentSpace 𝓘(𝕜, E) y) :
    mvfderiv 𝓘(𝕜, E) g y v = fderiv 𝕜 (g ∘ e.symm) (e y) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y v) := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv_comp_of_eqOn he
    (fun w hw ↦ by simp [e.left_inv hw] : EqOn g ((g ∘ e.symm) ∘ e) e.source) hy]
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent space of `F` at `g y`
  -- with `F`, which is the identity.
  rfl

/-- If, for a chart `e` of the `C^1` maximal atlas of `M`, the chart expression `e ∘ ι` of a map
`ι : N → M` reads as `G ∘ c` through a chart `c` of `N` of the `C^1` maximal atlas, and `G` has
derivative `L` at `c y`, then the derivative of `e` along `dι_y v` is `L (dc_y v)`. -/
theorem mvfderiv_mfderiv_apply_of_eqOn {D : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] {N : Type*} [TopologicalSpace N] [ChartedSpace D N]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M) {c : OpenPartialHomeomorph N D}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, D) 1 N) {ι : N → M} {y : N} (hy : y ∈ c.source)
    (hιy : ι y ∈ e.source) (hι : MDifferentiableAt 𝓘(𝕜, D) 𝓘(𝕜, E) ι y) {G : D → E}
    {L : D →L[𝕜] E} (hG : HasFDerivAt G L (c y)) (hιG : EqOn (e ∘ ι) (G ∘ c) c.source)
    (v : TangentSpace 𝓘(𝕜, D) y) :
    mvfderiv 𝓘(𝕜, E) e (ι y) (mfderiv 𝓘(𝕜, D) 𝓘(𝕜, E) ι y v) =
      L (mfderiv 𝓘(𝕜, D) 𝓘(𝕜, D) c y v) := by
  rw [← mvfderiv_comp_apply y (mdifferentiableAt_of_mem_maximalAtlas he hιy) hι v,
    mvfderiv_apply_eq_fderiv_comp_symm hc hy]
  -- Near `c y`, the reading of `e ∘ ι` in `c` is `G`.
  have hev : (e ∘ ι) ∘ c.symm =ᶠ[𝓝 (c y)] G := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hy)] with z hz
    rw [Function.comp_apply, hιG (c.map_target hz), Function.comp_apply, c.right_inv hz]
  rw [(hG.congr_of_eventuallyEq hev).fderiv]

/-- `isInvertible_mfderiv_extend` for a chart of the `C^1` maximal atlas of a manifold modelled on
its own model space, where the extended chart is the chart itself. -/
theorem isInvertible_mfderiv_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {y : M} (hy : y ∈ e.source) : (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).IsInvertible := by
  have := isInvertible_mfderiv_extend he hy
  have hext : (e.extend 𝓘(𝕜, E) : M → E) = e := by ext z; simp
  rwa [hext] at this

/-- `isInvertible_mfderivWithin_extend_symm` for a chart of the `C^1` maximal atlas of a manifold
modelled on its own model space: the derivative of the inverse chart is invertible at every point
of the chart target. -/
theorem isInvertible_mfderiv_chart_symm (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {z : E} (hz : z ∈ e.target) : (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm z).IsInvertible := by
  have := isInvertible_mfderivWithin_extend_symm he (y := z) (by simpa using hz)
  have hext : ((e.extend 𝓘(𝕜, E)).symm : E → M) = e.symm := by ext w; simp
  rwa [hext, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at this

/-- The derivative of a chart of the `C^1` maximal atlas of a manifold modelled on its own model
space, read in the model space, is invertible at every point of the chart source. -/
theorem isInvertible_mvfderiv_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {y : M} (hy : y ∈ e.source) : (mvfderiv 𝓘(𝕜, E) e y).IsInvertible := by
  -- `mvfderiv` is `mfderiv` followed by `fromTangentSpace`; both factors are invertible.
  unfold mvfderiv
  exact ContinuousLinearMap.IsInvertible.comp ⟨NormedSpace.fromTangentSpace (e y), rfl⟩
    (isInvertible_mfderiv_chart he hy)

/-- **Bijectivity of a derivative through a chart of the maximal atlas.** For a chart `e` of the
`C^1` maximal atlas and `y` in its source, the derivative of `g` at `y` is bijective exactly when
the Fréchet derivative of `g ∘ e⁻¹` at `e y` is. -/
theorem bijective_mvfderiv_iff_bijective_fderiv_comp_symm
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M) {y : M} (hy : y ∈ e.source) (g : M → F) :
    Bijective (mvfderiv 𝓘(𝕜, E) g y) ↔ Bijective (fderiv 𝕜 (g ∘ e.symm) (e y)) := by
  have hcomp : ⇑(mvfderiv 𝓘(𝕜, E) g y) =
      fderiv 𝕜 (g ∘ e.symm) (e y) ∘ mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y :=
    funext (mvfderiv_apply_eq_fderiv_comp_symm he hy g)
  rw [hcomp]
  exact Bijective.of_comp_iff _ (isInvertible_mfderiv_chart he hy).bijective

/-- The derivative of the inverse of a chart of the `C^1` maximal atlas, at the image of a point of
the source, inverts the derivative of the chart. -/
theorem mfderiv_chart_symm_apply_eq_symm_apply (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    {y : M} (hy : y ∈ e.source) (L : TangentSpace 𝓘(𝕜, E) y ≃L[𝕜] TangentSpace 𝓘(𝕜, E) (e y))
    (hL : (L : TangentSpace 𝓘(𝕜, E) y →L[𝕜] _) = mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y)
    (v : TangentSpace 𝓘(𝕜, E) (e y)) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm (e y) v = L.symm v := by
  have h := e.mfderiv_symm_apply_mfderiv_apply hy (mdifferentiableAt_of_mem_maximalAtlas he hy)
    (mdifferentiableAt_symm_of_mem_maximalAtlas he (e.map_source hy)) (L.symm v)
  rwa [← hL, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at h

/-- Along the source of a chart of the `C^1` maximal atlas, the tangent vector at `y` which the
chart reads as a fixed vector `v` of the model space varies continuously in the tangent bundle. -/
theorem continuousOn_mk_mfderiv_chart_symm [IsManifold 𝓘(𝕜, E) 1 M]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M) (v : E) :
    ContinuousOn (fun y ↦ (⟨y, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm (e y) v⟩ : TangentBundle 𝓘(𝕜, E) M))
      e.source := by
  -- The derivative of the inverse chart is continuous over its open target.
  have hT : ContinuousOn (tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm)
      (Bundle.TotalSpace.proj ⁻¹' e.target) := by
    refine (ContMDiffOn.continuousOn_tangentMapWithin (contMDiffOn_symm_of_mem_maximalAtlas he)
      le_rfl e.open_target.uniqueMDiffOn).congr fun p hp ↦ ?_
    exact (tangentMapWithin_eq_tangentMap (e.open_target.uniqueMDiffOn _ hp)
      (mdifferentiableAt_symm_of_mem_maximalAtlas he hp)).symm
  have hin : ContinuousOn (fun y ↦ (⟨e y, v⟩ : TangentBundle 𝓘(𝕜, E) E)) e.source :=
    (tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E)).symm.continuous.comp_continuousOn
      (e.continuousOn.prodMk continuousOn_const)
  refine (hT.comp hin fun y hy ↦ e.map_source hy).congr fun y hy ↦ ?_
  simp only [Function.comp_apply, tangentMap]
  exact Bundle.TotalSpace.ext (e.left_inv hy).symm (by rw [e.left_inv hy])

/-- Where `f = h ∘ e` on the source of a chart `e` of the `C^1` maximal atlas, the differential of
`f` vanishes at `y` in the source if and only if the Fréchet derivative of `h` vanishes at `e y`. -/
theorem mfderiv_eq_zero_iff_of_eqOn (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hfh : EqOn f (h ∘ e) e.source) {y : M} (hy : y ∈ e.source) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f y = 0 ↔ fderiv 𝕜 h (e y) = 0 := by
  rw [mfderiv_eq_fderiv_comp_of_eqOn he hfh hy]
  have hinv := isInvertible_mfderiv_chart he hy
  constructor
  · intro h0
    ext v
    have hw := DFunLike.congr_fun h0 ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).inverse v)
    have hv : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).inverse v) = v :=
      hinv.self_apply_inverse v
    exact (congrArg (fderiv 𝕜 h (e y)) hv).symm.trans hw
  · intro h0
    rw [h0]
    exact ContinuousLinearMap.zero_comp _

/-- A map `g : M → F` has derivative `A` at `y` if and only if its expression
`g ∘ (chartAt E y)⁻¹` in the preferred chart at `y` has derivative `A` at the image of `y`. -/
theorem hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm {g : M → F} {y : M} {A : E →L[𝕜] F} :
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, F) g y A ↔
      HasFDerivAt (g ∘ (chartAt E y).symm) A (chartAt E y y) := by
  simp only [HasMFDerivAt, writtenInExtChartAt, modelWithCornersSelf_coe, range_id, extChartAt,
    OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, PartialEquiv.coe_trans,
    OpenPartialHomeomorph.toFun_eq_coe, hasFDerivWithinAt_univ]
  -- The casts `tangentSpaceCastModel` identify the model spaces with their tangent spaces, and the
  -- continuity of `g` at `y` is that of its chart expression at the image of `y`.
  exact ⟨And.right, fun hA ↦ ⟨((chartAt E y).symm.continuousAt_iff_continuousAt_comp_right
    (mem_chart_source E y)).2 hA.continuousAt, hA⟩⟩

end Chart

section MaximalAtlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {q : OpenPartialHomeomorph M E}

/-- A transition map `q.symm.trans q'` between two charts of the maximal atlas is `C^n` at every
point of its source. -/
theorem contDiffAt_symm_trans_of_mem_maximalAtlas {q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) : ContDiffAt 𝕜 n (q.symm.trans q') z :=
  contDiffAt_of_mem_contDiffGroupoid (IsManifold.compatible_of_mem_maximalAtlas hq hq') hz

/-- A transition map `q.symm.trans q'` between two charts of the maximal atlas is `C^n` on its
source. -/
theorem contDiffOn_symm_trans_of_mem_maximalAtlas {q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) :
    ContDiffOn 𝕜 n (q.symm.trans q') (q.symm.trans q').source := fun _ hz ↦
  (contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hz).contDiffWithinAt

/-- **Chain rule for chart transitions.** Let `q` and `e` be open partial homeomorphisms from `M`
to `E` with `y` in the source of `q`, and read them through the preferred chart at `y`: if the
transition to `q` has an invertible derivative `A` at `chartAt E y y` and the transition to `e` has
a derivative `B` there, then the derivative at `q y` of the transition `e ∘ q⁻¹`, composed with
`A`, is `B`. -/
theorem fderiv_symm_trans_comp_eq {e : OpenPartialHomeomorph M E} {y : M}
    (hy : y ∈ q.source) {A : E ≃L[𝕜] E} {B : E →L[𝕜] E}
    (hA : HasFDerivAt ((chartAt E y).symm.trans q) (A : E →L[𝕜] E) (chartAt E y y))
    (hB : HasFDerivAt ((chartAt E y).symm.trans e) B (chartAt E y y)) :
    fderiv 𝕜 (q.symm.trans e) (q y) ∘L (A : E →L[𝕜] E) = B := by
  set τ := (chartAt E y).symm.trans q
  have hqy : q y ∈ τ.target := by simp [τ, q.map_source hy, q.left_inv hy]
  have hτy : τ.symm (q y) = chartAt E y y := by simp [τ, q.left_inv hy]
  have hτ := τ.hasFDerivAt_symm hqy (by rwa [hτy])
  rw [← hτy] at hB
  -- Near `q y`, the transition `e ∘ q⁻¹` is the transition to `e` after the inverse of `τ`.
  have hτe := (hB.comp (q y) hτ).congr_of_eventuallyEq (f₁ := q.symm.trans e) <| by
    filter_upwards [τ.open_target.mem_nhds hqy] with z hz
    have hz' : q.symm z ∈ (chartAt E y).source := by simpa [τ] using hz.2
    simp [τ, (chartAt E y).left_inv hz']
  rw [hτe.fderiv]
  ext v
  simp

/-- The inverse of a transition map `q.symm.trans q'` between two charts of the maximal atlas is
`C^n` at every point of its target. -/
theorem contDiffAt_symm_trans_symm_of_mem_maximalAtlas {q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').target) : ContDiffAt 𝕜 n (q.symm.trans q').symm z :=
  contDiffAt_of_mem_contDiffGroupoid
    ((contDiffGroupoid n 𝓘(𝕜, E)).symm (IsManifold.compatible_of_mem_maximalAtlas hq hq')) hz

variable [IsManifold 𝓘(𝕜, E) n M]

/-- A chart `q` of the maximal atlas followed by a chart `e` of the model space which is `C^n` on
its source, with `C^n` inverse on its target, is again a chart of the maximal atlas. -/
theorem trans_mem_maximalAtlas_of_contDiffAt {e : OpenPartialHomeomorph E E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (he : ∀ z ∈ e.source, ContDiffAt 𝕜 n e z)
    (hes : ∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) :
    q.trans e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M := by
  refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz
    rw [OpenPartialHomeomorph.coe_trans]
    exact ((contMDiffAt_iff_contDiffAt.2 (he _ hz.2)).comp z
      (contMDiffAt_of_mem_maximalAtlas hq hz.1)).contMDiffWithinAt
  · rw [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hz
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hq hz.2).comp z
      (contMDiffAt_iff_contDiffAt.2 (hes _ hz.1))).contMDiffWithinAt

/-- A chart `q` of the maximal atlas, followed by the inverse of a linear isomorphism `L`, a
partial homeomorphism `ψ` that is `C^n` with `C^n` inverse, the translation by `-b` and a linear
isomorphism `K` back to the model, is again a chart of the maximal atlas. -/
theorem exists_trans_mem_maximalAtlas_of_contDiffOn {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (L : E₁ ≃L[𝕜] E)
    (ψ : OpenPartialHomeomorph E₁ E₂) (hψ : ContDiffOn 𝕜 n ψ ψ.source)
    (hψinv : ContDiffOn 𝕜 n ψ.symm ψ.target) (K : E₂ ≃L[𝕜] E) (b : E₂) :
    ∃ Φ : OpenPartialHomeomorph E E, (∀ w, Φ w = K (ψ (L.symm w) - b)) ∧
      Φ.source = L.symm ⁻¹' ψ.source ∧ q.trans Φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M := by
  let Φ : OpenPartialHomeomorph E E :=
    (L.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ).trans
      ((Homeomorph.subRight b).trans K.toHomeomorph).toOpenPartialHomeomorph
  have hΦsrc : Φ.source = L.symm ⁻¹' ψ.source := by simp [Φ]
  have hΦtgt : Φ.target = (fun w ↦ K.symm w + b) ⁻¹' ψ.target := by
    ext w
    simp [Φ]
  refine ⟨Φ, fun _ ↦ rfl, hΦsrc, trans_mem_maximalAtlas_of_contDiffAt hq (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)⟩
  · rw [hΦsrc] at hz
    have hψz : ContDiffAt 𝕜 n ψ (L.symm z) := (hψ _ hz).contDiffAt (ψ.open_source.mem_nhds hz)
    exact K.contDiff.contDiffAt.comp z ((hψz.comp z L.symm.contDiff.contDiffAt).sub
      contDiffAt_const)
  · rw [hΦtgt] at hz
    have hψz : ContDiffAt 𝕜 n ψ.symm (K.symm z + b) :=
      (hψinv _ hz).contDiffAt (ψ.open_target.mem_nhds hz)
    exact L.contDiff.contDiffAt.comp z
      (hψz.comp z (K.symm.contDiff.contDiffAt.add contDiffAt_const))

end MaximalAtlas

section FDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {q q' : OpenPartialHomeomorph M E}

/-- The transition map `q.symm.trans q'` between two charts of the `C^n` maximal atlas, `n ≠ 0`,
has an invertible derivative at each point of its source. -/
theorem exists_hasFDerivAt_symm_trans (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) :
    ∃ A : E ≃L[𝕜] E, HasFDerivAt (q.symm.trans q') (A : E →L[𝕜] E) z :=
  OpenPartialHomeomorph.exists_hasFDerivAt_of_chart _ hz
    ((contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hz).differentiableAt hn)
    ((contDiffAt_symm_trans_symm_of_mem_maximalAtlas hq hq'
      ((q.symm.trans q').map_source hz)).differentiableAt hn)

/-- The inverse of the derivative of the transition map `q.symm.trans q'` between two charts of
the `C^n` maximal atlas is `C^m` at each point of its source, for `m + 1 ≤ n`. -/
theorem contDiffAt_ringInverse_fderiv_symm_trans [CompleteSpace E] {m : WithTop ℕ∞}
    (hmn : m + 1 ≤ n) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) {z : E} (hz : z ∈ (q.symm.trans q').source) :
    ContDiffAt 𝕜 m (fun w ↦ Ring.inverse (fderiv 𝕜 (q.symm.trans q') w)) z := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hmn
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans hn hq hq' hz
  -- The coercion of the unit `unitsEquiv.symm A` back to `E →L[𝕜] E` is `A` by definition.
  have hAu : IsUnit (A : E →L[𝕜] E) := ((ContinuousLinearEquiv.unitsEquiv 𝕜 E).symm A).isUnit
  exact ((contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hz).fderiv_right hmn).inverse
    (hA.fderiv ▸ hAu)

/-- The derivative of the transition map `q.symm.trans q'` between two charts of the `C^n` maximal
atlas, `n ≠ 0`, has nonzero determinant at each point of its source. -/
theorem det_fderiv_symm_trans_ne_zero (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) :
    (fderiv 𝕜 (q.symm.trans q') z).det ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans hn hq hq' hz
  rw [hA.fderiv]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

/-- The transition map `q.symm.trans q'` from a chart `q` of the atlas to a chart `q'` of the
`C^n` maximal atlas, `n ≠ 0`, has an invertible derivative at each point of its source. Since `q`
is in the atlas, its membership in the `C^n` maximal atlas, which `exists_hasFDerivAt_symm_trans`
takes as a hypothesis and which in general comes from an `IsManifold` instance, is not needed. -/
theorem exists_hasFDerivAt_symm_trans_of_mem_atlas (hn : n ≠ 0) (hq : q ∈ atlas E M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) :
    ∃ A : E ≃L[𝕜] E, HasFDerivAt (q.symm.trans q') (A : E →L[𝕜] E) z :=
  have h := (hq' q hq).2
  OpenPartialHomeomorph.exists_hasFDerivAt_of_chart _ hz
    ((contDiffAt_of_mem_contDiffGroupoid h hz).differentiableAt hn)
    ((contDiffAt_of_mem_contDiffGroupoid ((contDiffGroupoid n 𝓘(𝕜, E)).symm h)
      ((q.symm.trans q').map_source hz)).differentiableAt hn)

end FDeriv

section StrictFDeriv

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {q q' : OpenPartialHomeomorph M E}

/-- Over `ℝ` or `ℂ`, the invertible derivative of `exists_hasFDerivAt_symm_trans` is strict. -/
theorem exists_hasStrictFDerivAt_symm_trans (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) :
    ∃ A : E ≃L[𝕜] E, HasStrictFDerivAt (q.symm.trans q') (A : E →L[𝕜] E) z := by
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans hn hq hq' hz
  exact ⟨A, (contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hz).hasStrictFDerivAt hA hn⟩

/-- Over `ℝ` or `ℂ`, the invertible derivative of `exists_hasFDerivAt_symm_trans_of_mem_atlas` is
strict. -/
theorem exists_hasStrictFDerivAt_symm_trans_of_mem_atlas (hn : n ≠ 0) (hq : q ∈ atlas E M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    {z : E} (hz : z ∈ (q.symm.trans q').source) :
    ∃ A : E ≃L[𝕜] E, HasStrictFDerivAt (q.symm.trans q') (A : E →L[𝕜] E) z := by
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans_of_mem_atlas hn hq hq' hz
  exact ⟨A, (contDiffAt_of_mem_contDiffGroupoid (hq' q hq).2 hz).hasStrictFDerivAt hA hn⟩

/-- In charts `q` and `q'` of the maximal atlas around `y`, the parametrization
`z ↦ q.symm (q y + z)` of a subspace `F` is strictly differentiable at `0` in the chart `q'`, with
derivative the derivative of the transition `q' ∘ q.symm` at `q y` restricted to `F`. -/
theorem hasStrictFDerivAt_comp_symm_add_subtypeL {y : M} (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hyq : y ∈ q.source) (hyq' : y ∈ q'.source) (F : Submodule 𝕜 E) :
    HasStrictFDerivAt (fun z : F ↦ q' (q.symm (q y + (z : E))))
      (fderiv 𝕜 (q.symm.trans q') (q y) ∘L F.subtypeL) 0 := by
  have hyτ : q y ∈ (q.symm.trans q').source := by
    simp [q.map_source hyq, q.left_inv hyq, hyq']
  have hτ : HasStrictFDerivAt (q.symm.trans q') (fderiv 𝕜 (q.symm.trans q') (q y))
      (q y + ((0 : F) : E)) := by
    simpa using (contDiffAt_symm_trans_of_mem_maximalAtlas hq hq' hyτ).hasStrictFDerivAt_fderiv hn
  have hlin : HasStrictFDerivAt (fun z : F ↦ q y + (z : E)) F.subtypeL 0 :=
    F.subtypeL.hasStrictFDerivAt.const_add _
  exact HasStrictFDerivAt.comp (f := fun z : F ↦ q y + (z : E)) 0 hτ hlin

end StrictFDeriv

section Preferred

/-- On the source of the preferred chart at `p`, `f` agrees with its coordinate expression
`f ∘ (chartAt E p).symm` read through the chart. -/
theorem eqOn_comp_chartAt_symm {E M α : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [ChartedSpace E M] {f : M → α} (p : M) :
    EqOn f ((f ∘ (chartAt E p).symm) ∘ chartAt E p) (chartAt E p).source := fun y hy ↦ by
  simp [(chartAt E p).left_inv hy]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → F}

/-- The coordinate expression of a `C^n` function is `C^n` on the chart target. -/
theorem contDiffOn_comp_chartAt_symm {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M]
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n f) (p : M) :
    ContDiffOn 𝕜 n (f ∘ (chartAt E p).symm) (chartAt E p).target :=
  (hf.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn

variable [IsManifold 𝓘(𝕜, E) 1 M]

/-- The points where the differential of a `C^1` function is nonzero form an open set. -/
theorem isOpen_setOf_mfderiv_ne_zero (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) 1 f) :
    IsOpen {y : M | mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f y ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun y₀ hy₀ ↦ ?_
  set c := chartAt E y₀
  have hcont : ContinuousOn (fderiv 𝕜 (f ∘ c.symm)) c.target :=
    (contDiffOn_comp_chartAt_symm hf y₀).continuousOn_fderiv_of_isOpen c.open_target le_rfl
  have hmem : y₀ ∈ c.source := mem_chart_source E y₀
  have hiff : ∀ y ∈ c.source, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f y = 0 ↔ fderiv 𝕜 (f ∘ c.symm) (c y) = 0 :=
    fun y hy ↦ mfderiv_eq_zero_iff_of_eqOn (IsManifold.chart_mem_maximalAtlas y₀)
      (eqOn_comp_chartAt_symm y₀) hy
  have h0 : fderiv 𝕜 (f ∘ c.symm) (c y₀) ≠ 0 := fun h ↦ hy₀ ((hiff y₀ hmem).2 h)
  have hca : ContinuousAt (fderiv 𝕜 (f ∘ c.symm)) (c y₀) :=
    hcont.continuousAt (c.open_target.mem_nhds (c.map_source hmem))
  have hev : ∀ᶠ y in 𝓝 y₀, fderiv 𝕜 (f ∘ c.symm) (c y) ≠ 0 :=
    (hca.comp (c.continuousAt hmem)).eventually_ne h0
  filter_upwards [hev, c.open_source.mem_nhds hmem] with y hy hys
  exact fun h ↦ hy ((hiff y hys).1 h)

/-- The preferred trivialization at `x₀` of the tangent bundle of a manifold modelled on its own
model space reads a tangent vector at a point `x` of the source of the preferred chart at `x₀`
through the derivative of that chart. This is the case `g = id` of the chain rule through a chart,
`TauCeti.mvfderiv_comp_chartAt_apply`. -/
theorem trivializationAt_tangentSpace_apply_eq_mvfderiv_chartAt {x₀ x : M}
    (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(𝕜, E) x) :
    (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x₀ ⟨x, v⟩).2 =
      mvfderiv 𝓘(𝕜, E) (chartAt E x₀) x v := by
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ (by simpa using hx)]
  simpa using (mvfderiv_comp_chartAt_apply (g := id) hx differentiableAt_id v).symm

end Preferred

section Dual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **The transformation law of covectors under a change of chart.** The frequency in the chart
`e₂` of the covector `⟪η, ·⟫ ∘ de₁_x` is the image of `η` under the inverse adjoint of the
derivative of the transition `e₂ ∘ e₁⁻¹` at `e₁ x`. -/
theorem toDual_symm_comp_inverse_mvfderiv {e₁ e₂ : OpenPartialHomeomorph M E}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (η : E) :
    (InnerProductSpace.toDual ℝ E).symm
        (((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e₁ x)).comp (mvfderiv 𝓘(ℝ, E) e₂ x).inverse) =
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e₁.symm.trans e₂) (e₁ x))) η := by
  have hxκ : e₁ x ∈ (e₁.symm.trans e₂).source := by
    simp [e₁.map_source hx₁, e₁.left_inv hx₁, hx₂]
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans one_ne_zero he₁ he₂ hxκ
  -- The chain rule: `de₂_x = A ∘ de₁_x`.
  have hD : ∀ w, A (mvfderiv 𝓘(ℝ, E) e₁ x w) = mvfderiv 𝓘(ℝ, E) e₂ x w := fun w ↦ by
    have h := OpenPartialHomeomorph.mvfderiv_eq_fderiv_symm_trans_comp hxκ
      (by rw [e₁.left_inv hx₁]; exact mdifferentiableAt_of_mem_maximalAtlas he₁ hx₁)
      hA.differentiableAt
    rw [e₁.left_inv hx₁, hA.fderiv] at h
    exact (DFunLike.congr_fun h w).symm
  rw [hA.fderiv, ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.inverse_equiv,
    LinearIsometryEquiv.symm_apply_eq]
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  congr 1
  refine A.injective ?_
  simpa using (hD _).trans ((isInvertible_mvfderiv_chart he₂ hx₂).self_apply_inverse v)

omit [ChartedSpace E M] in
/-- The inverse adjoint of the derivative of the transition `e ∘ e⁻¹` from a chart to itself is the
identity at every point of the chart target. -/
theorem adjoint_ringInverse_fderiv_comp_symm_eq_one {e : OpenPartialHomeomorph M E} {y : E}
    (hy : y ∈ e.target) :
    ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e ∘ e.symm) y)) = 1 := by
  have hid : (e ∘ e.symm : E → E) =ᶠ[𝓝 y] id := e.eventually_right_inverse hy
  rw [hid.fderiv_eq, fderiv_id, ← ContinuousLinearMap.one_def, Ring.inverse_one,
    ContinuousLinearMap.adjoint_one]

omit [CompleteSpace E] in
/-- The covector `⟪η, ·⟫ ∘ de_x` read through a chart `e` at `x` vanishes exactly when `η = 0`,
since `de_x` is invertible. -/
theorem innerSL_comp_mvfderiv_eq_zero_iff {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source) {η : E} :
    (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e x) = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h' := DFunLike.congr_fun h ((mvfderiv 𝓘(ℝ, E) e x).inverse η)
  simpa [(isInvertible_mvfderiv_chart he hx).self_apply_inverse] using h'

/-- A covector `ξ ∈ T*ₓM` is `⟪η, ·⟫ ∘ de_x` for the frequency `η` dual to `ξ ∘ (de_x)⁻¹`. -/
theorem innerSL_toDual_symm_comp_inverse_mvfderiv {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source)
    (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    (innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse))).comp (mvfderiv 𝓘(ℝ, E) e x) = ξ := by
  ext v
  simp [InnerProductSpace.toDual_symm_apply, (isInvertible_mvfderiv_chart he hx).inverse_apply_self]

/-- The frequency dual to `ξ ∘ (de_x)⁻¹` for the covector `ξ = ⟪η, ·⟫ ∘ de_x` is `η`: the converse
of `TauCeti.innerSL_toDual_symm_comp_inverse_mvfderiv`, and the one-chart case of
`TauCeti.toDual_symm_comp_inverse_mvfderiv`. -/
theorem toDual_symm_innerSL_comp_mvfderiv_comp_inverse {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source) (η : E) :
    (InnerProductSpace.toDual ℝ E).symm
      (((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e x)).comp (mvfderiv 𝓘(ℝ, E) e x).inverse) = η := by
  rw [ContinuousLinearMap.comp_assoc, (isInvertible_mvfderiv_chart he hx).self_comp_inverse,
    ContinuousLinearMap.comp_id]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply η

/-- **The transformation law of covectors read in two charts.** For charts `e`, `e'` of the `C¹`
maximal atlas and `z` in the source of the transition `τ = e' ∘ e⁻¹`, the covector `⟪η, ·⟫ ∘ de` at
`e⁻¹ z` is `⟪(dτ_z⁻¹)† η, ·⟫ ∘ de'`. -/
theorem innerSL_adjoint_ringInverse_comp_mvfderiv {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {z : E} (hz : z ∈ (e.symm.trans e').source) (η : E) :
    (innerSL ℝ (ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e.symm.trans e') z)) η)).comp
        (mvfderiv 𝓘(ℝ, E) e' (e.symm z)) =
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e (e.symm z)) := by
  have hx : e.symm z ∈ e'.source := hz.2
  have key := toDual_symm_comp_inverse_mvfderiv he he' (e.map_target hz.1) hx η
  rw [e.right_inv hz.1] at key
  rw [← key, innerSL_toDual_symm_comp_inverse_mvfderiv he' hx]

/-- The frequency `η` dual to `ξ ∘ (de_x)⁻¹` of a nonzero covector `ξ ∈ T*ₓM` is nonzero. -/
theorem toDual_symm_comp_inverse_mvfderiv_ne_zero {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source)
    {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e x).inverse) ≠ 0 :=
  fun h0 ↦ hξ <| by
    rw [← innerSL_toDual_symm_comp_inverse_mvfderiv he hx ξ, h0]
    simp

/-- **Frequencies in two charts are bounded on compact sets.** On a compact set `K` in the sources
of two charts `e₁`, `e₂` of the `C^1` maximal atlas of a manifold modelled on a
finite-dimensional real inner product space, the `m`-th power of the norm of the frequency in `e₂`
of the covector `⟪u, ·⟫ ∘ de₁_x`, for unit vectors `u`, is bounded, for every real `m`. These
frequencies are nonzero, so negative powers are bounded too. -/
theorem exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le
    [FiniteDimensional ℝ E] {e₁ e₂ : OpenPartialHomeomorph M E}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {K : Set M} (hK : IsCompact K)
    (hK₁ : K ⊆ e₁.source) (hK₂ : K ⊆ e₂.source) (m : ℝ) :
    ∃ C, ∀ x ∈ K, ∀ u : E, ‖u‖ = 1 →
      ‖(InnerProductSpace.toDual ℝ E).symm
        (((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, E) e₁ x)).comp (mvfderiv 𝓘(ℝ, E) e₂ x).inverse)‖ ^ m ≤
        C := by
  set T := e₁.symm.trans e₂
  have hKT : e₁ '' K ⊆ T.source := by
    rintro _ ⟨x, hx, rfl⟩
    simp [T, e₁.map_source (hK₁ hx), e₁.left_inv (hK₁ hx), hK₂ hx]
  -- The inverse of the derivative of `T` is continuous on the source of `T`.
  have hinv : ContinuousOn (fun y ↦ Ring.inverse (fderiv ℝ T y)) T.source := by
    intro y hy
    obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans one_ne_zero he₁ he₂ hy
    have hAt : ContinuousAt Ring.inverse (fderiv ℝ T y) := by
      rw [hA.fderiv]
      exact NormedRing.inverse_continuousAt
        ⟨(A : E →L[ℝ] E), A.symm, by ext; simp, by ext; simp⟩
    exact hAt.comp_continuousWithinAt
      ((contDiffOn_symm_trans_of_mem_maximalAtlas he₁ he₂).continuousOn_fderiv_of_isOpen
        T.open_source le_rfl y hy)
  -- By the transformation law of covectors, the frequency is the inverse adjoint derivative of
  -- `T` applied to `u`, which is continuous and nonzero on the compact set `e₁ K × S`.
  set Z := (e₁ '' K) ×ˢ Metric.sphere (0 : E) 1
  have hne (z : E × E) (hz : z ∈ Z) :
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ T z.1)) z.2 ≠ 0 := by
    obtain ⟨⟨x, hx, hxz⟩, hu⟩ := hz
    rw [← hxz, ← toDual_symm_comp_inverse_mvfderiv he₁ he₂ (hK₁ hx) (hK₂ hx)]
    refine toDual_symm_comp_inverse_mvfderiv_ne_zero he₂ (hK₂ hx) ?_
    rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff he₁ (hK₁ hx)]
    exact ne_zero_of_mem_unit_sphere ⟨_, hu⟩
  have hg : ContinuousOn (fun z : E × E ↦
      ‖ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ T z.1)) z.2‖ ^ m) Z := by
    refine ContinuousOn.rpow_const ?_ fun z hz ↦ Or.inl (norm_ne_zero_iff.2 (hne z hz))
    refine ContinuousOn.norm (ContinuousOn.clm_apply ?_ continuousOn_snd)
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hinv.comp continuousOn_fst fun z hz ↦ hKT hz.1)
  obtain ⟨C, hC⟩ := ((hK.image_of_continuousOn (e₁.continuousOn.mono hK₁)).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hg
  refine ⟨C, fun x hx u hu ↦ ?_⟩
  rw [toDual_symm_comp_inverse_mvfderiv he₁ he₂ (hK₁ hx) (hK₂ hx)]
  exact (Real.le_norm_self _).trans (hC (e₁ x, u) ⟨mem_image_of_mem _ hx, by simpa using hu⟩)

/-- **Frequencies in two charts are comparable on compact sets.** On a compact set `K` in the
sources of two charts `e₁`, `e₂` of the `C^1` maximal atlas of a manifold modelled on a
finite-dimensional real inner product space, there is `C` such that the frequency in `e₂` of every
covector `ξ ∈ T*ₓM` with `x ∈ K` has norm at most `C` times the norm of its frequency in `e₁`. -/
theorem exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul
    [FiniteDimensional ℝ E] {e₁ e₂ : OpenPartialHomeomorph M E}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {K : Set M} (hK : IsCompact K)
    (hK₁ : K ⊆ e₁.source) (hK₂ : K ⊆ e₂.source) :
    ∃ C, ∀ x ∈ K, ∀ ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e₂ x).inverse)‖ ≤
        C * ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e₁ x).inverse)‖ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le he₁ he₂ hK hK₁ hK₂ 1
  refine ⟨C, fun x hx ξ ↦ ?_⟩
  -- The frequency in `e₂` of `⟪η, ·⟫ ∘ de₁` is linear in `η`, and at most `C` for unit `η`.
  have key (η : E) : ‖(InnerProductSpace.toDual ℝ E).symm
      (((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, E) e₁ x)).comp (mvfderiv 𝓘(ℝ, E) e₂ x).inverse)‖ ≤
        C * ‖η‖ := by
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    have h := hC x hx _ (norm_smul_inv_norm (𝕜 := ℝ) hη)
    rw [Real.rpow_one] at h
    conv_lhs => rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hη) η]
    rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
      LinearIsometryEquiv.map_smul, norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have h := key ((InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) e₁ x).inverse))
  rwa [innerSL_toDual_symm_comp_inverse_mvfderiv he₁ (hK₁ hx)] at h

/-- **Frequencies in finitely many charts are uniformly comparable on compact sets.** Let `eᵢ` and
`e'ⱼ` be finitely many charts of the `C^1` maximal atlas of a Hausdorff manifold modelled on a
finite-dimensional real inner product space, and `Kᵢ`, `K'ⱼ` compact sets in their sources. There
is `C ≥ 0` such that, for all `i` and `j`, the frequency in `e'ⱼ` of every covector `ξ ∈ T*ₓM`
with `x ∈ Kᵢ ∩ K'ⱼ` has norm at most `C` times the norm of its frequency in `eᵢ`. -/
theorem exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite
    [FiniteDimensional ℝ E] [T2Space M] {ι κ : Type*} [Finite ι] [Finite κ]
    {e : ι → OpenPartialHomeomorph M E} {e' : κ → OpenPartialHomeomorph M E}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {K : ι → Set M} {K' : κ → Set M}
    (hK : ∀ i, IsCompact (K i)) (hK' : ∀ j, IsCompact (K' j)) (hKe : ∀ i, K i ⊆ (e i).source)
    (hKe' : ∀ j, K' j ⊆ (e' j).source) :
    ∃ C, 0 ≤ C ∧ ∀ i j, ∀ x ∈ K i ∩ K' j, ∀ ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) (e' j) x).inverse)‖ ≤
        C * ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ := by
  choose C hC using fun q : ι × κ ↦ exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul
    (he q.1) (he' q.2) ((hK q.1).inter_right (hK' q.2).isClosed)
    (inter_subset_left.trans (hKe q.1)) (inter_subset_right.trans (hKe' q.2))
  -- One bound for the finitely many pairs `(i, j)`.
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun i j x hx ξ ↦ (hC (i, j) x hx ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((hB ⟨(i, j), rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)

/-- **The differential of a function read in a chart is a gradient.** If `h` agrees with `f ∘ e⁻¹`
near `e x`, the frequency dual to `df_x ∘ (de_x)⁻¹` is the gradient of `h` at `e x`. -/
theorem toDual_symm_mvfderiv_comp_inverse_eq_gradient {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source) {f : M → ℝ}
    {h : E → ℝ} (hh : h =ᶠ[𝓝 (e x)] fun y ↦ f (e.symm y)) :
    (InnerProductSpace.toDual ℝ E).symm
        ((mvfderiv 𝓘(ℝ, E) f x).comp (mvfderiv 𝓘(ℝ, E) e x).inverse) = gradient h (e x) := by
  have hD : mvfderiv 𝓘(ℝ, E) f x =
      (fderiv ℝ (fun y ↦ f (e.symm y)) (e x)).comp (mvfderiv 𝓘(ℝ, E) e x) :=
    -- The derivative of `e` read in the model space is its `mfderiv`.
    ContinuousLinearMap.ext (mvfderiv_apply_eq_fderiv_comp_symm he hx f)
  rw [hD, ContinuousLinearMap.comp_assoc, (isInvertible_mvfderiv_chart he hx).self_comp_inverse,
    ContinuousLinearMap.comp_id, ← hh.fderiv_eq, gradient]

end Dual

end TauCeti

namespace OpenPartialHomeomorph

section Adjoint

open InnerProductSpace
open scoped InnerProduct

variable {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {IV : ModelWithCorners ℝ V H} {IW : ModelWithCorners ℝ W H'}

/-- In an open partial homeomorphism `c` into a real Hilbert space, smooth on its source with
smooth inverse on its target, a covector `ξ` at `x ∈ c.source` is read as the zero vector of `V`
exactly when it is zero. -/
theorem toDual_symm_comp_mfderiv_symm_eq_zero_iff (c : OpenPartialHomeomorph M V)
    (hc : ContMDiffOn IV 𝓘(ℝ, V) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, V) IV ∞ c.symm c.target)
    {x : M} (hx : x ∈ c.source) {ξ : TangentSpace IV x →L[ℝ] ℝ} :
    (toDual ℝ V).symm (ξ ∘L mfderiv 𝓘(ℝ, V) IV c.symm (c x)) = 0 ↔ ξ = 0 := by
  have hcx : MDifferentiableAt IV 𝓘(ℝ, V) c x :=
    (hc.mdifferentiableOn (by simp) x hx).mdifferentiableAt (c.open_source.mem_nhds hx)
  have hcsx : MDifferentiableAt 𝓘(ℝ, V) IV c.symm (c x) :=
    (hcs.mdifferentiableOn (by simp) _ (c.map_source hx)).mdifferentiableAt
      (c.open_target.mem_nhds (c.map_source hx))
  refine (toDual ℝ V).symm.map_eq_zero_iff.trans ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_,
    fun h ↦ by subst h; exact ContinuousLinearMap.zero_comp _⟩
  rw [← c.mfderiv_symm_apply_mfderiv_apply hx hcx hcsx v]
  exact congr($h (mfderiv IV 𝓘(ℝ, V) c x v))

/-- In an open partial homeomorphism `c` into a real Hilbert space, smooth on its source with
smooth inverse on its target, the covector `⟪v, ·⟫ ∘ D c(x)` at `x ∈ c.source` is read as `v`. -/
theorem toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv (c : OpenPartialHomeomorph M V)
    (hc : ContMDiffOn IV 𝓘(ℝ, V) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, V) IV ∞ c.symm c.target)
    {x : M} (hx : x ∈ c.source) (v : V) :
    (toDual ℝ V).symm ((toDual ℝ V v ∘L mfderiv IV 𝓘(ℝ, V) c x) ∘L
      mfderiv 𝓘(ℝ, V) IV c.symm (c x)) = v := by
  have hdiff : c.MDifferentiable IV 𝓘(ℝ, V) :=
    ⟨hc.mdifferentiableOn (by simp), hcs.mdifferentiableOn (by simp)⟩
  refine (toDual ℝ V).symm_apply_eq.2 (ContinuousLinearMap.ext fun w ↦ ?_)
  -- `D c(x) ∘ D(c⁻¹)(c x)` is the identity, since `c⁻¹ (c x) = x`.
  have h := congr($(hdiff.comp_symm_deriv (c.map_source hx)) w)
  rw [c.left_inv hx] at h
  exact congr_arg (toDual ℝ V v) h

/-- In an open partial homeomorphism `c` into a real Hilbert space, smooth on its source with
smooth inverse on its target, a covector `ξ` at `x ∈ c.source` is recovered from its reading
`v = ξ ∘ D(c⁻¹)(c x)` in the chart as `⟪v, ·⟫ ∘ D c(x)`. -/
theorem toDual_toDual_symm_comp_mfderiv_symm_comp_mfderiv (c : OpenPartialHomeomorph M V)
    (hc : ContMDiffOn IV 𝓘(ℝ, V) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, V) IV ∞ c.symm c.target)
    {x : M} (hx : x ∈ c.source) (ξ : TangentSpace IV x →L[ℝ] ℝ) :
    toDual ℝ V ((toDual ℝ V).symm (ξ ∘L mfderiv 𝓘(ℝ, V) IV c.symm (c x))) ∘L
      mfderiv IV 𝓘(ℝ, V) c x = ξ := by
  have hcx : MDifferentiableAt IV 𝓘(ℝ, V) c x :=
    (hc.mdifferentiableOn (by simp) x hx).mdifferentiableAt (c.open_source.mem_nhds hx)
  have hcsx : MDifferentiableAt 𝓘(ℝ, V) IV c.symm (c x) :=
    (hcs.mdifferentiableOn (by simp) _ (c.map_source hx)).mdifferentiableAt
      (c.open_target.mem_nhds (c.map_source hx))
  ext v
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congr_arg ξ (c.mfderiv_symm_apply_mfderiv_apply hx hcx hcsx v)

/-- **Covectors along a map, read in charts.** For a map `f : M → N`, open partial homeomorphisms
`c` at `x` and `c'` at `f x` into real Hilbert spaces, and a covector `η` at `f x`, the transpose of
the derivative of the coordinate expression `Φ = c' ∘ f ∘ c⁻¹` of `f` sends `η` read in `c'` to the
pulled back covector `η ∘ df_x` read in `c`, provided `f`, `c'`, and the inverses `c⁻¹`, `c'⁻¹`
are differentiable at the corresponding points. -/
theorem adjoint_fderiv_toDual_symm_comp_mfderiv_symm {c : OpenPartialHomeomorph M V}
    {c' : OpenPartialHomeomorph N W} {f : M → N} {x : M} (hx : x ∈ c.source)
    (hfx : f x ∈ c'.source) (hcs : MDifferentiableAt 𝓘(ℝ, V) IV c.symm (c x))
    (hf : MDifferentiableAt IV IW f x) (hc' : MDifferentiableAt IW 𝓘(ℝ, W) c' (f x))
    (hc's : MDifferentiableAt 𝓘(ℝ, W) IW c'.symm (c' (f x)))
    (η : TangentSpace IW (f x) →L[ℝ] ℝ) :
    ((fderiv ℝ (c' ∘ f ∘ c.symm) (c x))†)
        ((toDual ℝ W).symm (η ∘L mfderiv 𝓘(ℝ, W) IW c'.symm (c' (f x)))) =
      (toDual ℝ V).symm ((η ∘L mfderiv IV IW f x) ∘L mfderiv 𝓘(ℝ, V) IV c.symm (c x)) := by
  -- The chain rule for `Φ = c' ∘ f ∘ c⁻¹` at `c x`.
  have hf' : HasMFDerivAt IV IW f (c.symm (c x)) (mfderiv IV IW f x) := by
    rw [c.left_inv hx]
    exact hf.hasMFDerivAt
  have hc'f : HasMFDerivAt IW 𝓘(ℝ, W) c' (f (c.symm (c x))) (mfderiv IW 𝓘(ℝ, W) c' (f x)) := by
    rw [c.left_inv hx]
    exact hc'.hasMFDerivAt
  have hΦ : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, W) (c' ∘ f ∘ c.symm) (c x)
      ((mfderiv IW 𝓘(ℝ, W) c' (f x)).comp ((mfderiv IV IW f x).comp
        (mfderiv 𝓘(ℝ, V) IV c.symm (c x)))) :=
    hc'f.comp (c x) (hf'.comp (c x) hcs.hasMFDerivAt)
  have key : fderiv ℝ (c' ∘ f ∘ c.symm) (c x) = (mfderiv IW 𝓘(ℝ, W) c' (f x)).comp
      ((mfderiv IV IW f x).comp (mfderiv 𝓘(ℝ, V) IV c.symm (c x))) :=
    HasFDerivAt.fderiv hΦ.hasFDerivAt
  apply (toDual ℝ V).injective
  ext w
  rw [LinearIsometryEquiv.apply_symm_apply, toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply, key]
  exact congrArg η (c'.mfderiv_symm_apply_mfderiv_apply hfx hc' hc's _)

end Adjoint

end OpenPartialHomeomorph
