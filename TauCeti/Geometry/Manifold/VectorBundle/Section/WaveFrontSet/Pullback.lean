/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.ChartPreimage
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Pulling scalar distributions back along smooth maps of manifolds

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `T` be a scalar distribution on `Y`
(`TauCeti.BundleDistribution J Y ℝ (Bundle.Trivial Y ℝ)`). The *normal set* of `f` consists of the
covectors `(f x, η)` with `η ≠ 0` and `η ∘ D f(x) = 0`. If no covector of the wave front set of `T`
(`TauCeti.BundleTest.waveFrontSet`) lies in the normal set of `f`, then `T` has a pullback
`f^* T`, a scalar distribution on `X` (`TauCeti.BundleDistribution.pullback`). This is Hörmander's
pullback on a manifold (Hörmander I, Theorem 8.2.4 and the discussion after it). When `f` is a
submersion its normal set is empty, so every scalar distribution has a pullback
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`). The wave front set of `f^* T`
lies in the pullback of that of `T` (`TauCeti.BundleDistribution.waveFrontSet_pullback_subset`):

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

## The construction

Scalar distributions are compatible families of chart distributions: the reading of a scalar
distribution in the preferred chart `c_x` at a point `x` (`TauCeti.BundleDistribution.chartReading`)
transforms like a function under changes of charts, and compatible families of chart distributions
glue (`TauCeti.BundleDistribution.ofChartReadings`). The pullback is defined chart by chart: its
reading at `x` is, on the open set `f.chartPreimage c_x c_(f x)` where the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` is defined, the Euclidean pullback `κ_x^* T_(f x)`
(`Distribution.pullback`) of the reading of `T` at `f x`
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`).

Three facts make this a compatible family of real distributions.

* The wave front hypothesis on the manifold gives the Euclidean one for each `κ_x`
  (`TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_chartReading`): the transpose of the
  derivative of `κ_x` sends the reading of a covector `η` in `c_(f x)` to the reading of `η ∘ D f`
  in `c_x` (`OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`), and readings
  of covectors in charts are injective, while a covector in the wave front set of the reading of
  `T` is the reading of one in the wave front set of `T`
  (`TauCeti.BundleTest.IsMicrolocallySmoothAt.chartReading`).
* On the overlap of the charts at `x` and `x'`, with chart transitions `σ = c_x ∘ c_x'⁻¹` and
  `τ = c_(f x) ∘ c_(f x')⁻¹`, the coordinate expressions satisfy `τ ∘ κ_x' = κ_x ∘ σ`. The
  readings of `T` satisfy `T_(f x') = τ^* T_(f x)`, so `κ_x'^* T_(f x') = (κ_x ∘ σ)^* T_(f x)`
  by the composition of a pullback with a change of variables in the target
  (`Distribution.pullback_eq_pullback_compCLMOfSubmersion`), and this is `σ^* (κ_x^* T_(f x))`
  by the composition with a change of variables in the source
  (`Distribution.pullback_comp_of_surjective`).
* The readings of a scalar distribution are real, and the Euclidean pullback commutes with
  complex conjugation (`Distribution.pullback_mapCLM_conj`).

## Main declarations

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.chartReading`,
  `TauCeti.BundleTest.isMicrolocallySmoothAt_iff_chartReading`: a scalar distribution is
  microlocally smooth at a covector exactly when its reading in a preferred chart is.
* `TauCeti.BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading`: a covector of the
  wave front set of a chart reading is read from a covector of the wave front set.
* `TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_chartReading`: the wave front
  hypothesis for `f`, read in the preferred charts.
* `TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`: submersions satisfy the wave
  front hypothesis for every scalar distribution.
* `TauCeti.BundleDistribution.pullback`: the pullback `f^* T`.
* `TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`,
  `TauCeti.BundleDistribution.eq_pullback_iff`: `f^* T` is the scalar distribution whose readings
  are the Euclidean pullbacks of the readings of `T` along the coordinate expressions of `f`.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_pullback`,
  `TauCeti.BundleDistribution.waveFrontSet_pullback_subset`: the wave front set of `f^* T` lies in
  `{(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 and §8.2 after it (the pullback on a manifold), and §6.3
  (distributions on manifolds as compatible families of chart distributions).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
  MeasureTheory
open scoped Manifold ContDiff Distributions Topology InnerProduct CompactConvergenceCLM

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]

namespace TauCeti.BundleTest

/-- **Chart readings inherit microlocal smoothness.** If a scalar distribution `T` is
microlocally smooth at a covector `ξ` at a point `y` of the preferred chart `c_α` at `α`, then its
reading in `c_α` is microlocally smooth at `c_α y` in the direction of `ξ` read in `c_α`. -/
theorem IsMicrolocallySmoothAt.chartReading {T : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    {α y : Y} (hy : y ∈ (scalarDensityChart J α).source) {ξ : TangentSpace J y →L[ℝ] ℝ}
    (h : IsMicrolocallySmoothAt T y ξ) :
    (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart J α y)
      ((toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
        (scalarDensityChart J α y))) := by
  rw [BundleDistribution.chartReading_eq_chartComponent]
  exact (isMicrolocallySmoothAt_iff T (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) (baseSetChart_source_subset _ α) hy ξ).1 h _

/-- **Microlocal smoothness read in a preferred chart.** A scalar distribution `T` is microlocally
smooth at a covector `ξ` at a point `y` of the source of the preferred chart `c_α` exactly when its
reading in `c_α` is microlocally smooth at `c_α y` in the direction of `ξ` read in the chart. The
model fibre of the scalar dual densities is the line `ℝ →L[ℝ] ℝ`, so every component of `T` in
this chart is a multiple of the reading. -/
theorem isMicrolocallySmoothAt_iff_chartReading {T : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    {α y : Y} (hy : y ∈ (scalarDensityChart J α).source) {ξ : TangentSpace J y →L[ℝ] ℝ} :
    IsMicrolocallySmoothAt T y ξ ↔
      (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart J α y)
        ((toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
          (scalarDensityChart J α y))) := by
  refine ⟨fun h ↦ h.chartReading hy, fun h ↦ (isMicrolocallySmoothAt_iff T
    (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α)
    (baseSetChart_source_subset _ α) hy ξ).2 fun v ↦ ?_⟩
  -- The component along `v` is `v 1` times the reading, the component along `1`.
  have hv : v = v 1 • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  have hcomp : (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial Y ℝ x →L[ℝ] DensityBundle J Y x) α).chartComponent
        (scalarDensityChart J α) (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α)
        T v = (v 1 : ℂ) • T.chartReading α := by
    rw [BundleDistribution.chartReading_eq_chartComponent, hv, Trivialization.chartComponent_def,
      Trivialization.chartComponent_def]
    ext φ
    simp [Distribution.mapCLM_apply]
  rw [hcomp]
  exact h.smul _

/-- **Covectors of the wave front set of a reading.** If `(c_α y, η)` lies in the wave front set of
the reading of a scalar distribution `T` in the preferred chart `c_α`, then the covector
`⟪η, ·⟫ ∘ D c_α(y)` at `y`, which the chart reads as `η`, lies in the wave front set of `T`. -/
theorem mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading
    {T : BundleDistribution J Y ℝ (Trivial Y ℝ)} {α y : Y}
    (hy : y ∈ (scalarDensityChart J α).source) {η : E'}
    (hη : (scalarDensityChart J α y, η) ∈ (T.chartReading α).waveFrontSet) :
    TotalSpace.mk y (toDual ℝ E' η ∘L mfderiv J 𝓘(ℝ, E') (scalarDensityChart J α) y) ∈
      waveFrontSet J T := by
  have hread := (scalarDensityChart J α).toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv
    (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α) hy η
  obtain ⟨-, hη0, hns⟩ := Distribution.mem_waveFrontSet_iff.1 hη
  refine mem_waveFrontSet_iff.2 ⟨fun hξ ↦ hη0 ?_, fun hT ↦ hns ?_⟩
  · -- `hξ` says that the covector of `TotalSpace.mk y _` is zero.
    have hξ0 : toDual ℝ E' η ∘L mfderiv J 𝓘(ℝ, E') (scalarDensityChart J α) y = 0 := hξ
    rw [← hread, hξ0]
    exact (congrArg _ (zero_comp _)).trans (map_zero _)
  · rw [← hread]
    exact hT.chartReading hy

end TauCeti.BundleTest

namespace TauCeti.BundleDistribution

variable {T : BundleDistribution J Y ℝ (Trivial Y ℝ)} {f : C^∞⟮I, X; J, Y⟯}

omit [T2Space X] in
/-- **The wave front hypothesis in charts.** If no covector of the wave front set of `T` lies in
the normal set of `f`, then no covector of the wave front set of the reading of `T` in the
preferred chart at `α` lies in the normal set of the coordinate expression
`c_α ∘ f ∘ c_β⁻¹` of `f` in the preferred charts at `β` and `α`. -/
theorem adjoint_fderiv_apply_ne_zero_chartReading
    (h : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (β : X) (α : Y) :
    ∀ z ∈ f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α), ∀ η,
      ((scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm) z, η) ∈
          (T.chartReading α).waveFrontSet →
        (fderiv ℝ (scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm) z).adjoint η ≠
          0 := by
  intro z hz η hη
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 hz
  set c := scalarDensityChart I β
  set d := scalarDensityChart J α
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_baseSetChart _ β
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := contMDiffOn_baseSetChart_symm _ β
  have hd : ContMDiffOn J 𝓘(ℝ, E') ∞ d d.source := contMDiffOn_baseSetChart _ α
  have hds : ContMDiffOn 𝓘(ℝ, E') J ∞ d.symm d.target := contMDiffOn_baseSetChart_symm _ α
  -- Write `z = c x`.
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ c.source, c x = z := ⟨c.symm z, c.map_target hzc, c.right_inv hzc⟩
  rw [c.left_inv hx] at hfz
  have hη' : (d (f x), η) ∈ (T.chartReading α).waveFrontSet := by
    simpa only [comp_apply, c.left_inv hx] using hη
  -- The covector `⟪η, ·⟫ ∘ D d(f x)` at `f x`, read in `d` as `η`, lies in the wave front set of
  -- `T`.
  have hread := d.toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv hd hds hfz η
  have hne := h _ (BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading hfz hη') x rfl
  rw [← hread, OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hx hfz
    ((hcs.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp))
    ((hd.contMDiffAt (d.open_source.mem_nhds hfz)).mdifferentiableAt (by simp))
    ((hds.contMDiffAt (d.open_target.mem_nhds (d.map_source hfz))).mdifferentiableAt (by simp))]
  exact mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hx).1 hne

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [J.Boundaryless] in
/-- **Submersions pull back every scalar distribution.** If the differential of `f` is surjective
at every point, the normal set of `f` is empty, so no covector of the wave front set of `T` lies in
it. -/
theorem comp_mfderiv_ne_zero_of_surjective (hf : ∀ x, Surjective (mfderiv I J f x)) :
    ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 := by
  rintro ⟨y, η⟩ hp x rfl hη
  refine (BundleTest.mem_waveFrontSet_iff.1 hp).1 (ContinuousLinearMap.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ := hf x v
  exact congr($hη u)

omit [T2Space X] [T2Space Y] in
/-- At a point `x` of the source of the preferred chart `c_α`, the transpose of the derivative of
the coordinate expression `κ_α = c_(f α) ∘ f ∘ c_α⁻¹` sends a covector `η` at `f x` read in
`c_(f α)` to `η ∘ D f(x)` read in `c_α`. -/
private theorem adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart {α x : X}
    (hx : x ∈ (scalarDensityChart I α).source) (hfx : f x ∈ (scalarDensityChart J (f α)).source)
    (η : TangentSpace J (f x) →L[ℝ] ℝ) :
    (fderiv ℝ (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm)
        (scalarDensityChart I α x)).adjoint ((toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J
          (scalarDensityChart J (f α)).symm (scalarDensityChart J (f α) (f x)))) =
      (toDual ℝ E).symm ((η ∘L mfderiv I J f x) ∘L
        mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm (scalarDensityChart I α x)) :=
  OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hx hfx
    ((mdifferentiable_scalarDensityChart α).symm.mdifferentiableAt
      ((scalarDensityChart I α).map_source hx))
    (f.contMDiff.mdifferentiableAt (by simp))
    ((mdifferentiable_scalarDensityChart (f α)).mdifferentiableAt hfx)
    ((mdifferentiable_scalarDensityChart (f α)).symm.mdifferentiableAt
      ((scalarDensityChart J (f α)).map_source hfx)) η

omit [T2Space Y] in
/-- At a point `y` of the source of the preferred chart `c_β` at `β`, every vector `ζ`, viewed as a
covector in the chart, is the reading of a covector `η` at `y`. -/
private theorem exists_toDual_symm_comp_mfderiv_symm_eq {β y : Y}
    (hy : y ∈ (scalarDensityChart J β).source) (ζ : E') :
    ∃ η : TangentSpace J y →L[ℝ] ℝ, (toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J
      (scalarDensityChart J β).symm (scalarDensityChart J β y)) = ζ := by
  obtain ⟨η, hη⟩ :=
    ((mdifferentiable_scalarDensityChart β).comp_mfderiv_symm_bijective hy).2 (toDual ℝ E' ζ)
  exact ⟨η, (congrArg (toDual ℝ E').symm hη).trans ((toDual ℝ E').symm_apply_apply ζ)⟩

section Pullback

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (h : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

include h in
/-- The Euclidean pullback of the reading of `T` at `f x` along the coordinate expression
`c_(f x) ∘ f ∘ c_x⁻¹` of `f` in the preferred charts. -/
private def pullbackReading (x : X) :
    𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ) :=
  (T.chartReading (f x)).pullback (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
    (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x)))
    f.mapsTo_chartPreimage (adjoint_fderiv_apply_ne_zero_chartReading h x (f x))

omit [T2Space X] in
/-- **Changing the chart in the target.** Let `B` be an open set of the source of the chart
transition `σ = c_x ∘ c_x'⁻¹` in the domain of `κ_x'`, mapped by `σ` into the domain of `κ_x`. On
`B`, `κ_x'^* T_(f x')` is `(κ_x ∘ σ)^* T_(f x)`: the readings of `T` satisfy
`T_(f x') = τ^* T_(f x)` for the transition `τ = c_(f x) ∘ c_(f x')⁻¹`, and `τ ∘ κ_x' = κ_x ∘ σ`. -/
private theorem restrictCLM_pullbackReading_eq {x x' : X} {B : Opens E}
    (hB : (B : Set E) ⊆ ((scalarDensityChart I x').symm.trans (scalarDensityChart I x)).source)
    (hBW : B ≤ f.chartPreimage (scalarDensityChart I x') (scalarDensityChart J (f x')))
    (hBσ : MapsTo ((scalarDensityChart I x').symm.trans (scalarDensityChart I x)) B
      (f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))))
    (hg : ContDiffOn ℝ ∞ ((scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) ∘
      (scalarDensityChart I x').symm.trans (scalarDensityChart I x)) B)
    (hgΩ : MapsTo ((scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) ∘
      (scalarDensityChart I x').symm.trans (scalarDensityChart I x)) B
      (⟨(scalarDensityChart J (f x)).target, (scalarDensityChart J (f x)).open_target⟩ : Opens E'))
    (hN : ∀ z ∈ B, ∀ η, (((scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) ∘
      (scalarDensityChart I x').symm.trans (scalarDensityChart I x)) z, η) ∈
        (T.chartReading (f x)).waveFrontSet →
      (fderiv ℝ ((scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) ∘
        (scalarDensityChart I x').symm.trans (scalarDensityChart I x)) z).adjoint η ≠ 0) :
    (Distribution.restrictCLM (pullbackReading h x') : 𝓓'(B, ℂ)) =
      (T.chartReading (f x)).pullback _ hg hgΩ hN := by
  have hτ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := J) (f x) (f x')
  have hτΩ := mapsTo_scalarDensityChart_symm_trans (I := J) (f x) (f x')
  have hN₁ := adjoint_fderiv_apply_ne_zero_chartReading h x' (f x')
  -- The preferred charts `c₁` at `x'` and `d, d₁` at `f x, f x'`, and `τ = d ∘ d₁⁻¹`.
  set c₁ := scalarDensityChart I x'
  set d := scalarDensityChart J (f x)
  set d₁ := scalarDensityChart J (f x')
  set τ := d₁.symm.trans d
  have hκ₁ : ContDiffOn ℝ ∞ (d₁ ∘ f ∘ c₁.symm) (f.chartPreimage c₁ d₁) :=
    f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x')
      (contMDiffOn_baseSetChart _ (f x'))
  have hτsurj : ∀ y ∈ τ.source, Surjective (fderiv ℝ τ y) := fun y hy ↦
    (τ.isInvertible_fderiv_of_contDiffOn hτ.1 hτ.2 (by simp) hy).surjective
  -- The coordinate expression `κ₁ = d₁ ∘ f ∘ c₁⁻¹` maps `B` into the source `Ω₁` of `τ`.
  let Ω₁ : Opens E' := ⟨τ.source, τ.open_source⟩
  have hBΩ₁ : MapsTo (d₁ ∘ f ∘ c₁.symm) B Ω₁ := f.mapsTo_symm_trans_source hB hBW hBσ
  have hΩ₁ : Ω₁ ≤ ⟨d₁.target, d₁.open_target⟩ := fun y hy ↦
    ((OpenPartialHomeomorph.trans_source _ _).subset hy).1
  have hEq := f.eqOn_comp_symm_trans (c' := d) hB hBW
  calc (Distribution.restrictCLM (pullbackReading h x') : 𝓓'(B, ℂ))
      = (T.chartReading (f x')).pullback (d₁ ∘ f ∘ c₁.symm) (hκ₁.mono hBW)
          ((f.mapsTo_chartPreimage).mono_left hBW) fun z hz ↦ hN₁ z (hBW hz) :=
        Distribution.restrictCLM_pullback hκ₁ f.mapsTo_chartPreimage hBW hN₁
    _ = (Distribution.restrictCLM (T.chartReading (f x')) : 𝓓'(Ω₁, ℂ)).pullback (d₁ ∘ f ∘ c₁.symm)
          (hκ₁.mono hBW) hBΩ₁ (fun z hz η hη ↦
            hN₁ z (hBW hz) η ((waveFrontSet_restrictCLM hΩ₁ _).subset hη).1) :=
        (pullback_restrictCLM (hκ₁.mono hBW) hΩ₁ hBΩ₁ _).symm
    _ = (compCLMOfSubmersion volume volume τ (hτ.1.mono subset_rfl) hτΩ hτsurj
          (T.chartReading (f x))).pullback (d₁ ∘ f ∘ c₁.symm) (hκ₁.mono hBW) hBΩ₁
          (adjoint_fderiv_apply_ne_zero_compCLMOfSubmersion
            ((hκ₁.mono hBW).differentiableOn (by simp)) hBΩ₁ hτ.1 hτΩ hτsurj hEq hN) := by
        congr 1
        rw [compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hτ.1 hτ.2 subset_rfl hτΩ]
        exact restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph T (f x) (f x') subset_rfl
    _ = (T.chartReading (f x)).pullback _ hg hgΩ hN :=
        (pullback_eq_pullback_compCLMOfSubmersion (hκ₁.mono hBW) hBΩ₁ hτ.1 hτΩ hτsurj hg hgΩ hEq
          hN).symm

omit [T2Space X] in
/-- The Euclidean pullbacks of the readings of `T` along the coordinate expressions of `f` form a
compatible family: with the chart transitions `σ = c_x ∘ c_x'⁻¹` and `τ = c_(f x) ∘ c_(f x')⁻¹`,
`κ_x'^* T_(f x') = (κ_x ∘ σ)^* T_(f x) = σ^* κ_x^* T_(f x)`. -/
private theorem isCompatibleChartFamily_pullbackReading :
    IsCompatibleChartFamily I
      (fun x ↦ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)))
      (pullbackReading h) := by
  refine isCompatibleChartFamily_iff.2 fun x x' B hB hBW hBσ ↦ ?_
  have hσ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) x x'
  have hN := adjoint_fderiv_apply_ne_zero_chartReading h x (f x)
  have hκ : ContDiffOn ℝ ∞ (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
      (f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))) :=
    f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x))
  -- The transition `σ = c ∘ c₁⁻¹` of the preferred charts `c` at `x` and `c₁` at `x'` is a
  -- change of variables.
  have hσsurj : ∀ z ∈ B,
      Surjective (fderiv ℝ ((scalarDensityChart I x').symm.trans (scalarDensityChart I x)) z) :=
    fun z hz ↦ (OpenPartialHomeomorph.isInvertible_fderiv_of_contDiffOn _ hσ.1 hσ.2 (by simp)
      (hB hz)).surjective
  rw [restrictCLM_pullbackReading_eq h hB hBW hBσ (hκ.comp (hσ.1.mono hB) hBσ)
      (f.mapsTo_chartPreimage.comp hBσ)
      (adjoint_fderiv_apply_ne_zero_comp_of_surjective (hκ.differentiableOn (by simp))
        ((hσ.1.mono hB).differentiableOn (by simp)) hBσ hσsurj hN),
    pullbackReading, pullback_comp_of_surjective hκ f.mapsTo_chartPreimage (hσ.1.mono hB) hBσ
      hσsurj hN, pullback_eq_compCLMOfSubmersion _ hBσ hσsurj,
    compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hσ.1 hσ.2 hB hBσ]

omit [T2Space X] in
/-- The Euclidean pullbacks of the readings of `T` are real distributions. -/
private theorem mapCLM_conj_pullbackReading (x : X) :
    mapCLM Complex.conjCLE.toContinuousLinearMap (pullbackReading h x) = pullbackReading h x := by
  rw [pullbackReading, ← pullback_mapCLM_conj]
  congr 1
  exact mapCLM_conj_chartReading T (f x)

omit [T2Space X] [T2Space Y] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] in
private theorem extChartAt_mem_chartPreimage (x : X) :
    extChartAt I x x ∈ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) := by
  have hx : scalarDensityChart I x x ∈
      f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) :=
    f.map_mem_chartPreimage (mem_baseSetChart_source _ x) (mem_baseSetChart_source _ (f x))
  rwa [coe_baseSetChart] at hx

variable (T f) in
/-- **The pullback of a scalar distribution along a smooth map** (Hörmander I, Theorem 8.2.4).
Let `T` be a scalar distribution on `Y` such that no covector `(f x, η)` of its wave front set
satisfies `η ∘ D f(x) = 0`, that is, the wave front set of `T` does not meet the normal set of `f`.
Then `f^* T` is the scalar distribution on `X` whose reading in the preferred chart `c_x` at each
`x` is, where the coordinate expression `κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` is defined, the
Euclidean pullback `κ_x^* T_(f x)` of the reading of `T` at `f x`
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`). -/
def pullback : BundleDistribution I X ℝ (Trivial X ℝ) :=
  ofChartReadings (fun _ ↦ f.chartPreimage_le) extChartAt_mem_chartPreimage
    (mapCLM_conj_pullbackReading h) (isCompatibleChartFamily_pullbackReading h)

/-- **The pullback in charts.** On the domain of the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` in the preferred charts at `x` and `f x`, the reading of `f^* T`
at `x` is the Euclidean pullback `κ_x^* T_(f x)` of the reading of `T` at `f x`. -/
@[simp]
theorem restrictCLM_chartReading_pullback (x : X) :
    (Distribution.restrictCLM ((T.pullback f h).chartReading x) :
        𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ)) =
      (T.chartReading (f x)).pullback
        (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
        (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
          (contMDiffOn_baseSetChart _ (f x)))
        f.mapsTo_chartPreimage (adjoint_fderiv_apply_ne_zero_chartReading h x (f x)) :=
  restrictCLM_chartReading_ofChartReadings (fun _ ↦ f.chartPreimage_le)
    extChartAt_mem_chartPreimage (mapCLM_conj_pullbackReading h)
    (isCompatibleChartFamily_pullbackReading h) x

/-- **Characterization of the pullback.** A scalar distribution on `X` is `f^* T` exactly when its
reading at every `x` restricts, on the domain of the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f`, to the Euclidean pullback `κ_x^* T_(f x)`. -/
theorem eq_pullback_iff {S : BundleDistribution I X ℝ (Trivial X ℝ)} :
    S = T.pullback f h ↔ ∀ x, (Distribution.restrictCLM (S.chartReading x) :
        𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ)) =
      (T.chartReading (f x)).pullback
        (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
        (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
          (contMDiffOn_baseSetChart _ (f x)))
        f.mapsTo_chartPreimage (adjoint_fderiv_apply_ne_zero_chartReading h x (f x)) :=
  eq_ofChartReadings_iff (fun _ ↦ f.chartPreimage_le) extChartAt_mem_chartPreimage
    (mapCLM_conj_pullbackReading h) (isCompatibleChartFamily_pullbackReading h)

end Pullback

section Linear

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- The pullback is additive. -/
theorem pullback_add {S : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (S + T).pullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_add_subset S T) hp).elim (hS p) (hT p)) =
      S.pullback f hS + T.pullback f hT := by
  refine ((eq_pullback_iff (T := S + T) _).2 fun x ↦ ?_).symm
  rw [chartReading_add, map_add, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback, ← Distribution.pullback_add]
  congr 1
  exact (chartReading_add S T (f x)).symm

/-- The pullback is homogeneous. -/
theorem pullback_smul (a : ℝ)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (a • T).pullback f (fun p hp ↦
      hT p (mem_of_subset_of_mem (BundleTest.waveFrontSet_smul_subset a T) hp)) =
      a • T.pullback f hT := by
  refine ((eq_pullback_iff (T := a • T) _).2 fun x ↦ ?_).symm
  rw [chartReading_smul, Distribution.restrictCLM_smul, restrictCLM_chartReading_pullback,
    ← Distribution.pullback_smul]
  congr 1
  exact (chartReading_smul a T (f x)).symm

/-- The pullback of the zero distribution is zero. -/
@[simp]
theorem pullback_zero :
    (0 : BundleDistribution J Y ℝ (Trivial Y ℝ)).pullback f
      (fun p hp ↦ absurd (BundleTest.waveFrontSet_zero.subset hp) (notMem_empty p)) = 0 := by
  refine ((eq_pullback_iff _).2 fun x ↦ ?_).symm
  simp only [chartReading_zero, map_zero, Distribution.pullback_zero]

/-- The pullback commutes with negation. -/
@[simp]
theorem pullback_neg
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (-T).pullback f (fun p hp ↦ hT p ((BundleTest.waveFrontSet_neg T).subset hp)) =
      -T.pullback f hT := by
  refine ((eq_pullback_iff (T := -T) _).2 fun x ↦ ?_).symm
  rw [chartReading_neg, map_neg, restrictCLM_chartReading_pullback,
    ← Distribution.pullback_neg (h := fun z hz η hm ↦ adjoint_fderiv_apply_ne_zero_chartReading hT
      x (f x) z hz η ((Distribution.waveFrontSet_neg _).subset hm))]
  congr 1
  exact (chartReading_neg T (f x)).symm

/-- The pullback commutes with subtraction. -/
theorem pullback_sub {S : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (S - T).pullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_sub_subset S T) hp).elim (hS p) (hT p)) =
      S.pullback f hS - T.pullback f hT := by
  refine ((eq_pullback_iff (T := S - T) _).2 fun x ↦ ?_).symm
  rw [chartReading_sub, map_sub, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback, ← Distribution.pullback_sub]
  congr 1
  exact (chartReading_sub S T (f x)).symm

end Linear

section WaveFrontSet

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ξ ≠ 0` be
a covector at `x ∈ X`. If `T` is microlocally smooth at every covector `η` at `f x` with
`η ∘ D f(x) = ξ`, then `f^* T` is microlocally smooth at `ξ`. -/
theorem isMicrolocallySmoothAt_pullback
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    {x : X} {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : ∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ξ →
      BundleTest.IsMicrolocallySmoothAt T (f x) η) :
    BundleTest.IsMicrolocallySmoothAt (T.pullback f hT) x ξ := by
  have hx : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
  have hfx : f x ∈ (scalarDensityChart J (f x)).source := mem_baseSetChart_source _ (f x)
  have hcx : scalarDensityChart I x x ∈
      f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) :=
    f.map_mem_chartPreimage hx hfx
  -- It suffices to show that the reading of `f^* T` in the chart at `x` is microlocally smooth.
  refine (BundleTest.isMicrolocallySmoothAt_iff _ (contMDiffOn_baseSetChart _ x)
    (contMDiffOn_baseSetChart_symm _ x) (baseSetChart_source_subset _ x) hx ξ).2 fun v ↦ ?_
  rw [chartComponent_eq_smul_chartReading]
  refine Distribution.IsMicrolocallySmoothAt.smul ?_ _
  rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff f.chartPreimage_le hcx,
    restrictCLM_chartReading_pullback]
  refine Distribution.isMicrolocallySmoothAt_pullback _ _ _ hcx
    (mt ((scalarDensityChart I x).toDual_symm_comp_mfderiv_symm_eq_zero_iff
      (contMDiffOn_baseSetChart _ x) (contMDiffOn_baseSetChart_symm _ x) hx).1 hξ) fun ζ hζ ↦ ?_
  -- The covector `ζ` reads a covector `η` at `f x`, with `η ∘ D f(x) = ξ`.
  obtain ⟨η, hζη⟩ := exists_toDual_symm_comp_mfderiv_symm_eq hfx ζ
  have hηξ : η ∘L mfderiv I J f x = ξ := by
    have key := adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart hx hfx η
    rw [hζη, hζ] at key
    exact ((mdifferentiable_scalarDensityChart x).comp_mfderiv_symm_bijective hx).1
      ((toDual ℝ E).symm.injective key).symm
  have hT' := (h η hηξ).chartReading hfx
  rw [hζη] at hT'
  have hΦ : (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
      (scalarDensityChart I x x) = scalarDensityChart J (f x) (f x) := by
    rw [Function.comp_apply, Function.comp_apply, (scalarDensityChart I x).left_inv hx]
  rwa [hΦ]

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector `ξ` at `x`
in the wave front set of `f^* T` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set
of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`. -/
theorem waveFrontSet_pullback_subset
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    BundleTest.waveFrontSet I (T.pullback f hT) ⊆
      {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
        TotalSpace.mk (f p.proj) η ∈ BundleTest.waveFrontSet J T ∧
          η ∘L mfderiv I J f p.proj = p.snd} := by
  intro p hp
  obtain ⟨hne, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (isMicrolocallySmoothAt_pullback hT hne fun η hη ↦ ?_)
  by_contra hη'
  refine hcon ⟨η, BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hne ?_, hη'⟩, hη⟩
  have h0' : η = 0 := h0
  rw [← hη, h0', ContinuousLinearMap.zero_comp]

end WaveFrontSet

end TauCeti.BundleDistribution
