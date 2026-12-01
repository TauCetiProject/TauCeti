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
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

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

The pullback is functorial. Along the identity it is the identity
(`TauCeti.BundleDistribution.pullback_id`), and for smooth maps `f : X → Y` and `g : Y → Z`,

`(g ∘ f)^* T = f^* (g^* T)`

whenever the three pullbacks are defined (`TauCeti.BundleDistribution.pullback_comp`, Hörmander I,
Theorem 8.2.4). If `f` is a submersion, this holds for every `T` for which `g^* T` is defined
(`TauCeti.BundleDistribution.pullback_comp_of_surjective`).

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

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.chartReading`: microlocal smoothness of a scalar
  distribution is inherited by its chart readings.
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
* `TauCeti.BundleDistribution.pullback_id`, `TauCeti.BundleDistribution.pullback_comp`: the
  pullback along the identity is the identity, and `(g ∘ f)^* T = f^* (g^* T)`.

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
  -- The covector `ξ = ⟪η, ·⟫ ∘ D d(f x)` at `f x` is read in `d` as `η`.
  set ξ : TangentSpace J (f x) →L[ℝ] ℝ := toDual ℝ E' η ∘L mfderiv J 𝓘(ℝ, E') d (f x)
  have hread : (toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J d.symm (d (f x))) = η := by
    have hdiff : d.MDifferentiable J 𝓘(ℝ, E') :=
      ⟨hd.mdifferentiableOn (by simp), hds.mdifferentiableOn (by simp)⟩
    have key := hdiff.comp_mfderiv_comp_mfderiv_symm (d.map_source hfz) (toDual ℝ E' η)
    rw [d.left_inv hfz] at key
    exact (congrArg (toDual ℝ E').symm key).trans ((toDual ℝ E').symm_apply_apply η)
  -- So `(f x, ξ)` lies in the wave front set of `T`.
  obtain ⟨-, hη0, hns⟩ := Distribution.mem_waveFrontSet_iff.1 hη'
  have hmem : TotalSpace.mk (f x) ξ ∈ BundleTest.waveFrontSet J T := by
    refine BundleTest.mem_waveFrontSet_iff.2 ⟨fun hξ ↦ hη0 ?_, fun hT ↦ hns ?_⟩
    · have hξ0 : ξ = 0 := hξ
      rw [← hread, hξ0]
      exact (congrArg _ (zero_comp _)).trans (map_zero _)
    · convert hT.chartReading hfz using 1
      exact hread.symm
  have hne := h _ hmem x rfl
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

/-- **The pullback in charts, on a smaller set.** On an open set `W` of the domain of the
coordinate expression `κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f`, the reading of `f^* T` at `x` is the
Euclidean pullback `κ_x^* T_(f x)` on `W`. -/
theorem restrictCLM_chartReading_pullback_of_le (x : X) {W : Opens E}
    (hW : W ≤ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))) :
    (Distribution.restrictCLM ((T.pullback f h).chartReading x) : 𝓓'(W, ℂ)) =
      (T.chartReading (f x)).pullback
        (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
        ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
          (contMDiffOn_baseSetChart _ (f x))).mono hW)
        (f.mapsTo_chartPreimage.mono_left hW)
        fun z hz ↦ adjoint_fderiv_apply_ne_zero_chartReading h x (f x) z (hW hz) := by
  rw [← Distribution.restrictCLM_restrictCLM hW f.chartPreimage_le,
    restrictCLM_chartReading_pullback, Distribution.restrictCLM_pullback _ _ hW]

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

/-! ### The identity and composition -/

section Comp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The pullback along the identity** is the identity. Every scalar distribution satisfies the
hypothesis of the pullback along the identity, a submersion
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`). -/
@[simp]
theorem pullback_id (S : BundleDistribution I X ℝ (Trivial X ℝ))
    (h : ∀ p ∈ BundleTest.waveFrontSet I S, ∀ x, (ContMDiffMap.id : C^∞⟮I, X; I, X⟯) x = p.proj →
      p.snd ∘L mfderiv I I (ContMDiffMap.id : C^∞⟮I, X; I, X⟯) x ≠ 0) :
    S.pullback ContMDiffMap.id h = S := by
  -- On the domain `D` of the coordinate expression `c_x ∘ c_x⁻¹` of the identity, which is the
  -- identity of `D`, the pullback of the reading of `S` is its restriction.
  refine ((eq_pullback_iff h).2 fun x ↦ ?_).symm
  set ι : C^∞⟮I, X; I, X⟯ := ContMDiffMap.id
  set c := scalarDensityChart I x
  set D := ι.chartPreimage c c
  have hid : ContDiffOn ℝ ∞ (id : E → E) D := contDiffOn_id
  have hidΩ : MapsTo (id : E → E) D (⟨c.target, c.open_target⟩ : Opens E) := fun _ hz ↦
    ι.chartPreimage_le hz
  have hidsurj : ∀ z ∈ D, Surjective (fderiv ℝ (id : E → E) z) := fun _ _ ↦ by
    simpa using surjective_id
  have hread : (Distribution.restrictCLM (S.chartReading x) : 𝓓'(D, ℂ)) =
      (S.chartReading x).pullback (c ∘ ι ∘ c.symm)
        (ι.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
          (contMDiffOn_baseSetChart _ x))
        ι.mapsTo_chartPreimage (adjoint_fderiv_apply_ne_zero_chartReading h x x) := by
    rw [Distribution.pullback_congr (f₂ := c ∘ ι ∘ c.symm) hid hidΩ
      (fun z hz ↦ (c.right_inv (hidΩ hz)).symm)
      (adjoint_fderiv_apply_ne_zero_of_surjective hidsurj _),
      pullback_eq_compCLMOfSubmersion hid hidΩ hidsurj, compCLMOfSubmersion_id]
  -- The goal reads `S` at `ι x`, which is `x` by definition (`ContMDiffMap.id`).
  exact hread

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [T2Space Z] [IsManifold K ∞ Z]

/-- **Composition of pullbacks** (Hörmander I, Theorem 8.2.4). Let `f : X → Y` and `g : Y → Z` be
smooth maps and `T` a scalar distribution on `Z`. If the pullbacks `g^* T`, `(g ∘ f)^* T` and
`f^* (g^* T)` are defined, that is, if the wave front set of `T` meets neither the normal set of
`g` nor that of `g ∘ f`, and that of `g^* T` does not meet the normal set of `f`, then

`(g ∘ f)^* T = f^* (g^* T)`.

Neither map needs to be a submersion. The statement only asks for the three pullbacks to be
defined; when `f` is a submersion, the last two conditions follow from the first
(`TauCeti.BundleDistribution.pullback_comp_of_surjective`). -/
theorem pullback_comp (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleDistribution K Z ℝ (Trivial Z ℝ)}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ x, g.comp f x = p.proj →
      p.snd ∘L mfderiv I K (g.comp f) x ≠ 0)
    (hf : ∀ p ∈ BundleTest.waveFrontSet J (T.pullback g hg), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0) :
    T.pullback (g.comp f) hgf = (T.pullback g hg).pullback f hf := by
  -- Compare the readings at `x` on the open set `W` where the coordinate expressions
  -- `κ_f = c_(f x) ∘ f ∘ c_x⁻¹` and `κ_(g ∘ f) = c_(g (f x)) ∘ (g ∘ f) ∘ c_x⁻¹` are both defined.
  refine ext_restrictCLM_chartReading
    (W := fun x ↦ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) ⊓
      (g.comp f).chartPreimage (scalarDensityChart I x) (scalarDensityChart K (g (f x))))
    (fun x ↦ inf_le_left.trans f.chartPreimage_le)
    (fun x ↦ ⟨extChartAt_mem_chartPreimage x, extChartAt_mem_chartPreimage (f := g.comp f) x⟩)
    fun x ↦ ?_
  set c := scalarDensityChart I x
  set d := scalarDensityChart J (f x)
  set e := scalarDensityChart K (g (f x))
  set W := f.chartPreimage c d ⊓ (g.comp f).chartPreimage c e
  have hWf : W ≤ f.chartPreimage c d := inf_le_left
  have hWgf : W ≤ (g.comp f).chartPreimage c e := inf_le_right
  have hκf : ContDiffOn ℝ ∞ (d ∘ f ∘ c.symm) (f.chartPreimage c d) :=
    f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x))
  have hκg : ContDiffOn ℝ ∞ (e ∘ g ∘ d.symm) (g.chartPreimage d e) :=
    g.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ (f x))
      (contMDiffOn_baseSetChart _ (g (f x)))
  have hWg : MapsTo (d ∘ f ∘ c.symm) W (g.chartPreimage d e) :=
    f.mapsTo_chartPreimage_inf_chartPreimage_comp g
  have hEq : EqOn ((e ∘ g ∘ d.symm) ∘ (d ∘ f ∘ c.symm)) (e ∘ g.comp f ∘ c.symm) W :=
    (f.eqOn_comp_chartPreimage g).mono hWf
  -- The wave front hypotheses in charts.
  have hNf := adjoint_fderiv_apply_ne_zero_chartReading hf x (f x)
  have hNg := adjoint_fderiv_apply_ne_zero_chartReading hg (f x) (g (f x))
  have hNgf := adjoint_fderiv_apply_ne_zero_chartReading hgf x (g (f x))
  have hNcomp := adjoint_fderiv_apply_ne_zero_of_eqOn hEq.symm fun z hz ↦ hNgf z (hWgf hz)
  -- On `W`, both readings are Euclidean pullbacks of the reading of `T` at `(g ∘ f) x`, which is
  -- `g (f x)` by definition (`ContMDiffMap.comp_apply`), and these agree by the Euclidean
  -- composition of pullbacks.
  calc (Distribution.restrictCLM ((T.pullback (g.comp f) hgf).chartReading x) : 𝓓'(W, ℂ))
      = (T.chartReading (g (f x))).pullback (e ∘ g.comp f ∘ c.symm) _ _ _ :=
        restrictCLM_chartReading_pullback_of_le hgf x hWgf
    _ = (T.chartReading (g (f x))).pullback ((e ∘ g ∘ d.symm) ∘ (d ∘ f ∘ c.symm))
          (hκg.comp (hκf.mono hWf) hWg) (g.mapsTo_chartPreimage.comp hWg) hNcomp :=
        Distribution.pullback_congr _ _ hEq hNcomp
    _ = ((T.chartReading (g (f x))).pullback (e ∘ g ∘ d.symm) hκg g.mapsTo_chartPreimage
          hNg).pullback (d ∘ f ∘ c.symm) (hκf.mono hWf) hWg
          (adjoint_fderiv_apply_ne_zero_of_comp ((hκf.mono hWf).differentiableOn (by simp)) hWg
            hκg g.mapsTo_chartPreimage hNg hNcomp) :=
        Distribution.pullback_comp (hκf.mono hWf) hWg hκg g.mapsTo_chartPreimage hNg hNcomp
    _ = (Distribution.restrictCLM ((T.pullback g hg).chartReading (f x)) :
          𝓓'(g.chartPreimage d e, ℂ)).pullback (d ∘ f ∘ c.symm) (hκf.mono hWf) hWg
          (fun z hz η hη ↦ hNf z (hWf hz) η
            ((Distribution.waveFrontSet_restrictCLM g.chartPreimage_le _).subset hη).1) := by
        congr 1
        exact (restrictCLM_chartReading_pullback hg (f x)).symm
    _ = ((T.pullback g hg).chartReading (f x)).pullback (d ∘ f ∘ c.symm) (hκf.mono hWf)
          (f.mapsTo_chartPreimage.mono_left hWf) fun z hz ↦ hNf z (hWf hz) :=
        Distribution.pullback_restrictCLM _ g.chartPreimage_le hWg _
    _ = Distribution.restrictCLM (((T.pullback g hg).pullback f hf).chartReading x) :=
        (restrictCLM_chartReading_pullback_of_le hf x hWf).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [K.Boundaryless] [T2Space Z] [IsManifold K ∞ Z] in
/-- **Composing with a submersion in the source keeps the hypothesis of the pullback.** If no
covector of a set `Γ` lies in the normal set of `g` and `f` is a submersion, then no covector of
`Γ` lies in the normal set of `g ∘ f`. -/
theorem comp_mfderiv_comp_ne_zero_of_surjective (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (hfsurj : ∀ x, Surjective (mfderiv I J f x)) {Γ : Set (CotangentBundle K Z)}
    (hg : ∀ p ∈ Γ, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0) :
    ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0 := by
  refine fun p hp x hx h0 ↦ hg p hp (f x) hx (ContinuousLinearMap.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ := hfsurj x v
  -- `D (g ∘ f)(x) = D g(f x) ∘ D f(x)`, so `p ∘ D g(f x)` vanishes on the range of `D f(x)`.
  have hcomp : mfderiv I K (g.comp f) x = (mfderiv J K g (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp] at h0
  exact congr($h0 u)

/-- **Composition with a submersion in the source.** If `f : X → Y` is a submersion, the pullback
along `g ∘ f` of a scalar distribution `T` for which `g^* T` is defined is defined as well
(`TauCeti.BundleDistribution.comp_mfderiv_comp_ne_zero_of_surjective`), and

`(g ∘ f)^* T = f^* (g^* T)`. -/
theorem pullback_comp_of_surjective (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (hfsurj : ∀ x, Surjective (mfderiv I J f x)) {T : BundleDistribution K Z ℝ (Trivial Z ℝ)}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0) :
    T.pullback (g.comp f) (comp_mfderiv_comp_ne_zero_of_surjective g f hfsurj hg) =
      (T.pullback g hg).pullback f (comp_mfderiv_ne_zero_of_surjective hfsurj) :=
  pullback_comp g f hg _ _

end Comp

end TauCeti.BundleDistribution
