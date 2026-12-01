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
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`).

## The construction

Scalar distributions are compatible families of chart distributions: the reading of a scalar
distribution in the preferred chart `c_x` at a point `x` (`TauCeti.BundleDistribution.chartReading`)
transforms like a function under changes of charts, and compatible families of chart distributions
glue (`TauCeti.BundleDistribution.ofChartReadings`). The pullback is defined chart by chart: its
reading at `x` is, on the open set `f.chartPreimage c_x c_(f x)` where the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` is defined, the Euclidean pullback `κ_x^* T_(f x)`
(`Distribution.pullback`) of the reading of `T` at `f x`, rescaled by a constant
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

The readings of a function `u` are its distributions read in the charts for the Haar measure of
the basis `Module.finBasis ℝ E`, which normalizes the density line
(`TauCeti.BundleDistribution.chartReading_ofSection`), while the Euclidean pullback extends
composition of functions for the volume. So the chart pullbacks are rescaled by the ratio
`c_E / c_E'` of the factors `c_E = MeasureTheory.Measure.addHaarScalarFactor
(Module.finBasis ℝ E).addHaar volume` relating these measures to the volumes of `E` and `E'`,
which makes `f^*` agree with composition of continuous functions
(`TauCeti.BundleDistribution.pullback_ofSection`).

The wave front bound is read in the chart at `x`, where it is the Euclidean bound
`Distribution.isMicrolocallySmoothAt_pullback`: microlocal smoothness of a scalar distribution is
microlocal smoothness of its reading in a preferred chart
(`TauCeti.BundleDistribution.isMicrolocallySmoothAt_iff_chartReading`).

## Main declarations

* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_iff_chartReading`,
  `TauCeti.BundleTest.IsMicrolocallySmoothAt.chartReading`: microlocal smoothness of a scalar
  distribution is microlocal smoothness of its chart readings.
* `TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_chartReading`: the wave front
  hypothesis for `f`, read in the preferred charts.
* `TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`: submersions satisfy the wave
  front hypothesis for every scalar distribution.
* `TauCeti.BundleDistribution.pullback`: the pullback `f^* T`.
* `TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`,
  `TauCeti.BundleDistribution.eq_pullback_iff`: `f^* T` is the scalar distribution whose readings
  are the rescaled Euclidean pullbacks of the readings of `T` along the coordinate expressions
  of `f`.
* `TauCeti.BundleDistribution.pullback_chartReading_eq_pullback_chartReading`: the Euclidean
  pullbacks of the readings of `T` along `f` do not depend on the chart of `Y`.
* `TauCeti.BundleDistribution.pullback_add`, `TauCeti.BundleDistribution.pullback_smul`,
  `TauCeti.BundleDistribution.pullback_zero`, `TauCeti.BundleDistribution.pullback_neg`,
  `TauCeti.BundleDistribution.pullback_sub`: linearity in `T`.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_pullback`,
  `TauCeti.BundleDistribution.waveFrontSet_pullback_subset`: the wave front set of `f^* T` lies in
  `{(x, ξ ∘ Df(x)) | (f x, ξ) ∈ WF(T)}`.
* `TauCeti.BundleDistribution.pullback_ofSection`: for a continuous function `u` satisfying the
  wave front hypothesis, for instance a smooth one, `f^* u = u ∘ f`.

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

namespace TauCeti.BundleDistribution

/-- **Microlocal smoothness of a scalar distribution, read in a preferred chart.** For `y` in the
source of the preferred chart `c_α` at `α`, the scalar distribution `T` is microlocally smooth at a
covector `ξ` at `y` exactly when its reading in `c_α` is microlocally smooth at `c_α y` in the
direction of `ξ` read in the chart. -/
theorem isMicrolocallySmoothAt_iff_chartReading (T : BundleDistribution J Y ℝ (Trivial Y ℝ))
    (α : Y) {y : Y} (hy : y ∈ (scalarDensityChart J α).source) (ξ : TangentSpace J y →L[ℝ] ℝ) :
    BundleTest.IsMicrolocallySmoothAt T y ξ ↔
      (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart J α y)
        ((toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
          (scalarDensityChart J α y))) := by
  rw [BundleTest.isMicrolocallySmoothAt_iff T (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) (baseSetChart_source_subset _ α) hy ξ]
  -- The reading is the component along `1`, and the component along `v` is `v 1` times it.
  have hv (v : ℝ →L[ℝ] ℝ) : (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial Y ℝ x →L[ℝ] DensityBundle J Y x) α).chartComponent
        (scalarDensityChart J α) (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α)
        T v = (v 1 : ℂ) • T.chartReading α := by
    ext φ
    have hv1 : v = v 1 • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [smul_apply, chartReading_apply, Trivialization.chartComponent_def, mapCLM_apply]
    conv_lhs => rw [hv1]
    simp [Trivialization.chartDistributionCLM_apply_apply]
  refine ⟨fun h ↦ by simpa [hv] using h (.id ℝ ℝ), fun h v ↦ ?_⟩
  rw [hv]
  exact h.smul _

end TauCeti.BundleDistribution

namespace TauCeti.BundleTest

/-- **Chart readings inherit microlocal smoothness.** If a scalar distribution `T` is
microlocally smooth at a covector `ξ` at a point `y` of the preferred chart `c_α` at `α`, then its
reading in `c_α` is microlocally smooth at `c_α y` in the direction of `ξ` read in `c_α`. -/
theorem IsMicrolocallySmoothAt.chartReading {T : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    {α y : Y} (hy : y ∈ (scalarDensityChart J α).source) {ξ : TangentSpace J y →L[ℝ] ℝ}
    (h : IsMicrolocallySmoothAt T y ξ) :
    (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart J α y)
      ((toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
        (scalarDensityChart J α y))) :=
  (BundleDistribution.isMicrolocallySmoothAt_iff_chartReading T α hy ξ).1 h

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

section Pullback

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (h : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

include h in
/-- The Euclidean pullback of the reading of `T` at `f x` along the coordinate expression
`c_(f x) ∘ f ∘ c_x⁻¹` of `f` in the preferred charts. -/
private def chartPullback (x : X) :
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
private theorem restrictCLM_chartPullback_eq {x x' : X} {B : Opens E}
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
    (Distribution.restrictCLM (chartPullback h x') : 𝓓'(B, ℂ)) =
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
  calc (Distribution.restrictCLM (chartPullback h x') : 𝓓'(B, ℂ))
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
private theorem isCompatibleChartFamily_chartPullback :
    IsCompatibleChartFamily I
      (fun x ↦ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)))
      (chartPullback h) := by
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
  rw [restrictCLM_chartPullback_eq h hB hBW hBσ (hκ.comp (hσ.1.mono hB) hBσ)
      (f.mapsTo_chartPreimage.comp hBσ)
      (adjoint_fderiv_apply_ne_zero_comp_of_surjective (hκ.differentiableOn (by simp))
        ((hσ.1.mono hB).differentiableOn (by simp)) hBσ hσsurj hN),
    chartPullback, pullback_comp_of_surjective hκ f.mapsTo_chartPreimage (hσ.1.mono hB) hBσ
      hσsurj hN, pullback_eq_compCLMOfSubmersion _ hBσ hσsurj,
    compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hσ.1 hσ.2 hB hBσ]

omit [T2Space X] in
/-- **Independence of the chart in the target.** On an open set `B` of the target of the
preferred chart `c_α` that `f`, read in charts, maps into the sources of the preferred charts
`c_β₁` and `c_β₂` of `Y`, the Euclidean pullbacks of the readings of `T` in `c_β₁` and in `c_β₂`
along the coordinate expressions `c_β₁ ∘ f ∘ c_α⁻¹` and `c_β₂ ∘ f ∘ c_α⁻¹` agree. -/
theorem pullback_chartReading_eq_pullback_chartReading (α : X) (β₁ β₂ : Y) {B : Opens E}
    (hB₁ : B ≤ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J β₁))
    (hB₂ : B ≤ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J β₂)) :
    (T.chartReading β₁).pullback (scalarDensityChart J β₁ ∘ f ∘ (scalarDensityChart I α).symm)
        ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
          (contMDiffOn_baseSetChart _ β₁)).mono hB₁)
        (f.mapsTo_chartPreimage.mono_left hB₁)
        (fun z hz ↦ adjoint_fderiv_apply_ne_zero_chartReading h α β₁ z (hB₁ hz)) =
      (T.chartReading β₂).pullback (scalarDensityChart J β₂ ∘ f ∘ (scalarDensityChart I α).symm)
        ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
          (contMDiffOn_baseSetChart _ β₂)).mono hB₂)
        (f.mapsTo_chartPreimage.mono_left hB₂)
        (fun z hz ↦ adjoint_fderiv_apply_ne_zero_chartReading h α β₂ z (hB₂ hz)) := by
  -- Read `f` in `c_β₂` as `ρ` after `f` read in `c_β₁`, for the transition `ρ = c_β₂ ∘ c_β₁⁻¹`.
  set ρ := (scalarDensityChart J β₁).symm.trans (scalarDensityChart J β₂)
  have hρ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := J) β₂ β₁
  have hρsurj : ∀ z ∈ (⟨ρ.source, ρ.open_source⟩ : Opens E'), Surjective (fderiv ℝ ρ z) :=
    fun _ hz ↦ (ρ.isInvertible_fderiv_of_contDiffOn hρ.1 hρ.2 (by simp) hz).surjective
  have hf₁ (z : E) (hz : z ∈ B) :
      f ((scalarDensityChart I α).symm z) ∈ (scalarDensityChart J β₁).source :=
    (f.mem_chartPreimage.1 (hB₁ hz)).2
  have hmapsρ : MapsTo (scalarDensityChart J β₁ ∘ f ∘ (scalarDensityChart I α).symm) B
      (⟨ρ.source, ρ.open_source⟩ : Opens E') := fun z hz ↦ by
    refine ⟨(scalarDensityChart J β₁).map_source (hf₁ z hz), ?_⟩
    simpa [(scalarDensityChart J β₁).left_inv (hf₁ z hz)] using (f.mem_chartPreimage.1 (hB₂ hz)).2
  have hρeq : EqOn (scalarDensityChart J β₂ ∘ f ∘ (scalarDensityChart I α).symm)
      (ρ ∘ (scalarDensityChart J β₁ ∘ f ∘ (scalarDensityChart I α).symm)) B := fun z hz ↦ by
    simp [ρ, (scalarDensityChart J β₁).left_inv (hf₁ z hz)]
  -- On the source of `ρ`, the reading in `c_β₁` is the pullback along `ρ` of the reading in `c_β₂`.
  have htarget : (Distribution.restrictCLM (T.chartReading β₁) :
      𝓓'(⟨ρ.source, ρ.open_source⟩, ℂ)) =
      compCLMOfSubmersion volume volume ρ hρ.1 (mapsTo_scalarDensityChart_symm_trans β₂ β₁)
        hρsurj (T.chartReading β₂) := by
    rw [compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hρ.1 hρ.2 subset_rfl]
    exact restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph T β₂ β₁ subset_rfl
  have hρt : (⟨ρ.source, ρ.open_source⟩ : Opens E') ≤
      ⟨(scalarDensityChart J β₁).target, (scalarDensityChart J β₁).open_target⟩ :=
    fun z hz ↦ ((OpenPartialHomeomorph.trans_source _ _).subset hz).1
  rw [pullback_eq_pullback_compCLMOfSubmersion
      ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
        (contMDiffOn_baseSetChart _ β₁)).mono hB₁) hmapsρ hρ.1
      (mapsTo_scalarDensityChart_symm_trans β₂ β₁) hρsurj _ _ hρeq,
    ← pullback_restrictCLM _ hρt hmapsρ]
  exact pullback_eq_pullback_of_eq htarget _ _ _ _

include h in
/-- The Euclidean pullbacks of the readings of `T`, rescaled by the ratio `c_E / c_E'` of the scalar
factors relating the Haar measures of `Module.finBasis ℝ E` and `Module.finBasis ℝ E'` to the
volumes, so that they are the readings of `u ∘ f` when `T` is a function `u`. -/
private def pullbackReading (x : X) :
    𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ) :=
  ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
    Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) • chartPullback h x

omit [T2Space X] in
/-- The rescaled Euclidean pullbacks of the readings of `T` form a compatible family. -/
private theorem isCompatibleChartFamily_pullbackReading :
    IsCompatibleChartFamily I
      (fun x ↦ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)))
      (pullbackReading h) :=
  isCompatibleChartFamily_iff.2 fun x x' B hB hBW hBσ ↦ by
    rw [pullbackReading, pullbackReading, map_smul, map_smul,
      isCompatibleChartFamily_iff.1 (isCompatibleChartFamily_chartPullback h) x x' B hB hBW hBσ]

omit [T2Space X] in
/-- The rescaled Euclidean pullbacks of the readings of `T` are real distributions. -/
private theorem mapCLM_conj_pullbackReading (x : X) :
    mapCLM Complex.conjCLE.toContinuousLinearMap (pullbackReading h x) = pullbackReading h x := by
  rw [pullbackReading, map_smul, chartPullback, ← pullback_mapCLM_conj]
  congr 2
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
Euclidean pullback `κ_x^* T_(f x)` of the reading of `T` at `f x`, multiplied by the ratio
`c_E / c_E'` of the scalar factors relating the Haar measures of `Module.finBasis ℝ E` and
`Module.finBasis ℝ E'` to the volumes
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`). This normalization makes `f^*`
extend composition with `f` of continuous functions
(`TauCeti.BundleDistribution.pullback_ofSection`). -/
def pullback : BundleDistribution I X ℝ (Trivial X ℝ) :=
  ofChartReadings (fun _ ↦ f.chartPreimage_le) extChartAt_mem_chartPreimage
    (mapCLM_conj_pullbackReading h) (isCompatibleChartFamily_pullbackReading h)

/-- **The pullback in charts.** On the domain of the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` in the preferred charts at `x` and `f x`, the reading of `f^* T`
at `x` is the Euclidean pullback `κ_x^* T_(f x)` of the reading of `T` at `f x`, multiplied by the
ratio `c_E / c_E'` of the scalar factors relating the Haar measures of `Module.finBasis ℝ E` and
`Module.finBasis ℝ E'` to the volumes. -/
@[simp]
theorem restrictCLM_chartReading_pullback (x : X) :
    (Distribution.restrictCLM ((T.pullback f h).chartReading x) :
        𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ)) =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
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
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f`, to the Euclidean pullback `κ_x^* T_(f x)` multiplied by the
ratio `c_E / c_E'` of the scalar factors relating the Haar measures of `Module.finBasis ℝ E` and
`Module.finBasis ℝ E'` to the volumes. -/
theorem eq_pullback_iff {S : BundleDistribution I X ℝ (Trivial X ℝ)} :
    S = T.pullback f h ↔ ∀ x, (Distribution.restrictCLM (S.chartReading x) :
        𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ)) =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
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
    restrictCLM_chartReading_pullback]
  refine (smul_add _ _ _).symm.trans (congrArg _ ?_)
  rw [← Distribution.pullback_add]
  congr 1
  exact (chartReading_add S T (f x)).symm

/-- The pullback is homogeneous. -/
theorem pullback_smul (a : ℝ)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (a • T).pullback f (fun p hp ↦
      hT p (mem_of_subset_of_mem (BundleTest.waveFrontSet_smul_subset a T) hp)) =
      a • T.pullback f hT := by
  refine ((eq_pullback_iff (T := a • T) _).2 fun x ↦ ?_).symm
  rw [chartReading_smul, Distribution.restrictCLM_smul, restrictCLM_chartReading_pullback]
  refine (smul_comm _ _ _).trans (congrArg _ ?_)
  rw [← Distribution.pullback_smul]
  congr 1
  exact (chartReading_smul a T (f x)).symm

/-- The pullback of the zero distribution is zero. -/
@[simp]
theorem pullback_zero :
    (0 : BundleDistribution J Y ℝ (Trivial Y ℝ)).pullback f
      (fun p hp ↦ absurd (BundleTest.waveFrontSet_zero.subset hp) (notMem_empty p)) = 0 := by
  refine ((eq_pullback_iff _).2 fun x ↦ ?_).symm
  simp only [chartReading_zero, map_zero, Distribution.pullback_zero]
  ext φ
  simp

/-- The pullback commutes with negation. -/
@[simp]
theorem pullback_neg
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (-T).pullback f (fun p hp ↦ hT p ((BundleTest.waveFrontSet_neg T).subset hp)) =
      -T.pullback f hT := by
  refine ((eq_pullback_iff (T := -T) _).2 fun x ↦ ?_).symm
  rw [chartReading_neg, map_neg, restrictCLM_chartReading_pullback]
  refine (smul_neg _ _).symm.trans (congrArg _ ?_)
  rw [← Distribution.pullback_neg (h := fun z hz η hm ↦ adjoint_fderiv_apply_ne_zero_chartReading hT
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
    restrictCLM_chartReading_pullback]
  refine (smul_sub _ _ _).symm.trans (congrArg _ ?_)
  rw [← Distribution.pullback_sub]
  congr 1
  exact (chartReading_sub S T (f x)).symm

end Linear

/-! ### The wave front set of the pullback -/

omit [T2Space X] [T2Space Y] in
/-- Every covector `η` read in the preferred chart `c_β` at `f x` is the reading of a covector `ξ`
at `f x`, and the transpose of the derivative of `c_β ∘ f ∘ c_α⁻¹` takes `η` to `ξ ∘ Df(x)` read in
the preferred chart `c_α`. -/
private theorem exists_adjoint_fderiv_eq_toDual_symm_comp_mfderiv {α : X} {β : Y} {x : X}
    (hxc : x ∈ (scalarDensityChart I α).source) (hfx : f x ∈ (scalarDensityChart J β).source)
    (η : E') :
    ∃ ξ : TangentSpace J (f x) →L[ℝ] ℝ,
      (toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J β).symm
          (scalarDensityChart J β (f x))) = η ∧
        (fderiv ℝ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
            (scalarDensityChart I α x)).adjoint η =
          (toDual ℝ E).symm ((ξ ∘L mfderiv I J f x) ∘L
            mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm (scalarDensityChart I α x)) := by
  have hc : (scalarDensityChart I α).MDifferentiable I 𝓘(ℝ, E) := mdifferentiable_baseSetChart _ α
  have hd : (scalarDensityChart J β).MDifferentiable J 𝓘(ℝ, E') := mdifferentiable_baseSetChart _ β
  obtain ⟨ξ, hξ⟩ := (hd.comp_mfderiv_symm_bijective hfx).2 (toDual ℝ E' η)
  simp only at hξ
  have hread := congrArg (toDual ℝ E').symm hξ
  simp only [LinearIsometryEquiv.symm_apply_apply] at hread
  refine ⟨ξ, hread, ?_⟩
  rw [← hread]
  exact OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hxc hfx
    (hc.2.mdifferentiableAt ((scalarDensityChart I α).open_target.mem_nhds
      ((scalarDensityChart I α).map_source hxc)))
    (f.contMDiff.mdifferentiableAt (by simp))
    (hd.1.mdifferentiableAt ((scalarDensityChart J β).open_source.mem_nhds hfx))
    (hd.2.mdifferentiableAt ((scalarDensityChart J β).open_target.mem_nhds
      ((scalarDensityChart J β).map_source hfx))) ξ

section WaveFrontSet

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (h : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ζ` be a
nonzero covector at `x`. If `T` is microlocally smooth at every covector `ξ` at `f x` with
`ξ ∘ Df(x) = ζ`, then `f^* T` is microlocally smooth at `ζ`. -/
theorem isMicrolocallySmoothAt_pullback {x : X} {ζ : TangentSpace I x →L[ℝ] ℝ} (hζ : ζ ≠ 0)
    (hT : ∀ ξ : TangentSpace J (f x) →L[ℝ] ℝ, ξ ∘L mfderiv I J f x = ζ →
      BundleTest.IsMicrolocallySmoothAt T (f x) ξ) :
    BundleTest.IsMicrolocallySmoothAt (T.pullback f h) x ζ := by
  have hc : (scalarDensityChart I x).MDifferentiable I 𝓘(ℝ, E) := mdifferentiable_baseSetChart _ x
  have hxc : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
  have hfx : f x ∈ (scalarDensityChart J (f x)).source := mem_baseSetChart_source _ (f x)
  -- Read `f^* T` in the preferred chart at `x`, near `c_x x`, as a Euclidean pullback.
  have hxB := f.map_mem_chartPreimage hxc hfx
  rw [isMicrolocallySmoothAt_iff_chartReading _ x hxc,
    ← isMicrolocallySmoothAt_restrictCLM_iff f.chartPreimage_le hxB,
    restrictCLM_chartReading_pullback, ← Complex.coe_smul (E := 𝓓'(_, ℂ))]
  refine (Distribution.isMicrolocallySmoothAt_pullback _ _ _ hxB
    (mt (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff _
      (contMDiffOn_baseSetChart _ x) (contMDiffOn_baseSetChart_symm _ x) hxc).1 hζ)
    fun η hη ↦ ?_).smul _
  -- `η` is the reading of a covector `ξ` at `f x` with `ξ ∘ Df(x) = ζ`.
  obtain ⟨ξ, hread, key⟩ := exists_adjoint_fderiv_eq_toDual_symm_comp_mfderiv hxc hfx η
  have hξζ : ξ ∘L mfderiv I J f x = ζ := (hc.comp_mfderiv_symm_bijective hxc).1 <|
    (toDual ℝ E).symm.injective (key.symm.trans hη)
  have hT' := (isMicrolocallySmoothAt_iff_chartReading T (f x) hfx ξ).1 (hT ξ hξζ)
  simp only [Function.comp_apply, (scalarDensityChart I x).left_inv hxc]
  exact (congrArg ((T.chartReading (f x)).IsMicrolocallySmoothAt _) hread).mp hT'

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector of the wave
front set of `f^* T` at a point `x` is `ξ ∘ Df(x)` for a covector `ξ` of the wave front set of `T`
at `f x`:

`WF(f^* T) ⊆ {(x, ξ ∘ Df(x)) | (f x, ξ) ∈ WF(T)}`.

By the hypothesis on `WF(T)`, these covectors `ξ ∘ Df(x)` are nonzero. -/
theorem waveFrontSet_pullback_subset :
    BundleTest.waveFrontSet I (T.pullback f h) ⊆
      {p | ∃ ξ : TangentSpace J (f p.proj) →L[ℝ] ℝ,
        (⟨f p.proj, ξ⟩ : CotangentBundle J Y) ∈ BundleTest.waveFrontSet J T ∧
          ξ ∘L mfderiv I J f p.proj = p.snd} := by
  rintro ⟨x, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hmem
  refine hns (isMicrolocallySmoothAt_pullback h hζ fun ξ hξ ↦ ?_)
  by_contra hns'
  refine hmem ⟨ξ, BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hζ ?_, hns'⟩, hξ⟩
  have h0' : ξ = 0 := h0
  rw [← hξ, h0', zero_comp]

end WaveFrontSet

/-! ### Agreement with composition of functions -/

section OfSection

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [SigmaCompactSpace X] [SigmaCompactSpace Y]

/-- **Agreement with composition of functions.** For a continuous function `u` on `Y` whose
distribution satisfies the wave front hypothesis, for instance a smooth function, the pullback of
the distribution of `u` along `f` is the distribution of `u ∘ f`. -/
theorem pullback_ofSection {u : Y → ℝ} (hu : Continuous u)
    (hWF : ∀ p ∈ BundleTest.waveFrontSet J (ofSection J ℝ (W := Trivial Y ℝ) u), ∀ x,
      f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (ofSection J ℝ (W := Trivial Y ℝ) u).pullback f hWF =
      ofSection I ℝ (W := Trivial X ℝ) fun x ↦ u (f x) := by
  refine ((eq_pullback_iff _).2 fun α ↦ ?_).symm
  have hc' : (Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume : ℝ) ≠ 0 :=
    (NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)).ne'
  set d := scalarDensityChart J (f α)
  set F : E' → ℂ := fun y ↦ (u (d.symm y) : ℂ)
  have hF : ContinuousOn F (⟨d.target, d.open_target⟩ : Opens E') :=
    (Complex.continuous_ofReal.comp hu).comp_continuousOn d.continuousOn_symm
  have hread := chartReading_ofSection (I := J) (((Trivial.homeomorphProd Y ℝ).symm.continuous.comp
    (continuous_id.prodMk hu)).locallyIntegrableSection J) (f α)
  rw [← Complex.coe_smul (E := 𝓓'(_, ℂ))] at hread
  rw [pullback_eq_pullback_of_eq hread _ _ _ fun z hz η hη ↦
      adjoint_fderiv_apply_ne_zero_chartReading hWF α (f α) z hz η (hread ▸ hη)]
  -- The Euclidean pullback of the function `F` read in the chart at `f α` is `F ∘ κ_α`.
  have hWF₀ : ∀ z ∈ f.chartPreimage (scalarDensityChart I α) d, ∀ η,
      ((d ∘ f ∘ (scalarDensityChart I α).symm) z, η) ∈
          (ofFun (⟨d.target, d.open_target⟩ : Opens E') F volume ⊤).waveFrontSet →
        (fderiv ℝ (d ∘ f ∘ (scalarDensityChart I α).symm) z).adjoint η ≠ 0 := fun z hz η hη ↦
    adjoint_fderiv_apply_ne_zero_chartReading hWF α (f α) z hz η (by
      rw [hread, waveFrontSet_smul (Complex.ofReal_ne_zero.2 hc')]
      exact hη)
  have hG : ContinuousOn (fun z ↦ (u (f ((scalarDensityChart I α).symm z)) : ℂ))
      (scalarDensityChart I α).target :=
    (Complex.continuous_ofReal.comp (hu.comp f.contMDiff.continuous)).comp_continuousOn
      (scalarDensityChart I α).continuousOn_symm
  rw [Distribution.pullback_smul _ _ _ hWF₀, pullback_ofFun _ _ hF,
    chartReading_ofSection (u := fun x ↦ u (f x))
      (((Trivial.homeomorphProd X ℝ).symm.continuous.comp
        (continuous_id.prodMk (hu.comp f.contMDiff.continuous))).locallyIntegrableSection I) α,
    map_smul, Distribution.restrictCLM_ofFun f.chartPreimage_le (hG.locallyIntegrableOn
      (scalarDensityChart I α).open_target.measurableSet),
    ← Complex.coe_smul (E := 𝓓'(_, ℂ)), ← Complex.coe_smul (E := 𝓓'(_, ℂ)), smul_smul]
  congr 1
  · push_cast
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hc')]
  · refine ofFun_congr_ae ((ae_restrict_iff'
      (f.chartPreimage (scalarDensityChart I α) d).isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun z hz ↦ ?_))
    simp [F, d, d.left_inv (f.mem_chartPreimage.1 hz).2]

end OfSection

end TauCeti.BundleDistribution
