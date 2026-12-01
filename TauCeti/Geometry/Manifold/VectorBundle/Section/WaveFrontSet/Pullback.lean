/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Comp
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Pulling scalar distributions back along smooth maps of manifolds

Let `f : M → N` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces `E` and `E'`, and let `T` be a scalar distribution on `N`
(`TauCeti.BundleDistribution J N ℝ (Bundle.Trivial N ℝ)`). The *normal set* of `f` consists of the
nonzero covectors `ξ` at points `f x` with `ξ ∘ Df(x) = 0`. If the wave front set of `T`
(`TauCeti.BundleTest.waveFrontSet`) does not meet it, then `T` has a pullback
`f^* T` to `M` (`TauCeti.BundleDistribution.pullback`, Hörmander I, Theorem 8.2.4 and the discussion
of distributions on manifolds after it), and

`WF(f^* T) ⊆ {(x, ξ ∘ Df(x)) | (f x, ξ) ∈ WF(T)}`

(`TauCeti.BundleDistribution.waveFrontSet_pullback_subset`). When `f` is a submersion its normal
set is empty, so every scalar distribution has a pullback
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`).

## The construction

A scalar distribution on `M` is a compatible family of chart distributions: its readings
`T_α` in the preferred charts `c_α` (`TauCeti.BundleDistribution.chartReading`) transform like
functions under the chart transitions, and every compatible family of real chart distributions
comes from a unique scalar distribution (`TauCeti.BundleDistribution.ofChartReadings`). So `f^* T`
is defined chart by chart. Near `c_α α`, the map `f` is read in the preferred charts at `α` and at
`f α` as `Φ_α = c_{f α} ∘ f ∘ c_α⁻¹`, and the reading of `f^* T` at `α` is the Euclidean pullback
`Φ_α^* T_{f α}` (`Distribution.pullback`). The hypothesis on `WF(T)` is the Euclidean hypothesis
on `WF(T_{f α})`, since the transpose of `DΦ_α` takes a covector read in `c_{f α}` to its composite
with `Df` read in `c_α` (`TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_chartReading`).

These chart pullbacks are compatible. On the overlap of the charts at `α` and `β`, the transition
`κ = c_α ∘ c_β⁻¹` is a change of variables, and `κ^* Φ_α^* T_{f α} = (Φ_α ∘ κ)^* T_{f α}` by the
functoriality of the Euclidean pullback along submersions. Here
`Φ_α ∘ κ = ρ ∘ Φ_β` for the transition `ρ = c_{f α} ∘ c_{f β}⁻¹` of `N`, and
`(ρ ∘ Φ_β)^* T_{f α} = Φ_β^* ρ^* T_{f α} = Φ_β^* T_{f β}`, by the invariance of the Euclidean
pullback under changes of coordinates in the target and the compatibility of the readings of `T`.
The chart pullbacks are real, since the Euclidean pullback of a real distribution is real
(`Distribution.mapCLM_conj_pullback`).

The readings of a function `u` are its distributions read in the charts for the Haar measure of
the basis `Module.finBasis ℝ E`, which normalizes the density line
(`TauCeti.BundleDistribution.chartReading_ofSection`), while the Euclidean pullback extends
composition of functions for the volume. So the chart pullbacks are rescaled by the ratio
`c_E / c_E'` of the factors `c_E = MeasureTheory.Measure.addHaarScalarFactor
(Module.finBasis ℝ E).addHaar volume` relating these measures to the volumes of `E` and `E'`,
which makes `f^*` agree with composition of continuous functions
(`TauCeti.BundleDistribution.pullback_ofSection`).

The wave front bound is read in the chart at `x`, where it is the Euclidean bound
`Distribution.isMicrolocallySmoothAt_pullback`. Microlocal smoothness of a scalar distribution is
microlocal smoothness of its reading in a preferred chart
(`TauCeti.BundleDistribution.isMicrolocallySmoothAt_iff_chartReading`).

## Main declarations

* `TauCeti.BundleDistribution.pullback`: the pullback `f^* T` under the wave front hypothesis.
* `TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`: the reading of `f^* T` in the
  preferred chart at `α` is, near `c_α α`, the rescaled Euclidean pullback of the reading of `T` in
  the preferred chart at `f α` along `f` read in these charts.
* `TauCeti.BundleDistribution.pullback_chartReading_eq_pullback_chartReading`: the Euclidean
  pullbacks of the readings of `T` along `f` do not depend on the chart of `N`.
* `TauCeti.BundleDistribution.pullback_ofSection`: for a continuous function `u` satisfying the
  wave front hypothesis, for instance a smooth one, `f^* u = u ∘ f`.
* `TauCeti.BundleDistribution.pullback_add`, `TauCeti.BundleDistribution.pullback_smul`:
  linearity in `T`.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_pullback`,
  `TauCeti.BundleDistribution.waveFrontSet_pullback_subset`: the wave front set of `f^* T`.
* `TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`: submersions pull back every
  scalar distribution.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_iff_chartReading`: microlocal smoothness of a
  scalar distribution, read in a preferred chart.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 and §8.2 (the wave front set and pullbacks on manifolds), and
  §6.3 (distributions on manifolds).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
  MeasureTheory Filter
open scoped Manifold ContDiff Distributions

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-! ### Microlocal smoothness read in a preferred chart -/

/-- **Microlocal smoothness of a scalar distribution, read in a preferred chart.** For `x` in the
source of the preferred chart `c_α` at `α`, the scalar distribution `T` is microlocally smooth at a
covector `ξ` at `x` exactly when its reading in `c_α` is microlocally smooth at `c_α x` in the
direction of `ξ` read in the chart. -/
theorem isMicrolocallySmoothAt_iff_chartReading (T : BundleDistribution I M ℝ (Trivial M ℝ))
    (α : M) {x : M} (hx : x ∈ (scalarDensityChart I α).source) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    BundleTest.IsMicrolocallySmoothAt T x ξ ↔
      (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart I α x)
        ((toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm
          (scalarDensityChart I α x))) := by
  rw [BundleTest.isMicrolocallySmoothAt_iff T (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) (baseSetChart_source_subset _ α) hx ξ]
  -- The reading is the component along `1`, and the component along `v` is `v 1` times it.
  have hv (v : ℝ →L[ℝ] ℝ) : (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartComponent
        (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α)
        T v = (v 1 : ℂ) • T.chartReading α := by
    ext φ
    have hv1 : v = v 1 • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [smul_apply, chartReading_apply, Trivialization.chartComponent_def, mapCLM_apply]
    conv_lhs => rw [hv1]
    simp [Trivialization.chartDistributionCLM_apply_apply]
  refine ⟨fun h ↦ by simpa [hv] using h (.id ℝ ℝ), fun h v ↦ ?_⟩
  rw [hv]
  exact h.smul _

/-! ### A smooth map read in preferred charts -/

variable {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N] {f : M → N}

omit [T2Space M] [T2Space N] in
/-- A smooth map `f` read in the preferred charts `c_α` and `c_β`, as `c_β ∘ f ∘ c_α⁻¹`, is smooth
on the part of the target of `c_α` that it maps into the source of `c_β`. -/
theorem contDiffOn_scalarDensityChart_comp_comp_symm (hf : ContMDiff I J ∞ f) (α : M) (β : N) :
    ContDiffOn ℝ ∞ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
      ((scalarDensityChart I α).target ∩
        (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J β).source)) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (contMDiffOn_baseSetChart _ β).comp ((hf.contMDiffOn (s := univ)).comp
    ((contMDiffOn_baseSetChart_symm _ α).mono inter_subset_left) fun _ _ ↦ mem_univ _)
    fun _ hy ↦ hy.2

omit [T2Space M] [T2Space N] in
/-- A map read in the preferred charts `c_α` and `c_β` takes its values in the target of `c_β`. -/
theorem mapsTo_scalarDensityChart_comp_comp_symm (α : M) (β : N) :
    MapsTo (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
      ((scalarDensityChart I α).target ∩
        (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J β).source))
      (⟨(scalarDensityChart J β).target, (scalarDensityChart J β).open_target⟩ : Opens E') :=
  fun _ hy ↦ (scalarDensityChart J β).map_source hy.2

omit [T2Space M] in
/-- **The wave front hypothesis, read in charts.** If no covector `ξ` of the wave front set of `T`
at a point `f x` satisfies `ξ ∘ Df(x) = 0`, then the reading of `T` in the preferred chart `c_β`
satisfies the hypothesis of the Euclidean pullback `Distribution.pullback` along the map
`c_β ∘ f ∘ c_α⁻¹` that reads `f` in the charts. -/
theorem adjoint_fderiv_apply_ne_zero_chartReading (hf : ContMDiff I J ∞ f)
    {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0)
    (α : M) (β : N) :
    ∀ y ∈ (scalarDensityChart I α).target ∩
        (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J β).source), ∀ η,
      ((scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) y, η) ∈
          (T.chartReading β).waveFrontSet →
        (fderiv ℝ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) y).adjoint η ≠
          0 := by
  rintro y ⟨hyt, hyf⟩ η hη
  have hc : (scalarDensityChart I α).MDifferentiable I 𝓘(ℝ, E) := mdifferentiable_baseSetChart _ α
  have hd : (scalarDensityChart J β).MDifferentiable J 𝓘(ℝ, E') := mdifferentiable_baseSetChart _ β
  obtain ⟨x, hxc, rfl⟩ : ∃ x ∈ (scalarDensityChart I α).source, scalarDensityChart I α x = y :=
    ⟨_, (scalarDensityChart I α).map_target hyt, (scalarDensityChart I α).right_inv hyt⟩
  have hfx : f x ∈ (scalarDensityChart J β).source := by
    simpa [(scalarDensityChart I α).left_inv hxc] using hyf
  obtain ⟨-, hη0, hns⟩ := Distribution.mem_waveFrontSet_iff.1 hη
  simp only [Function.comp_apply, (scalarDensityChart I α).left_inv hxc] at hns
  -- `η` is the reading of a covector `ξ` at `f x`, which lies in the wave front set of `T`.
  obtain ⟨ξ, hξ⟩ := (hd.comp_mfderiv_symm_bijective hfx).2 (toDual ℝ E' η)
  simp only at hξ
  have hread := congrArg (toDual ℝ E').symm hξ
  simp only [LinearIsometryEquiv.symm_apply_apply] at hread
  have hmem : (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T := by
    refine BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hη0 ?_, fun hs ↦ hns ?_⟩
    · have h0' : (toDual ℝ E') η = 0 := by
        rw [← hξ]
        exact (hd.comp_mfderiv_symm_eq_zero_iff hfx).2 h0
      simpa using h0'
    · exact (congrArg ((T.chartReading β).IsMicrolocallySmoothAt _) hread).mp
        ((isMicrolocallySmoothAt_iff_chartReading T β hfx ξ).1 hs)
  -- The transpose of the derivative of `c_β ∘ f ∘ c_α⁻¹` takes `η` to `ξ ∘ Df(x)` read in `c_α`.
  have key := OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hxc hfx
    (hc.2.mdifferentiableAt ((scalarDensityChart I α).open_target.mem_nhds
      ((scalarDensityChart I α).map_source hxc)))
    (hf.mdifferentiableAt (by simp))
    (hd.1.mdifferentiableAt ((scalarDensityChart J β).open_source.mem_nhds hfx))
    (hd.2.mdifferentiableAt ((scalarDensityChart J β).open_target.mem_nhds
      ((scalarDensityChart J β).map_source hfx))) ξ
  have hne := mt (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff _
    (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α) hxc).1 (hT x ξ hmem)
  exact fun h0 ↦ hne (key.symm.trans ((congrArg _ hread).trans h0))

/-! ### The pullback -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- The part of the target of the preferred chart `c_α` that `f`, read in charts, maps into the
source of the preferred chart at `f α`. -/
private abbrev pullbackDomain (hf : ContMDiff I J ∞ f) (α : M) : Opens E :=
  ⟨(scalarDensityChart I α).target ∩
      (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J (f α)).source),
    (scalarDensityChart I α).isOpen_inter_preimage_symm
      ((scalarDensityChart J (f α)).open_source.preimage hf.continuous)⟩

/-- The Euclidean pullback of the reading of `T` at `f α` along `f`, read in charts. -/
private def chartPullback (hf : ContMDiff I J ∞ f) {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0)
    (α : M) : 𝓓'(pullbackDomain hf α, ℂ) :=
  (T.chartReading (f α)).pullback (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm)
    (contDiffOn_scalarDensityChart_comp_comp_symm hf α (f α))
    (mapsTo_scalarDensityChart_comp_comp_symm α (f α))
    (adjoint_fderiv_apply_ne_zero_chartReading hf hT α (f α))

/-- Two Euclidean pullbacks of equal distributions along the same map are equal. -/
private theorem pullback_eq_pullback_of_eq {Ω : Opens E} {Ω' : Opens E'} {S S' : 𝓓'(Ω', ℂ)}
    (hSS' : S = S') {g : E → E'} (hg : ContDiffOn ℝ ∞ g Ω) (hgΩ : MapsTo g Ω Ω')
    (h : ∀ x ∈ Ω, ∀ η, (g x, η) ∈ S.waveFrontSet → (fderiv ℝ g x).adjoint η ≠ 0)
    (h' : ∀ x ∈ Ω, ∀ η, (g x, η) ∈ S'.waveFrontSet → (fderiv ℝ g x).adjoint η ≠ 0) :
    S.pullback g hg hgΩ h = S'.pullback g hg hgΩ h' := by
  subst hSS'
  rfl

omit [T2Space M] in
/-- **Independence of the chart in the target.** On an open set `B` of the target of the
preferred chart `c_α` that `f`, read in charts, maps into the sources of the preferred charts
`c_β₁` and `c_β₂` of `N`, the Euclidean pullbacks of the readings of `T` in `c_β₁` and in `c_β₂`
along `f` read in these charts agree. -/
theorem pullback_chartReading_eq_pullback_chartReading (hf : ContMDiff I J ∞ f)
    {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0)
    (α : M) (β₁ β₂ : N) {B : Opens E}
    (hB₁ : (B : Set E) ⊆ (scalarDensityChart I α).target ∩
      (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J β₁).source))
    (hB₂ : (B : Set E) ⊆ (scalarDensityChart I α).target ∩
      (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J β₂).source)) :
    (T.chartReading β₁).pullback (scalarDensityChart J β₁ ∘ f ∘ (scalarDensityChart I α).symm)
        ((contDiffOn_scalarDensityChart_comp_comp_symm hf α β₁).mono hB₁)
        ((mapsTo_scalarDensityChart_comp_comp_symm α β₁).mono_left hB₁)
        (fun y hy ↦ adjoint_fderiv_apply_ne_zero_chartReading hf hT α β₁ y (hB₁ hy)) =
      (T.chartReading β₂).pullback (scalarDensityChart J β₂ ∘ f ∘ (scalarDensityChart I α).symm)
        ((contDiffOn_scalarDensityChart_comp_comp_symm hf α β₂).mono hB₂)
        ((mapsTo_scalarDensityChart_comp_comp_symm α β₂).mono_left hB₂)
        (fun y hy ↦ adjoint_fderiv_apply_ne_zero_chartReading hf hT α β₂ y (hB₂ hy)) := by
  -- Read `f` in `c_β₂` as `ρ` after `f` read in `c_β₁`, for the transition `ρ = c_β₂ ∘ c_β₁⁻¹`.
  set ρ := (scalarDensityChart J β₁).symm.trans (scalarDensityChart J β₂)
  have hρ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := J) β₂ β₁
  have hρsurj : ∀ z ∈ (⟨ρ.source, ρ.open_source⟩ : Opens E'), Surjective (fderiv ℝ ρ z) :=
    fun _ hz ↦ (ρ.isInvertible_fderiv_of_contDiffOn hρ.1 hρ.2 (by simp) hz).surjective
  have hmapsρ : MapsTo (scalarDensityChart J β₁ ∘ f ∘ (scalarDensityChart I α).symm) B
      (⟨ρ.source, ρ.open_source⟩ : Opens E') := fun y hy ↦ by
    refine ⟨(scalarDensityChart J β₁).map_source (hB₁ hy).2, ?_⟩
    simpa [(scalarDensityChart J β₁).left_inv (hB₁ hy).2] using (hB₂ hy).2
  have hρeq : EqOn (scalarDensityChart J β₂ ∘ f ∘ (scalarDensityChart I α).symm)
      (ρ ∘ (scalarDensityChart J β₁ ∘ f ∘ (scalarDensityChart I α).symm)) B := fun y hy ↦ by
    simp [ρ, (scalarDensityChart J β₁).left_inv (hB₁ hy).2]
  -- On the source of `ρ`, the reading in `c_β₁` is the pullback along `ρ` of the reading in `c_β₂`.
  have htarget : (Distribution.restrictCLM (T.chartReading β₁) :
      𝓓'(⟨ρ.source, ρ.open_source⟩, ℂ)) =
      compCLMOfSubmersion volume volume ρ hρ.1 (mapsTo_scalarDensityChart_symm_trans β₂ β₁)
        hρsurj (T.chartReading β₂) := by
    rw [compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hρ.1 hρ.2 subset_rfl]
    exact restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph T β₂ β₁ subset_rfl
  have hρt : (⟨ρ.source, ρ.open_source⟩ : Opens E') ≤
      ⟨(scalarDensityChart J β₁).target, (scalarDensityChart J β₁).open_target⟩ :=
    fun z hz ↦ by
      simp only [ρ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
      exact hz.1
  rw [pullback_eq_pullback_compCLMOfSubmersion
      ((contDiffOn_scalarDensityChart_comp_comp_symm hf α β₁).mono hB₁) hmapsρ hρ.1
      (mapsTo_scalarDensityChart_symm_trans β₂ β₁) hρsurj _ _ hρeq,
    ← pullback_restrictCLM _ hρt hmapsρ]
  exact pullback_eq_pullback_of_eq htarget _ _ _ _

omit [T2Space M] in
/-- The chart pullbacks of `T` form a compatible family: they transform by the chart
transitions of `M`. -/
private theorem isCompatibleChartFamily_chartPullback (hf : ContMDiff I J ∞ f)
    {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0) :
    IsCompatibleChartFamily I (pullbackDomain hf) (chartPullback hf hT) := by
  refine isCompatibleChartFamily_iff.2 fun α β B hB hBβ hBα ↦ ?_
  -- On `B`, a point `y` is `c_β x` for a point `x` of the sources of `c_α` and `c_β` that `f` maps
  -- into the sources of the preferred charts at `f α` and `f β`.
  have hsrc (y : E) (hy : y ∈ B) :
      (scalarDensityChart I β).symm y ∈ (scalarDensityChart I α).source := by
    simpa using (hB hy).2
  have hfα (y : E) (hy : y ∈ B) :
      f ((scalarDensityChart I β).symm y) ∈ (scalarDensityChart J (f α)).source := by
    have h := (hBα hy).2
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, mem_preimage,
      (scalarDensityChart I α).left_inv (hsrc y hy)] at h
    exact h
  have hBβ' : (B : Set E) ⊆ (scalarDensityChart I β).target ∩
      (scalarDensityChart I β).symm ⁻¹' (f ⁻¹' (scalarDensityChart J (f α)).source) :=
    fun y hy ↦ ⟨(hBβ hy).1, hfα y hy⟩
  -- The pullback at `α`, pulled back along the chart transition `κ`, is the pullback along `f`
  -- read in `c_β` and in the preferred chart at `f α`, by a change of chart in the source.
  set κ := (scalarDensityChart I β).symm.trans (scalarDensityChart I α)
  have hκ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) α β
  have hκsurj : ∀ y ∈ B, Surjective (fderiv ℝ κ y) :=
    fun _ hy ↦ (κ.isInvertible_fderiv_of_contDiffOn hκ.1 hκ.2 (by simp) (hB hy)).surjective
  have hκeq : EqOn (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I β).symm)
      ((scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm) ∘ κ) B := fun y hy ↦ by
    simp [κ, (scalarDensityChart I α).left_inv (hsrc y hy)]
  rw [← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ.1 hκ.2 hB hBα
    (hsurj := hκsurj), chartPullback, chartPullback, restrictCLM_pullback _ _ hBβ,
    ← pullback_eq_compCLMOfSubmersion_pullback _ _ _ _ hκsurj
      ((contDiffOn_scalarDensityChart_comp_comp_symm hf β (f α)).mono hBβ')
      ((mapsTo_scalarDensityChart_comp_comp_symm β (f α)).mono_left hBβ') hκeq _
      fun y hy ↦ adjoint_fderiv_apply_ne_zero_chartReading hf hT β (f α) y (hBβ' hy)]
  -- By a change of chart in the target, this is the pullback at `β`, restricted to `B`.
  exact pullback_chartReading_eq_pullback_chartReading hf hT β (f β) (f α) hBβ hBβ'

/-- The chart pullbacks of `T`, rescaled by the ratio of the Haar factors of `E` and `E'` so that
they are the readings of the composite `u ∘ f` when `T` is a function `u`. -/
private def pullbackReading (hf : ContMDiff I J ∞ f) {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0)
    (α : M) : 𝓓'(pullbackDomain hf α, ℂ) :=
  ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
    Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) • chartPullback hf hT α

omit [T2Space M] in
/-- The rescaled chart pullbacks of `T` form a compatible family. -/
private theorem isCompatibleChartFamily_pullbackReading (hf : ContMDiff I J ∞ f)
    {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0) :
    IsCompatibleChartFamily I (pullbackDomain hf) (pullbackReading hf hT) :=
  isCompatibleChartFamily_iff.2 fun α β B hB hBβ hBα ↦ by
    rw [pullbackReading, pullbackReading, map_smul, map_smul,
      isCompatibleChartFamily_iff.1 (isCompatibleChartFamily_chartPullback hf hT) α β B hB hBβ hBα]

omit [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The domain of the chart pullbacks at `α` lies in the target of the preferred chart at `α`. -/
private theorem pullbackDomain_le (hf : ContMDiff I J ∞ f) (α : M) :
    pullbackDomain hf α ≤
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ :=
  inter_subset_left

omit [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The preferred chart at `α` reads `α` in the domain of the chart pullbacks at `α`. -/
private theorem extChartAt_mem_pullbackDomain (hf : ContMDiff I J ∞ f) (α : M) :
    extChartAt I α α ∈ pullbackDomain hf α := by
  have hα : α ∈ (scalarDensityChart I α).source := mem_baseSetChart_source _ α
  rw [← coe_baseSetChart (F := ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α]
  refine ⟨(scalarDensityChart I α).map_source hα, ?_⟩
  simp only [mem_preimage, (scalarDensityChart I α).left_inv hα]
  exact mem_baseSetChart_source _ (f α)

omit [T2Space M] in
/-- The chart pullbacks of `T` are real distributions. -/
private theorem mapCLM_conj_pullbackReading (hf : ContMDiff I J ∞ f)
    {T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0)
    (α : M) :
    mapCLM Complex.conjCLE.toContinuousLinearMap (pullbackReading hf hT α) =
      pullbackReading hf hT α := by
  rw [pullbackReading, map_smul, chartPullback,
    mapCLM_conj_pullback _ _ _ (mapCLM_conj_chartReading T _)]

/-- **The pullback of a scalar distribution along a smooth map** (Hörmander I, Theorem 8.2.4 and
§8.2 on manifolds). Let `f : M → N` be smooth, and let `T` be a scalar distribution on `N` whose
wave front set does not meet the normal set of `f`: no covector `ξ` of `WF(T)` at a point `f x`
satisfies `ξ ∘ Df(x) = 0`. Then `f^* T` is the scalar distribution on `M` whose reading in each
preferred chart `c_α` is, near `c_α α`, the Euclidean pullback `Distribution.pullback` of the
reading of `T` in the preferred chart at `f α` along `f` read in these charts, multiplied by the
ratio `c_E / c_E'` of the scalar factors relating the Haar measures of `Module.finBasis ℝ E` and
`Module.finBasis ℝ E'` to the volumes
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`). This normalization makes `f^*`
extend composition with `f` of continuous functions
(`TauCeti.BundleDistribution.pullback_ofSection`). -/
def pullback (T : BundleDistribution J N ℝ (Trivial N ℝ)) (f : M → N) (hf : ContMDiff I J ∞ f)
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0) :
    BundleDistribution I M ℝ (Trivial M ℝ) :=
  ofChartReadings (S := pullbackReading hf hT) (pullbackDomain_le hf)
    (extChartAt_mem_pullbackDomain hf) (mapCLM_conj_pullbackReading hf hT)
    (isCompatibleChartFamily_pullbackReading hf hT)

variable (hf : ContMDiff I J ∞ f) {T : BundleDistribution J N ℝ (Trivial N ℝ)}
  (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
    (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0)

/-- **The pullback in charts.** On every open set `B` of the target of the preferred chart `c_α`
that `f`, read in charts, maps into the source of the preferred chart `c_{f α}` at `f α`, the
reading of `f^* T` in `c_α` is the Euclidean pullback of the reading of `T` in `c_{f α}` along
`c_{f α} ∘ f ∘ c_α⁻¹`, multiplied by the ratio of the scalar factors relating the Haar measures of
`Module.finBasis ℝ E` and `Module.finBasis ℝ E'` to the volumes. -/
theorem restrictCLM_chartReading_pullback (α : M) {B : Opens E}
    (hB : (B : Set E) ⊆ (scalarDensityChart I α).target ∩
      (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J (f α)).source)) :
    (Distribution.restrictCLM ((T.pullback f hf hT).chartReading α) : 𝓓'(B, ℂ)) =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
        (T.chartReading (f α)).pullback
        (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm)
        ((contDiffOn_scalarDensityChart_comp_comp_symm hf α (f α)).mono hB)
        ((mapsTo_scalarDensityChart_comp_comp_symm α (f α)).mono_left hB)
        fun y hy ↦ adjoint_fderiv_apply_ne_zero_chartReading hf hT α (f α) y (hB hy) := by
  have hBW : B ≤ pullbackDomain hf α := hB
  rw [← restrictCLM_restrictCLM hBW (pullbackDomain_le hf α), pullback,
    restrictCLM_chartReading_ofChartReadings, pullbackReading, map_smul, chartPullback,
    restrictCLM_pullback _ _ hBW]

/-! ### Linearity -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A real multiple of a complex distribution is the multiple by the real number viewed as a
complex number. -/
private theorem real_smul_eq_ofReal_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens V} (r : ℝ) (S : 𝓓'(Ω, ℂ)) : r • S = (r : ℂ) • S := by
  ext φ
  simp [Complex.real_smul]

/-- **Additivity of the pullback.** -/
theorem pullback_add {S T : BundleDistribution J N ℝ (Trivial N ℝ)}
    (hS : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J S → ξ ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T → ξ ∘L mfderiv I J f x ≠ 0) :
    (S + T).pullback f hf (fun x ξ h ↦
        (BundleTest.waveFrontSet_add_subset S T h).elim (hS x ξ) (hT x ξ)) =
      S.pullback f hf hS + T.pullback f hf hT := by
  refine ext_restrictCLM_chartReading (pullbackDomain_le hf) (extChartAt_mem_pullbackDomain hf)
    fun α ↦ ?_
  rw [chartReading_add, map_add,
    restrictCLM_chartReading_pullback hf _ α (B := pullbackDomain hf α) subset_rfl,
    restrictCLM_chartReading_pullback hf hS α (B := pullbackDomain hf α) subset_rfl,
    restrictCLM_chartReading_pullback hf hT α (B := pullbackDomain hf α) subset_rfl,
    pullback_eq_pullback_of_eq (chartReading_add S T (f α)) _ _ _ fun y hy η hη ↦
      (Distribution.waveFrontSet_add_subset _ _ hη).elim
        (adjoint_fderiv_apply_ne_zero_chartReading hf hS α (f α) y hy η)
        (adjoint_fderiv_apply_ne_zero_chartReading hf hT α (f α) y hy η),
    Distribution.pullback_add, smul_add]

/-- **Homogeneity of the pullback.** -/
theorem pullback_smul (a : ℝ) :
    (a • T).pullback f hf (fun x ξ h ↦ hT x ξ (BundleTest.waveFrontSet_smul_subset a T h)) =
      a • T.pullback f hf hT := by
  refine ext_restrictCLM_chartReading (pullbackDomain_le hf) (extChartAt_mem_pullbackDomain hf)
    fun α ↦ ?_
  rw [chartReading_smul, map_smul,
    restrictCLM_chartReading_pullback hf _ α (B := pullbackDomain hf α) subset_rfl,
    restrictCLM_chartReading_pullback hf hT α (B := pullbackDomain hf α) subset_rfl,
    smul_comm, real_smul_eq_ofReal_smul a,
    pullback_eq_pullback_of_eq ((chartReading_smul a T (f α)).trans
      (real_smul_eq_ofReal_smul a _)) _ _ _ fun y hy η hη ↦
      adjoint_fderiv_apply_ne_zero_chartReading hf hT α (f α) y hy η
        (Distribution.waveFrontSet_smul_subset _ _ hη),
    Distribution.pullback_smul]

/-! ### The wave front set of the pullback -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A real multiple of a microlocally smooth distribution is microlocally smooth. -/
private theorem isMicrolocallySmoothAt_real_smul {Ω : Opens E} {S : 𝓓'(Ω, ℂ)} {y ξ : E}
    (h : S.IsMicrolocallySmoothAt y ξ) (r : ℝ) : (r • S).IsMicrolocallySmoothAt y ξ := by
  rw [real_smul_eq_ofReal_smul]
  exact h.smul _

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ζ` be a
nonzero covector at `x`. If `T` is microlocally smooth at every covector `ξ` at `f x` with
`ξ ∘ Df(x) = ζ`, then `f^* T` is microlocally smooth at `ζ`. -/
theorem isMicrolocallySmoothAt_pullback {x : M} {ζ : TangentSpace I x →L[ℝ] ℝ} (hζ : ζ ≠ 0)
    (h : ∀ ξ : TangentSpace J (f x) →L[ℝ] ℝ, ξ ∘L mfderiv I J f x = ζ →
      BundleTest.IsMicrolocallySmoothAt T (f x) ξ) :
    BundleTest.IsMicrolocallySmoothAt (T.pullback f hf hT) x ζ := by
  have hc : (scalarDensityChart I x).MDifferentiable I 𝓘(ℝ, E) := mdifferentiable_baseSetChart _ x
  have hd : (scalarDensityChart J (f x)).MDifferentiable J 𝓘(ℝ, E') :=
    mdifferentiable_baseSetChart _ (f x)
  have hxc : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
  have hfx : f x ∈ (scalarDensityChart J (f x)).source := mem_baseSetChart_source _ (f x)
  -- Read `f^* T` in the preferred chart at `x`, near `c_x x`, as a Euclidean pullback.
  set B : Opens E := ⟨(scalarDensityChart I x).target ∩
      (scalarDensityChart I x).symm ⁻¹' (f ⁻¹' (scalarDensityChart J (f x)).source),
    (scalarDensityChart I x).isOpen_inter_preimage_symm
      ((scalarDensityChart J (f x)).open_source.preimage hf.continuous)⟩
  have hxB : scalarDensityChart I x x ∈ B := ⟨(scalarDensityChart I x).map_source hxc, by
    simpa [(scalarDensityChart I x).left_inv hxc] using hfx⟩
  rw [isMicrolocallySmoothAt_iff_chartReading _ x hxc,
    ← isMicrolocallySmoothAt_restrictCLM_iff (Ω' := B) inter_subset_left hxB,
    restrictCLM_chartReading_pullback hf hT x subset_rfl]
  refine isMicrolocallySmoothAt_real_smul (Distribution.isMicrolocallySmoothAt_pullback _ _ _ hxB
    (mt (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff _
      (contMDiffOn_baseSetChart _ x) (contMDiffOn_baseSetChart_symm _ x) hxc).1 hζ)
    fun η hη ↦ ?_) _
  -- `η` is the reading of a covector `ξ` at `f x` with `ξ ∘ Df(x) = ζ`.
  obtain ⟨ξ, hξ⟩ := (hd.comp_mfderiv_symm_bijective hfx).2 (toDual ℝ E' η)
  simp only at hξ
  have hread := congrArg (toDual ℝ E').symm hξ
  simp only [LinearIsometryEquiv.symm_apply_apply] at hread
  have key := OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hxc hfx
    (hc.2.mdifferentiableAt ((scalarDensityChart I x).open_target.mem_nhds
      ((scalarDensityChart I x).map_source hxc)))
    (hf.mdifferentiableAt (by simp))
    (hd.1.mdifferentiableAt ((scalarDensityChart J (f x)).open_source.mem_nhds hfx))
    (hd.2.mdifferentiableAt ((scalarDensityChart J (f x)).open_target.mem_nhds
      ((scalarDensityChart J (f x)).map_source hfx))) ξ
  have hξζ : ξ ∘L mfderiv I J f x = ζ := (hc.comp_mfderiv_symm_bijective hxc).1 <|
    (toDual ℝ E).symm.injective (key.symm.trans ((congrArg _ hread).trans hη))
  have hT' := (isMicrolocallySmoothAt_iff_chartReading T (f x) hfx ξ).1 (h ξ hξζ)
  simp only [Function.comp_apply, (scalarDensityChart I x).left_inv hxc]
  exact (congrArg ((T.chartReading (f x)).IsMicrolocallySmoothAt _) hread).mp hT'

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector of the wave
front set of `f^* T` at a point `x` is `ξ ∘ Df(x)` for a covector `ξ` of the wave front set of `T`
at `f x`:

`WF(f^* T) ⊆ {(x, ξ ∘ Df(x)) | (f x, ξ) ∈ WF(T)}`.

By the hypothesis on `WF(T)`, these covectors `ξ ∘ Df(x)` are nonzero. -/
theorem waveFrontSet_pullback_subset :
    BundleTest.waveFrontSet I (T.pullback f hf hT) ⊆
      {p | ∃ ξ : TangentSpace J (f p.proj) →L[ℝ] ℝ,
        (⟨f p.proj, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T ∧
          ξ ∘L mfderiv I J f p.proj = p.snd} := by
  rintro ⟨x, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hmem
  refine hns (isMicrolocallySmoothAt_pullback hf hT hζ fun ξ hξ ↦ ?_)
  by_contra hns'
  refine hmem ⟨ξ, BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hζ ?_, hns'⟩, hξ⟩
  have h0' : ξ = 0 := h0
  rw [← hξ, h0', zero_comp]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [J.Boundaryless]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] in
/-- The hypothesis of `TauCeti.BundleDistribution.pullback` holds for every scalar distribution
when `f` is a submersion: a covector `ξ` with `ξ ∘ Df(x) = 0` vanishes when `Df(x)` is
surjective. -/
theorem comp_mfderiv_ne_zero_of_surjective (hsurj : ∀ x, Surjective (mfderiv I J f x))
    (T : BundleDistribution J N ℝ (Trivial N ℝ)) :
    ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈ BundleTest.waveFrontSet J T →
        ξ ∘L mfderiv I J f x ≠ 0 := fun x ξ hξ h0 ↦
  (BundleTest.mem_waveFrontSet_iff.1 hξ).1 <| ContinuousLinearMap.ext fun v ↦ by
    obtain ⟨u, rfl⟩ := hsurj x v
    exact congr($h0 u)

/-! ### Agreement with composition of functions -/

section OfSection

variable [SigmaCompactSpace M]

variable [SigmaCompactSpace N] in
/-- **Agreement with composition of functions.** For a continuous function `u` on `N` whose
distribution satisfies the wave front hypothesis, for instance a smooth function, the pullback of
the distribution of `u` along `f` is the distribution of `u ∘ f`. -/
theorem pullback_ofSection {u : N → ℝ} (hu : Continuous u)
    (hWF : ∀ x (ξ : TangentSpace J (f x) →L[ℝ] ℝ),
      (⟨f x, ξ⟩ : CotangentBundle J N) ∈
          BundleTest.waveFrontSet J (ofSection J ℝ (W := Trivial N ℝ) u) →
        ξ ∘L mfderiv I J f x ≠ 0) :
    (ofSection J ℝ (W := Trivial N ℝ) u).pullback f hf hWF =
      ofSection I ℝ (W := Trivial M ℝ) fun x ↦ u (f x) := by
  refine ext_restrictCLM_chartReading (pullbackDomain_le hf) (extChartAt_mem_pullbackDomain hf)
    fun α ↦ ?_
  have hc' : (Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume : ℝ) ≠ 0 :=
    (NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)).ne'
  set d := scalarDensityChart J (f α)
  set F : E' → ℂ := fun y ↦ (u (d.symm y) : ℂ)
  have hF : ContinuousOn F (⟨d.target, d.open_target⟩ : Opens E') :=
    (Complex.continuous_ofReal.comp hu).comp_continuousOn d.continuousOn_symm
  have hread := chartReading_ofSection (I := J) hu (f α)
  rw [real_smul_eq_ofReal_smul] at hread
  rw [restrictCLM_chartReading_pullback hf hWF α (B := pullbackDomain hf α) subset_rfl,
    pullback_eq_pullback_of_eq hread _ _ _ fun y hy η hη ↦
      adjoint_fderiv_apply_ne_zero_chartReading hf hWF α (f α) y hy η (hread ▸ hη)]
  -- The Euclidean pullback of the function `F` read in the chart at `f α` is `F ∘ Φ`.
  have hWF₀ : ∀ y ∈ (pullbackDomain hf α : Set E), ∀ η,
      ((d ∘ f ∘ (scalarDensityChart I α).symm) y, η) ∈
          (ofFun (⟨d.target, d.open_target⟩ : Opens E') F volume ⊤).waveFrontSet →
        (fderiv ℝ (d ∘ f ∘ (scalarDensityChart I α).symm) y).adjoint η ≠ 0 := fun y hy η hη ↦
    adjoint_fderiv_apply_ne_zero_chartReading hf hWF α (f α) y hy η (by
      rw [hread, waveFrontSet_smul (Complex.ofReal_ne_zero.2 hc')]
      exact hη)
  have hG : ContinuousOn (fun y ↦ (u (f ((scalarDensityChart I α).symm y)) : ℂ))
      (scalarDensityChart I α).target :=
    (Complex.continuous_ofReal.comp (hu.comp hf.continuous)).comp_continuousOn
      (scalarDensityChart I α).continuousOn_symm
  rw [Distribution.pullback_smul _ _ _ hWF₀, pullback_ofFun _ _ hF,
    chartReading_ofSection (u := fun x ↦ u (f x)) (hu.comp hf.continuous) α, map_smul,
    Distribution.restrictCLM_ofFun (pullbackDomain_le hf α) (hG.locallyIntegrableOn
      (scalarDensityChart I α).open_target.measurableSet),
    real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul, smul_smul]
  congr 1
  · push_cast
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hc')]
  · refine ofFun_congr_ae ((ae_restrict_iff' (pullbackDomain hf α).isOpen.measurableSet).2
      (Eventually.of_forall fun y hy ↦ ?_))
    simp [F, d, d.left_inv hy.2]

end OfSection

end TauCeti.BundleDistribution
