/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Comp
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DensityChart
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Pulling back distributions along smooth maps of manifolds

Let `f : X → Y` be a smooth map of boundaryless manifolds modelled on finite-dimensional real inner
product spaces, and let `u` be a scalar distribution on `Y`, a continuous linear functional on the
density tests `TauCeti.BundleTest J ℝ (TauCeti.DensityBundle J Y)`. Suppose that the wave front set
of `u` does not meet the **normal set** of `f`: no covector `(f x, η)` of `WF(u)` satisfies
`η ∘ D f(x) = 0`. This file constructs the **pullback** `f^* u` (`TauCeti.BundleTest.pullback`), a
distribution on `X`, and proves Hörmander's bound for its wave front set
(`TauCeti.BundleTest.waveFrontSet_pullback_subset`):

`WF(f^* u) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(u)}`.

## The construction

In the preferred density charts `c` of `X` at `x` and `c'` of `Y` at `f x`
(`TauCeti.densityChart`), `u` is read as a distribution `u'` on the target of `c'`
(`TauCeti.BundleTest.densityChartComponent`), and `f` as its coordinate expression
`Φ = c' ∘ f ∘ c⁻¹` (`TauCeti.BundleTest.pullbackChartMap`) on the open set
`pullbackChartDomain f x` where it is defined. The wave front condition on `u` gives the Euclidean
one for `u'` and `Φ` (`TauCeti.BundleTest.adjoint_fderiv_pullbackChartMap_ne_zero`), since the
transpose of `D Φ` sends a covector `η` read in `c'` to `η ∘ D f` read in `c`
(`OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`). So the Euclidean pullback
`Φ^* u'` (`Distribution.pullback`) is defined: this is the **chart pullback**
`TauCeti.BundleTest.chartPullback`.

The chart pullbacks agree on overlaps (`TauCeti.BundleTest.restrictCLM_chartPullback`). The readings
of `u` in two charts of `Y` differ by the pullback along the transition `κ'`, with no Jacobian
factor (`TauCeti.BundleTest.restrictCLM_densityChartComponent`), the coordinate expressions of `f`
differ by the transitions `κ` of `X` and `κ'` of `Y`, `Φ₁ ∘ κ = κ' ∘ Φ₂`, and the Euclidean pullback
is functorial (`Distribution.pullback_comp_of_surjective`,
`Distribution.pullback_eq_pullback_compCLMOfSubmersion`). The chart pullbacks are real, being
limits of values of the real reading `u'`
(`TauCeti.BundleTest.mapCLM_ofRealCLM_comp_reCLM_chartPullback`).

To glue them, each is turned into a functional on all density tests of `X` with a cutoff `ψ`
equal to `1` near `x`: `s ↦ Re (Φ^* u') (ψ s read in c)`. Two of these agree on the tests supported
where both cutoffs are `1`, which is read in a chart through the vanishing criterion
`Bundle.Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM`, and they are glued by
`TauCeti.BundleTest.glue`. The result is characterized by its readings: in the preferred density
charts at every `x` it reads as the chart pullback
(`TauCeti.BundleTest.restrictCLM_densityChartComponent_pullback`,
`TauCeti.BundleTest.eq_pullback_iff`), so it does not depend on the choice of cutoffs.

The wave front bound is read in the same charts: the reading of `f^* u` at `x` is `Φ^* u'`, whose
wave front set is bounded by the Euclidean theorem
(`Distribution.isMicrolocallySmoothAt_pullback`), and covectors are transported to and from the
charts by `TauCeti.BundleTest.isMicrolocallySmoothAt_iff`.

## Main declarations

* `TauCeti.BundleTest.pullbackChartDomain`, `TauCeti.BundleTest.pullbackChartMap`: the coordinate
  expression `c' ∘ f ∘ c⁻¹` of `f` in preferred density charts and its domain.
* `TauCeti.BundleTest.chartPullback`: the pullback of the reading of `u` along it.
* `TauCeti.BundleTest.restrictCLM_chartPullback`: the chart pullbacks agree on overlaps.
* `TauCeti.BundleTest.pullback`: the pullback `f^* u`.
* `TauCeti.BundleTest.restrictCLM_densityChartComponent_pullback`,
  `TauCeti.BundleTest.eq_pullback_iff`: `f^* u` is the distribution read in charts as the chart
  pullbacks.
* `TauCeti.BundleTest.isMicrolocallySmoothAt_pullback`,
  `TauCeti.BundleTest.waveFrontSet_pullback_subset`: the wave front set of `f^* u`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 and the discussion after it (the pullback and its wave front set,
  on open sets of `ℝⁿ` and on manifolds).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace Distribution MeasureTheory
open scoped Manifold ContDiff Topology Distributions InnerProduct CompactConvergenceCLM

namespace TauCeti

namespace BundleTest

/-! ### The pullback in a pair of preferred charts -/

section ChartPullback

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  (f : C^∞⟮I, X; J, Y⟯)

/-- The open set of the target of the preferred density chart `c` of `X` at `x` on which the
coordinate expression `c' ∘ f ∘ c⁻¹` of `f` is defined, `c'` being the preferred density chart of
`Y` at `f x`: the points `z` with `f (c⁻¹ z)` in the source of `c'`. -/
def pullbackChartDomain (x : X) : Opens E :=
  ⟨(densityChart I X x).target ∩
      (densityChart I X x).symm ⁻¹' (f ⁻¹' (densityChart J Y (f x)).source),
    (densityChart I X x).isOpen_inter_preimage_symm
      ((densityChart J Y (f x)).open_source.preimage f.contMDiff.continuous)⟩

/-- A point `z` lies in the domain of the coordinate expression of `f` at `x` when `f (c⁻¹ z)`
lies in the source of the preferred density chart at `f x`. -/
theorem mem_pullbackChartDomain {x : X} {z : E} :
    z ∈ pullbackChartDomain f x ↔ z ∈ (densityChart I X x).target ∧
      f ((densityChart I X x).symm z) ∈ (densityChart J Y (f x)).source :=
  Iff.rfl

/-- The coordinate expression `c' ∘ f ∘ c⁻¹` of `f` in the preferred density charts `c` at `x`
and `c'` at `f x`. -/
def pullbackChartMap (x : X) : E → E' :=
  densityChart J Y (f x) ∘ f ∘ (densityChart I X x).symm

/-- The coordinate expression of `f` is smooth on its domain. -/
theorem contDiffOn_pullbackChartMap (x : X) :
    ContDiffOn ℝ ∞ (pullbackChartMap f x) (pullbackChartDomain f x) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (contMDiffOn_densityChart (f x)).comp
    ((f.contMDiff.contMDiffOn (s := univ)).comp
      ((contMDiffOn_densityChart_symm x).mono fun z hz ↦ hz.1) fun _ _ ↦ mem_univ _)
      fun _ hz ↦ hz.2

/-- The coordinate expression of `f` takes values in the target of the preferred density chart at
`f x`. -/
theorem mapsTo_pullbackChartMap (x : X) :
    MapsTo (pullbackChartMap f x) (pullbackChartDomain f x)
      (⟨(densityChart J Y (f x)).target, (densityChart J Y (f x)).open_target⟩ : Opens E') :=
  fun _ hz ↦ (densityChart J Y (f x)).map_source hz.2

variable [T2Space Y] {f} {u : BundleTest J ℝ (DensityBundle J Y) →L_c[ℝ] ℝ}

/-- **The wave front condition in charts.** If no covector of the wave front set of `u` over a
point `f x` is annihilated by the differential of `f` at `x`, then in the preferred density charts
the wave front set of the reading of `u` does not meet the normal set of the coordinate expression
of `f`. -/
theorem adjoint_fderiv_pullbackChartMap_ne_zero
    (hu : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ), TotalSpace.mk (f x) η ∈ waveFrontSet J u →
      η ∘L mfderiv I J f x ≠ 0) (x : X) :
    ∀ z ∈ pullbackChartDomain f x, ∀ η, (pullbackChartMap f x z, η) ∈
      (densityChartComponent u (f x)).waveFrontSet →
        (fderiv ℝ (pullbackChartMap f x) z).adjoint η ≠ 0 := by
  intro z hz η hη h0
  set c := densityChart I X x
  set c' := densityChart J Y (f x)
  obtain ⟨hzc, hzf⟩ := hz
  set p := c.symm z
  have hzf : f p ∈ c'.source := hzf
  have hp : p ∈ c.source := c.map_target hzc
  have hzp : c p = z := c.right_inv hzc
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_densityChart x
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := contMDiffOn_densityChart_symm x
  have hc' : ContMDiffOn J 𝓘(ℝ, E') ∞ c' c'.source := contMDiffOn_densityChart (f x)
  have hc's : ContMDiffOn 𝓘(ℝ, E') J ∞ c'.symm c'.target := contMDiffOn_densityChart_symm (f x)
  have hc'q := mdifferentiableAt_densityChart (I := J) hzf
  have hc'sq := mdifferentiableAt_densityChart_symm (I := J) (c'.map_source hzf)
  have hcsz : MDifferentiableAt 𝓘(ℝ, E) I c.symm (c p) :=
    hzp ▸ mdifferentiableAt_densityChart_symm hzc
  -- The covector `ξ` at `f p` read as `η` in the chart `c'`.
  set ξ : TangentSpace J (f p) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ E' η : E' →L[ℝ] ℝ) ∘L mfderiv J 𝓘(ℝ, E') c' (f p)
  have hξ := toDual_symm_comp_mfderiv_densityChart_symm (I := J) hzf η
  have hη0 : η ≠ 0 := (Distribution.mem_waveFrontSet_iff.1 hη).2.1
  -- `(f p, ξ)` lies in the wave front set of `u`.
  have hmem : TotalSpace.mk (f p) ξ ∈ waveFrontSet J u := by
    refine mem_waveFrontSet_iff.2 ⟨fun hξ0 ↦ hη0 ?_,
      fun hsm ↦ (Distribution.mem_waveFrontSet_iff.1 hη).2.2 ?_⟩
    · rw [← hξ]
      exact (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c' hc' hc's hzf).2 hξ0
    · have h := ((isMicrolocallySmoothAt_iff u hc' hc's (densityChart_source_subset (f x)) hzf
        ξ).1 hsm) 1
      rwa [hξ, ← densityChartComponent_def] at h
  refine hu p ξ hmem ?_
  have key := OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hp hzf hcsz
    (f.contMDiff.mdifferentiableAt (by simp)) hc'q hc'sq ξ
  rw [hξ] at key
  have h0' : (InnerProductSpace.toDual ℝ E).symm
      ((ξ ∘L mfderiv I J f p) ∘L mfderiv 𝓘(ℝ, E) I c.symm (c p)) = 0 := by
    rw [← key, hzp]
    exact h0
  exact (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hc hcs hp).1 h0'

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- The pullback of the reading of `u` in the preferred density chart at `f x` along the
coordinate expression `c' ∘ f ∘ c⁻¹` of `f` (`Distribution.pullback`), a distribution on the part
`pullbackChartDomain f x` of the target of the preferred density chart at `x`. -/
def chartPullback
    (hu : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ), TotalSpace.mk (f x) η ∈ waveFrontSet J u →
      η ∘L mfderiv I J f x ≠ 0) (x : X) : 𝓓'(pullbackChartDomain f x, ℂ) :=
  (densityChartComponent u (f x)).pullback (pullbackChartMap f x) (contDiffOn_pullbackChartMap f x)
    (mapsTo_pullbackChartMap f x) (adjoint_fderiv_pullbackChartMap_ne_zero hu x)

variable
  (hu : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ), TotalSpace.mk (f x) η ∈ waveFrontSet J u →
    η ∘L mfderiv I J f x ≠ 0)

/-- **The chart pullbacks are real.** The reading of the real functional `u` takes real values,
hence so does its pullback, a limit of values of the reading. -/
theorem mapCLM_ofRealCLM_comp_reCLM_chartPullback (x : X) :
    mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (chartPullback hu x) = chartPullback hu x := by
  ext ψ
  simp only [mapCLM_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.ofRealCLM_apply]
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, eq_comm]
  -- `P ψ` is the limit of the values of the pullback along `(z, y) ↦ Φ z + y` at `ψ ⊗ ρₙ`, which
  -- are values of the real reading of `u`.
  obtain ⟨σ, G, hσ0, -, hG⟩ := exists_seq_tensor_mollifier
    (mapsTo_inl_addSndDomain (contDiffOn_pullbackChartMap f x).continuousOn
      (mapsTo_pullbackChartMap f x)) ψ
  refine (isClosed_eq Complex.continuous_im continuous_const).mem_of_tendsto
    (tendsto_addSndPullback_pullback _ _ _ ψ hσ0 hG) (Eventually.of_forall fun n ↦ ?_)
  simp [addSndPullback_apply]

/-- **The chart pullbacks agree on overlaps.** Let `κ = c₁ ∘ c₂⁻¹` be the transition between the
preferred density charts of `X` at `x₁` and `x₂`, and `B` an open set of its source on which the
coordinate expressions of `f` at `x₁` and `x₂` are defined and which `f` sends into the source of
the preferred density chart of `Y` at `f x₁`. Then on `B` the chart pullback at `x₂` is the
pullback along `κ` of the chart pullback at `x₁`. The coordinate expressions of `f` differ by the
chart transitions `κ` of `X` and `κ'` of `Y`, the readings of `u` by `κ'`
(`TauCeti.BundleTest.restrictCLM_densityChartComponent`), and the pullback is functorial
(`Distribution.pullback_comp_of_surjective`,
`Distribution.pullback_eq_pullback_compCLMOfSubmersion`). -/
theorem restrictCLM_chartPullback (x₁ x₂ : X) {B : Opens E}
    (hB : (B : Set E) ⊆ ((densityChart I X x₂).symm.trans (densityChart I X x₁)).source)
    (hB₂ : B ≤ pullbackChartDomain f x₂)
    (hBc : MapsTo ((densityChart I X x₂).symm.trans (densityChart I X x₁)) B
      (pullbackChartDomain f x₁))
    (hBf : ∀ z ∈ (B : Set E), f ((densityChart I X x₂).symm z) ∈ (densityChart J Y (f x₁)).source) :
    (restrictCLM (chartPullback hu x₂) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph _ (contDiffOn_densityChart_symm_trans x₁ x₂)
        (contDiffOn_densityChart_symm_trans_symm x₁ x₂) hB hBc (chartPullback hu x₁) := by
  set c₁ := densityChart I X x₁
  set c₂ := densityChart I X x₂
  set c'₁ := densityChart J Y (f x₁)
  set c'₂ := densityChart J Y (f x₂)
  set κ := c₂.symm.trans c₁
  set κ' := c'₂.symm.trans c'₁
  have he := contDiffOn_densityChart_symm_trans (I := I) x₁ x₂
  have he' := contDiffOn_densityChart_symm_trans_symm (I := I) x₁ x₂
  have hk := contDiffOn_densityChart_symm_trans (I := J) (f x₁) (f x₂)
  have hk' := contDiffOn_densityChart_symm_trans_symm (I := J) (f x₁) (f x₂)
  -- The source `B'` of `κ'`, into which the coordinate expression `Φ₂` of `f` at `x₂` maps `B`.
  let B' : Opens E' := ⟨κ'.source, κ'.open_source⟩
  have hB'c : MapsTo κ' B' (⟨c'₁.target, c'₁.open_target⟩ : Opens E') :=
    fun _ hy ↦ (κ'.map_source hy).1
  have hΦ₂B' : MapsTo (pullbackChartMap f x₂) B B' := fun z hz ↦ by
    have hz₂ := hB₂ hz
    have h1 : pullbackChartMap f x₂ z = c'₂ (f (c₂.symm z)) := rfl
    rw [SetLike.mem_coe, Opens.mem_mk, OpenPartialHomeomorph.trans_source, h1,
      OpenPartialHomeomorph.symm_source]
    exact ⟨c'₂.map_source hz₂.2, by rw [mem_preimage, c'₂.left_inv hz₂.2]; exact hBf z hz⟩
  have hsurj : ∀ z ∈ (B : Set E), Surjective (fderiv ℝ κ z) := fun _ hz ↦
    (κ.isInvertible_fderiv_of_contDiffOn he he' (by simp) (hB hz)).surjective
  have hsurj' : ∀ y ∈ (B' : Set E'), Surjective (fderiv ℝ κ' y) := fun _ hy ↦
    (κ'.isInvertible_fderiv_of_contDiffOn hk hk' (by simp) hy).surjective
  have hΦ₁ := contDiffOn_pullbackChartMap f x₁
  have hΦ₂ := (contDiffOn_pullbackChartMap f x₂).mono hB₂
  -- `Φ₁ ∘ κ = κ' ∘ Φ₂` on `B`.
  have hEq : EqOn (pullbackChartMap f x₁ ∘ κ) (κ' ∘ pullbackChartMap f x₂) B := fun z hz ↦ by
    have hz₁ : c₂.symm z ∈ c₁.source := (hB hz).2
    have hz₂ := hB₂ hz
    simp only [comp_apply, pullbackChartMap, κ, κ', c₁, c₂, c'₁, c'₂,
      OpenPartialHomeomorph.coe_trans]
    rw [(densityChart I X x₁).left_inv hz₁, (densityChart J Y (f x₂)).left_inv hz₂.2]
  -- The reading of `u` at `f x₂` is the pullback along `κ'` of its reading at `f x₁`.
  have hread : (restrictCLM (densityChartComponent u (f x₂)) : 𝓓'(B', ℂ)) =
      compCLMOfSubmersion volume volume κ' (hk.mono subset_rfl) hB'c hsurj'
        (densityChartComponent u (f x₁)) := by
    rw [compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hk hk' subset_rfl hB'c]
    exact restrictCLM_densityChartComponent u (f x₁) (f x₂) subset_rfl hB'c
  have hΦκ := adjoint_fderiv_apply_ne_zero_comp_of_surjective
    (hΦ₁.differentiableOn (by simp)) (he.mono hB |>.differentiableOn (by simp)) hBc hsurj
    (adjoint_fderiv_pullbackChartMap_ne_zero hu x₁)
  rw [chartPullback, chartPullback, restrictCLM_pullback _ _ hB₂,
    ← pullback_restrictCLM hΦ₂ (Ω'' := B') (fun _ hy ↦ hy.1) hΦ₂B',
    ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume he he' hB hBc (hsurj := hsurj),
    ← pullback_eq_compCLMOfSubmersion (he.mono hB) hBc hsurj,
    ← pullback_comp_of_surjective hΦ₁ (mapsTo_pullbackChartMap f x₁) (he.mono hB) hBc hsurj]
  -- Both sides are pullbacks of the reading of `u` at `f x₁`, along `κ' ∘ Φ₂ = Φ₁ ∘ κ`.
  have := pullback_eq_pullback_compCLMOfSubmersion hΦ₂ hΦ₂B' (hk.mono subset_rfl) hB'c hsurj'
    (hΦ₁.comp (he.mono hB) hBc) ((mapsTo_pullbackChartMap f x₁).comp hBc) hEq hΦκ
  rw [this]
  -- The two distributions pulled back along `Φ₂` are equal by `hread`.
  congr 1


/-! ### Cut-off local pieces -/

section LocalPiece

variable [T2Space X] {x : X} {ψ : C^∞⟮I, X; ℝ⟯} (hψ : HasCompactSupport ψ)
  (hψS : tsupport ψ ⊆ (densityChart I X x).source ∩ f ⁻¹' (densityChart J Y (f x)).source)

include hψ hψS in
/-- The image of the support of the cutoff `ψ` in the preferred density chart at `x`. -/
private def cutoffImage : Compacts E :=
  ⟨densityChart I X x '' tsupport ψ, hψ.isCompact.image_of_continuousOn
    ((densityChart I X x).continuousOn.mono fun _ hy ↦ (hψS hy).1)⟩

omit [T2Space X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [T2Space Y] in
private theorem cutoffImage_subset_target :
    (cutoffImage hψ hψS : Set E) ⊆ (densityChart I X x).target :=
  image_subset_iff.2 fun _ hy ↦ (densityChart I X x).map_source (hψS hy).1

omit [T2Space X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [T2Space Y] in
private theorem cutoffImage_subset_domain :
    (cutoffImage hψ hψS : Set E) ⊆ pullbackChartDomain f x := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(densityChart I X x).map_source (hψS hy).1, ?_⟩
  rw [mem_preimage, mem_preimage, (densityChart I X x).left_inv (hψS hy).1]
  exact (hψS hy).2

omit [T2Space X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [T2Space Y] in
private theorem mapsTo_cutoffImage :
    MapsTo (densityChart I X x) (tsupport ψ) (cutoffImage hψ hψS) :=
  fun _ hy ↦ mem_image_of_mem _ hy

/-- The **cut-off chart pullback** at `x`: the functional `s ↦ Re (P (ψ s read in the chart))` on
the density tests of `X`, where `P` is the chart pullback at `x` (`chartPullback`) and `ψ` a cutoff
supported where the coordinate expression of `f` at `x` is defined. Near a point where `ψ = 1` it
is a local piece of the pullback of `u`. -/
private def cutoffChartPullback : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ where
  toFun s := (chartPullback hu x (TestFunction.ofSupportedInCLM ℝ
    (cutoffImage_subset_domain hψ hψS)
    ((trivializationAt ℝ (DensityBundle I X) x).chartLocalizationCLM (densityChart I X x)
      (contMDiffOn_densityChart_symm x) (densityChart_source_subset x) ψ (cutoffImage hψ hψS)
      (cutoffImage_subset_target hψ hψS) (mapsTo_cutoffImage hψ hψS) s))).re
  map_add' s s' := by simp only [map_add, Complex.add_re]
  map_smul' a s := by simp only [map_smul, Complex.real_smul, Complex.re_ofReal_mul,
    RingHom.id_apply, smul_eq_mul]
  cont := Complex.continuous_re.comp ((map_continuous (chartPullback hu x)).comp
    ((TestFunction.ofSupportedInCLM ℝ (cutoffImage_subset_domain hψ hψS)).continuous.comp
      (ContinuousLinearMap.continuous _)))

omit [T2Space X] in
private theorem cutoffChartPullback_apply (s : BundleTest I ℝ (DensityBundle I X)) :
    cutoffChartPullback hu hψ hψS s =
      (chartPullback hu x (TestFunction.ofSupportedInCLM ℝ (cutoffImage_subset_domain hψ hψS)
        ((trivializationAt ℝ (DensityBundle I X) x).chartLocalizationCLM (densityChart I X x)
          (contMDiffOn_densityChart_symm x) (densityChart_source_subset x) ψ
          (cutoffImage hψ hψS) (cutoffImage_subset_target hψ hψS) (mapsTo_cutoffImage hψ hψS)
          s))).re :=
  (rfl)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [T2Space Y] in
/-- Reading back through the cutoff `ψ` a test function `φ` supported where `ψ = 1`, extended to a
density test through the preferred density chart at `x`, gives `φ`. -/
private theorem ofSupportedInCLM_chartLocalizationCLM_chartTestCLM {R : Opens E}
    (hR : (R : Set E) ⊆ (densityChart I X x).target)
    (hRψ : ∀ z ∈ (R : Set E), ψ ((densityChart I X x).symm z) = 1)
    (hRΩ : R ≤ pullbackChartDomain f x)
    (φ : 𝓓(R, ℝ)) :
    TestFunction.ofSupportedInCLM ℝ (cutoffImage_subset_domain hψ hψS)
        ((trivializationAt ℝ (DensityBundle I X) x).chartLocalizationCLM (densityChart I X x)
          (contMDiffOn_densityChart_symm x) (densityChart_source_subset x) ψ (cutoffImage hψ hψS)
          (cutoffImage_subset_target hψ hψS) (mapsTo_cutoffImage hψ hψS)
          ((trivializationAt ℝ (DensityBundle I X) x).chartTestCLM (densityChart I X x)
            (contMDiffOn_densityChart x) (densityChart_source_subset x)
            (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))
              (TestFunction.monoCLM ℝ φ)))) =
      TestFunction.monoCLM ℝ φ := by
  have hφ0 : ∀ z, z ∉ (R : Set E) → φ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)
  refine TestFunction.ext fun z ↦ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl hRΩ]
  simp only [TestFunction.coe_ofSupportedInCLM, TestFunction.coe_ofSupportedIn,
    Bundle.Trivialization.chartLocalizationCLM_apply]
  by_cases hz : z ∈ (densityChart I X x).target
  · rw [Bundle.Trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ _ hz,
      Bundle.Trivialization.val_symm_chartTestCLM,
      Bundle.Trivialization.chartTestSection_apply_of_mem _ _ _ _ _
        ((densityChart I X x).map_target hz)]
    have hp := densityChart_source_subset x ((densityChart I X x).map_target hz)
    rw [Bundle.Trivialization.symmL_apply _ hp, Bundle.Trivialization.apply_mk_symm _ hp,
      (densityChart I X x).right_inv hz, TestFunction.postcompCLM_apply, comp_apply,
      TestFunction.coe_monoCLM_of_le le_rfl hR, ContinuousLinearMap.toSpanSingleton_apply]
    simp only [smul_eq_mul, mul_one]
    by_cases hzR : z ∈ (R : Set E)
    · rw [hRψ z hzR, one_mul]
    · rw [hφ0 z hzR, mul_zero]
  · rw [Bundle.Trivialization.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ _ hz,
      hφ0 z fun h ↦ hz (hR h)]

include hψS in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [T2Space Y]
  [T2Space X] in
/-- The points of the chart target read from where `ψ = 1` lie in the domain of the coordinate
expression of `f`. -/
private theorem le_pullbackChartDomain {R : Opens E}
    (hR : (R : Set E) ⊆ (densityChart I X x).target)
    (hRψ : ∀ z ∈ (R : Set E), ψ ((densityChart I X x).symm z) = 1) :
    R ≤ pullbackChartDomain f x := fun z hz ↦ by
  have h := hψS (subset_tsupport _ (by simp [hRψ z hz] : ψ ((densityChart I X x).symm z) ≠ 0))
  exact ⟨hR hz, h.2⟩

/-- **The cut-off chart pullback read in its chart.** Where `ψ = 1`, the reading of the cut-off
chart pullback at `x` in the preferred density chart at `x` is the real part of the chart
pullback. -/
private theorem restrictCLM_densityChartComponent_cutoffChartPullback {R : Opens E}
    (hR : (R : Set E) ⊆ (densityChart I X x).target)
    (hRψ : ∀ z ∈ (R : Set E), ψ ((densityChart I X x).symm z) = 1) :
    (restrictCLM (densityChartComponent (cutoffChartPullback hu hψ hψS) x) : 𝓓'(R, ℂ)) =
      mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM (chartPullback hu x)) := by
  ext φ
  simp only [restrictCLM_apply, densityChartComponent_apply, mapCLM_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
    cutoffChartPullback_apply]
  rw [ofSupportedInCLM_chartLocalizationCLM_chartTestCLM hψ hψS hR hRψ
    (le_pullbackChartDomain hψS hR hRψ) φ]

/-- **Transport of chart readings.** If on an open set `R₁` the reading of a distribution `T` on
`X` in the preferred density chart at `x₁` is the real part of the chart pullback at `x₁`, then
the same holds at `x₂` on every open set `B` sent into `R₁` by the chart transition
`κ = c₁ ∘ c₂⁻¹`: both readings are pulled back along `κ`
(`TauCeti.BundleTest.restrictCLM_densityChartComponent`,
`TauCeti.BundleTest.restrictCLM_chartPullback`). -/
theorem restrictCLM_densityChartComponent_eq_of_restrictCLM_eq
    (T : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ) {x₁ x₂ : X} {R₁ : Opens E}
    (hR₁ : R₁ ≤ pullbackChartDomain f x₁)
    (hT : (restrictCLM (densityChartComponent T x₁) : 𝓓'(R₁, ℂ)) =
      mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM (chartPullback hu x₁)))
    {B : Opens E}
    (hB : (B : Set E) ⊆ ((densityChart I X x₂).symm.trans (densityChart I X x₁)).source)
    (hB₂ : B ≤ pullbackChartDomain f x₂)
    (hBR : MapsTo ((densityChart I X x₂).symm.trans (densityChart I X x₁)) B R₁) :
    (restrictCLM (densityChartComponent T x₂) : 𝓓'(B, ℂ)) =
      mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM (chartPullback hu x₂)) := by
  have he := contDiffOn_densityChart_symm_trans (I := I) x₁ x₂
  have he' := contDiffOn_densityChart_symm_trans_symm (I := I) x₁ x₂
  have hR₁c : R₁ ≤ ⟨(densityChart I X x₁).target, (densityChart I X x₁).open_target⟩ :=
    fun _ hz ↦ (hR₁ hz).1
  have hBc : MapsTo ((densityChart I X x₂).symm.trans (densityChart I X x₁)) B
      (⟨(densityChart I X x₁).target, (densityChart I X x₁).open_target⟩ : Opens E) :=
    fun _ hz ↦ hR₁c (hBR hz)
  have hBΩ : MapsTo ((densityChart I X x₂).symm.trans (densityChart I X x₁)) B
      (pullbackChartDomain f x₁) := fun _ hz ↦ hR₁ (hBR hz)
  have hBf : ∀ z ∈ (B : Set E),
      f ((densityChart I X x₂).symm z) ∈ (densityChart J Y (f x₁)).source := fun z hz ↦ by
    have h := (hBΩ hz).2
    have h₂ : (densityChart I X x₂).symm z ∈ (densityChart I X x₁).source := (hB hz).2
    rwa [mem_preimage, mem_preimage, OpenPartialHomeomorph.coe_trans, comp_apply,
      (densityChart I X x₁).left_inv h₂] at h
  calc (restrictCLM (densityChartComponent T x₂) : 𝓓'(B, ℂ))
      = restrictCLM (compCLMOfOpenPartialHomeomorph _ he he' hB hBc
          (densityChartComponent T x₁) : 𝓓'(B, ℂ)) := by
        rw [restrictCLM_densityChartComponent T x₁ x₂ hB hBc, restrictCLM_self]
    _ = compCLMOfOpenPartialHomeomorph _ he he' hB hBR
          (mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM (chartPullback hu x₁))) := by
        rw [restrictCLM_compCLMOfOpenPartialHomeomorph le_rfl hR₁c, hT]
    _ = mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (compCLMOfOpenPartialHomeomorph _ he he' hB hBR
          (restrictCLM (chartPullback hu x₁))) := by
        ext φ
        simp [compCLMOfOpenPartialHomeomorph_apply]
    _ = mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM
          (compCLMOfOpenPartialHomeomorph _ he he' hB hBΩ (chartPullback hu x₁)) : 𝓓'(B, ℂ)) := by
        rw [restrictCLM_compCLMOfOpenPartialHomeomorph le_rfl hR₁]
    _ = mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM (chartPullback hu x₂)) := by
        rw [restrictCLM_self, restrictCLM_chartPullback hu x₁ x₂ hB hB₂ hBΩ hBf]

/-- **Two cut-off chart pullbacks agree where both cutoffs are `1`.** -/
private theorem cutoffChartPullback_apply_eq {x₁ x₂ : X} {ψ₁ ψ₂ : C^∞⟮I, X; ℝ⟯}
    (hψ₁ : HasCompactSupport ψ₁)
    (hψ₁S : tsupport ψ₁ ⊆ (densityChart I X x₁).source ∩ f ⁻¹' (densityChart J Y (f x₁)).source)
    (hψ₂ : HasCompactSupport ψ₂)
    (hψ₂S : tsupport ψ₂ ⊆ (densityChart I X x₂).source ∩ f ⁻¹' (densityChart J Y (f x₂)).source)
    {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hψW₁ : ∀ y ∈ W₁, ψ₁ y = 1)
    (hψW₂ : ∀ y ∈ W₂, ψ₂ y = 1) {s : BundleTest I ℝ (DensityBundle I X)}
    (hs : closure {y | s y ≠ 0} ⊆ W₁ ∩ W₂) :
    cutoffChartPullback hu hψ₁ hψ₁S s = cutoffChartPullback hu hψ₂ hψ₂S s := by
  set c₁ := densityChart I X x₁
  set c₂ := densityChart I X x₂
  have hW₁c : W₁ ⊆ c₁.source := fun y hy ↦
    (hψ₁S (subset_tsupport _ (by simp [hψW₁ y hy] : ψ₁ y ≠ 0))).1
  -- The open set `B` of the chart target at `x₂` read from `W₁ ∩ W₂`.
  let B : Opens E := ⟨c₂.target ∩ c₂.symm ⁻¹' (W₁ ∩ W₂), c₂.isOpen_inter_preimage_symm
    (hW₁.inter hW₂)⟩
  let R₁ : Opens E := ⟨c₁.target ∩ c₁.symm ⁻¹' W₁, c₁.isOpen_inter_preimage_symm hW₁⟩
  have hR₁ψ : ∀ z ∈ (R₁ : Set E), ψ₁ (c₁.symm z) = 1 := fun z hz ↦ hψW₁ _ hz.2
  have hBψ : ∀ z ∈ (B : Set E), ψ₂ (c₂.symm z) = 1 := fun z hz ↦ hψW₂ _ hz.2.2
  have hB : (B : Set E) ⊆ (c₂.symm.trans c₁).source := fun z hz ↦ ⟨hz.1, hW₁c hz.2.1⟩
  have hBR : MapsTo (c₂.symm.trans c₁) B R₁ := fun z hz ↦ by
    refine ⟨c₁.map_source (hW₁c hz.2.1), ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.coe_trans, comp_apply, c₁.left_inv (hW₁c hz.2.1)]
    exact hz.2.1
  -- Both readings at `x₂` are the real part of the chart pullback at `x₂` on `B`.
  have h₁ := restrictCLM_densityChartComponent_eq_of_restrictCLM_eq hu
    (cutoffChartPullback hu hψ₁ hψ₁S) (le_pullbackChartDomain hψ₁S (R := R₁) (fun _ hz ↦ hz.1) hR₁ψ)
    (restrictCLM_densityChartComponent_cutoffChartPullback hu hψ₁ hψ₁S (fun _ hz ↦ hz.1) hR₁ψ)
    hB (le_pullbackChartDomain hψ₂S (R := B) (fun _ hz ↦ hz.1) hBψ) hBR
  have h₂ := restrictCLM_densityChartComponent_cutoffChartPullback hu hψ₂ hψ₂S
    (R := B) (fun _ hz ↦ hz.1) hBψ
  -- So their difference vanishes on `W₁ ∩ W₂`, read in the chart at `x₂`.
  have hvan : BundleTest.IsVanishingOn
      ⇑(cutoffChartPullback hu hψ₁ hψ₁S - cutoffChartPullback hu hψ₂ hψ₂S)
      (c₂.source ∩ c₂ ⁻¹' B) := by
    refine Bundle.Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM
      (trivializationAt ℝ (DensityBundle I X) x₂) (contMDiffOn_densityChart x₂)
      (densityChart_source_subset x₂) (contMDiffOn_densityChart_symm x₂) B.isOpen
      fun φ hφ ↦ ?_
    have hBc₂ : B ≤ ⟨c₂.target, c₂.open_target⟩ := fun _ hz ↦ hz.1
    obtain ⟨φ', rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset hBc₂ hφ
    have h := congrArg (fun T : 𝓓'(B, ℂ) ↦ (T φ').re) (h₁.trans h₂.symm)
    simp only [restrictCLM_apply, densityChartComponent_apply, Complex.ofReal_re] at h
    ext
    rw [Bundle.Trivialization.chartDistributionCLM_apply_apply, _root_.zero_apply,
      _root_.sub_apply]
    exact sub_eq_zero.2 h
  refine sub_eq_zero.1 (BundleTest.isVanishingOn_iff.1 hvan s fun y hy ↦ ?_)
  have hy' := hs hy
  exact ⟨(hψ₂S (subset_tsupport _ (by simp [hψW₂ y hy'.2] : ψ₂ y ≠ 0))).1,
    c₂.map_source (hψ₂S (subset_tsupport _ (by simp [hψW₂ y hy'.2] : ψ₂ y ≠ 0))).1,
    by rw [mem_preimage, c₂.left_inv (hψ₂S (subset_tsupport _
      (by simp [hψW₂ y hy'.2] : ψ₂ y ≠ 0))).1]; exact hy'⟩

end LocalPiece

/-! ### The pullback -/

section Glue

variable [T2Space X]

variable (f) in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [T2Space Y] in
/-- Every point `x` has a compactly supported smooth cutoff supported where the coordinate
expression of `f` at `x` is defined, and equal to `1` on an open neighbourhood of `x`. -/
theorem exists_cutoff_pullbackChartDomain (x : X) :
    ∃ ψ : C^∞⟮I, X; ℝ⟯, HasCompactSupport ψ ∧
      tsupport ψ ⊆ (densityChart I X x).source ∩ f ⁻¹' (densityChart J Y (f x)).source ∧
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, ψ y = 1 := by
  have hS : IsOpen ((densityChart I X x).source ∩ f ⁻¹' (densityChart J Y (f x)).source) :=
    (densityChart I X x).open_source.inter
      ((densityChart J Y (f x)).open_source.preimage f.contMDiff.continuous)
  obtain ⟨σ, hσ, h1, hσc, hσS, -⟩ := isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
    I hS (singleton_subset_iff.2 ⟨mem_densityChart_source x, mem_densityChart_source (f x)⟩)
  rw [nhdsSet_singleton] at h1
  obtain ⟨W, hW1, hWo, hxW⟩ := eventually_nhds_iff.1 h1
  exact ⟨⟨σ, hσ⟩, hσc, hσS, W, hWo, hxW, hW1⟩

variable (f) in
/-- The open sets of the cutoffs chosen by `exists_cutoff_pullbackChartDomain`, which cover `X`. -/
private def cutoffOpens (x : X) : Opens X :=
  ⟨(exists_cutoff_pullbackChartDomain f x).choose_spec.2.2.choose,
    (exists_cutoff_pullbackChartDomain f x).choose_spec.2.2.choose_spec.1⟩

variable (f) in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [T2Space Y] in
private theorem iSup_cutoffOpens : ⨆ x, cutoffOpens f x = ⊤ :=
  eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2
    ⟨x, (exists_cutoff_pullbackChartDomain f x).choose_spec.2.2.choose_spec.2.1⟩

/-- The cut-off chart pullback for the cutoff chosen at `x`. -/
private def localPiece (x : X) : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ :=
  cutoffChartPullback hu (exists_cutoff_pullbackChartDomain f x).choose_spec.1
    (exists_cutoff_pullbackChartDomain f x).choose_spec.2.1

private theorem localPiece_apply_eq (x₁ x₂ : X) (s : BundleTest I ℝ (DensityBundle I X))
    (hs : closure {y | s y ≠ 0} ⊆ cutoffOpens f x₁ ∩ cutoffOpens f x₂) :
    localPiece hu x₁ s = localPiece hu x₂ s :=
  cutoffChartPullback_apply_eq hu _ _ _ _
    (exists_cutoff_pullbackChartDomain f x₁).choose_spec.2.2.choose_spec.1
    (exists_cutoff_pullbackChartDomain f x₂).choose_spec.2.2.choose_spec.1
    (exists_cutoff_pullbackChartDomain f x₁).choose_spec.2.2.choose_spec.2.2
    (exists_cutoff_pullbackChartDomain f x₂).choose_spec.2.2.choose_spec.2.2 hs

/-- **The pullback of a distribution along a smooth map** (Hörmander I, Theorem 8.2.4, on
manifolds). Let `u` be a distribution on `Y`, a continuous linear functional on the density tests
of `Y`, whose wave front set does not meet the normal set of `f`: no covector `(f x, η)` of
`WF(u)` satisfies `η ∘ D f(x) = 0`. Then `f^* u` is the distribution on `X` read, in the
preferred density charts `c` at `x` and `c'` at `f x`, as the pullback of the reading of `u` along
the coordinate expression `c' ∘ f ∘ c⁻¹` of `f`
(`TauCeti.BundleTest.restrictCLM_densityChartComponent_pullback`). These chart pullbacks agree
on overlaps (`TauCeti.BundleTest.restrictCLM_chartPullback`) and are glued
(`TauCeti.BundleTest.glue`). -/
def pullback (f : C^∞⟮I, X; J, Y⟯) (u : BundleTest J ℝ (DensityBundle J Y) →L_c[ℝ] ℝ)
    (hu : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ), TotalSpace.mk (f x) η ∈ waveFrontSet J u →
      η ∘L mfderiv I J f x ≠ 0) : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ :=
  glue (U := cutoffOpens f) (T := localPiece hu) (iSup_cutoffOpens f) (localPiece_apply_eq hu)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [T2Space Y] in
/-- Functionals agreeing on the density tests supported in an open set `W` have the same readings
in the preferred density chart at `x` over `W`. -/
private theorem restrictCLM_densityChartComponent_congr
    {T T' : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ} {W : Set X} (hW : IsOpen W)
    (h : ∀ s : BundleTest I ℝ (DensityBundle I X), closure {y | s y ≠ 0} ⊆ W → T s = T' s)
    (x : X) :
    (restrictCLM (densityChartComponent T x) :
        𝓓'(⟨(densityChart I X x).target ∩ (densityChart I X x).symm ⁻¹' W,
          (densityChart I X x).isOpen_inter_preimage_symm hW⟩, ℂ)) =
      restrictCLM (densityChartComponent T' x) := by
  have hvan : BundleTest.IsVanishingOn ⇑(T - T') W := BundleTest.isVanishingOn_iff.2 fun s hs ↦ by
    rw [_root_.sub_apply, h s hs, sub_self]
  have h' := (trivializationAt ℝ (DensityBundle I X) x).isVanishingOn_chartComponent
    (densityChart I X x) (contMDiffOn_densityChart x) (densityChart_source_subset x) hvan 1
  have hle : (⟨(densityChart I X x).target ∩ (densityChart I X x).symm ⁻¹' W,
      (densityChart I X x).isOpen_inter_preimage_symm hW⟩ : Opens E) ≤
      ⟨(densityChart I X x).target, (densityChart I X x).open_target⟩ := fun _ hz ↦ hz.1
  ext φ
  have hφ := h' (TestFunction.monoCLM ℝ φ) (by
    rw [TestFunction.coe_monoCLM_of_le le_rfl hle]
    exact φ.tsupport_subset)
  rw [Bundle.Trivialization.chartComponent_sub, _root_.sub_apply, sub_eq_zero] at hφ
  simpa only [restrictCLM_apply, densityChartComponent_def] using hφ

/-- The reading of the pullback in a preferred density chart is the real part of the chart
pullback. -/
private theorem restrictCLM_densityChartComponent_pullback_eq_mapCLM (x : X) :
    (restrictCLM (densityChartComponent (pullback f u hu) x) :
        𝓓'(pullbackChartDomain f x, ℂ)) =
      mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (chartPullback hu x) := by
  set Δ := (restrictCLM (densityChartComponent (pullback f u hu) x) :
    𝓓'(pullbackChartDomain f x, ℂ)) - mapCLM (Complex.ofRealCLM ∘L Complex.reCLM)
      (chartPullback hu x)
  suffices hΔ : (Δ : 𝓓(pullbackChartDomain f x, ℝ) →+ ℂ) = 0 by
    ext φ
    exact sub_eq_zero.1 (DFunLike.congr_fun hΔ φ)
  refine AddMonoidHom.eq_zero_of_locally_vanishing _ fun z hz ↦ ?_
  set c := densityChart I X x
  -- The cutoff chosen at `x' = c⁻¹ z` is `1` on the open set `W'`.
  set x' := c.symm z
  have hspec := (exists_cutoff_pullbackChartDomain f x').choose_spec
  set W' := (cutoffOpens f x' : Set X)
  have hW' : IsOpen W' := (cutoffOpens f x').isOpen
  have hψW' : ∀ y ∈ W', (exists_cutoff_pullbackChartDomain f x').choose y = 1 :=
    hspec.2.2.choose_spec.2.2
  have hW'c : W' ⊆ (densityChart I X x').source := fun y hy ↦
    (hspec.2.1 (subset_tsupport _
      (Function.mem_support.2 (by rw [hψW' y hy]; exact one_ne_zero)))).1
  -- The reading of the pullback at `x'` over `W'` is that of the local piece at `x'`.
  let R' : Opens E := ⟨(densityChart I X x').target ∩ (densityChart I X x').symm ⁻¹' W',
    (densityChart I X x').isOpen_inter_preimage_symm hW'⟩
  have hR'ψ : ∀ w ∈ (R' : Set E),
      (exists_cutoff_pullbackChartDomain f x').choose ((densityChart I X x').symm w) = 1 :=
    fun w hw ↦ hψW' _ hw.2
  have hR' : R' ≤ pullbackChartDomain f x' :=
    le_pullbackChartDomain hspec.2.1 (R := R') (fun _ hw ↦ hw.1) hR'ψ
  have hT : (restrictCLM (densityChartComponent (pullback f u hu) x') : 𝓓'(R', ℂ)) =
      mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) (restrictCLM (chartPullback hu x')) := by
    rw [restrictCLM_densityChartComponent_congr (T := pullback f u hu) (T' := localPiece hu x') hW'
      (fun s hs ↦ glue_apply_of_tsupport_subset _ _ x' hs) x']
    exact restrictCLM_densityChartComponent_cutoffChartPullback hu hspec.1 hspec.2.1
      (fun _ hw ↦ hw.1) hR'ψ
  -- Near `z`, transport this reading to the chart at `x`.
  let B : Opens E := ⟨c.target ∩ c.symm ⁻¹' W', c.isOpen_inter_preimage_symm hW'⟩ ⊓
    pullbackChartDomain f x
  have hzB : z ∈ B := ⟨⟨hz.1, hspec.2.2.choose_spec.2.1⟩, hz⟩
  have hB : (B : Set E) ⊆ (c.symm.trans (densityChart I X x')).source :=
    fun w hw ↦ ⟨hw.1.1, hW'c hw.1.2⟩
  have hBR : MapsTo (c.symm.trans (densityChart I X x')) B R' := fun w hw ↦ by
    refine ⟨(densityChart I X x').map_source (hW'c hw.1.2), ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.coe_trans, comp_apply,
      (densityChart I X x').left_inv (hW'c hw.1.2)]
    exact hw.1.2
  have key := restrictCLM_densityChartComponent_eq_of_restrictCLM_eq hu (pullback f u hu) hR' hT
    hB inf_le_right hBR
  refine ⟨B, B.isOpen, hzB, fun φ hφ ↦ ?_⟩
  obtain ⟨φ', rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset
    (inf_le_right : B ≤ pullbackChartDomain f x) hφ
  have hΩc : pullbackChartDomain f x ≤ ⟨c.target, c.open_target⟩ := fun _ hw ↦ hw.1
  rw [AddMonoidHom.coe_ofClass, ← restrictCLM_apply Δ φ', map_sub,
    restrictCLM_restrictCLM inf_le_right hΩc,
    ← mapCLM_restrictCLM, key, sub_self]
  rfl

/-- **The pullback read in charts.** In the preferred density charts `c` at `x` and `c'` at `f x`,
on the open set where the coordinate expression `c' ∘ f ∘ c⁻¹` is defined, the reading of the
pullback `f^* u` is the pullback of the reading of `u` along `c' ∘ f ∘ c⁻¹`
(`Distribution.pullback`). -/
theorem restrictCLM_densityChartComponent_pullback (x : X) :
    (restrictCLM (densityChartComponent (pullback f u hu) x) :
        𝓓'(pullbackChartDomain f x, ℂ)) = chartPullback hu x := by
  rw [restrictCLM_densityChartComponent_pullback_eq_mapCLM,
    mapCLM_ofRealCLM_comp_reCLM_chartPullback]

/-- **Uniqueness of the pullback.** A distribution on `X` is the pullback `f^* u` exactly when,
in the preferred density charts at every point `x` and at `f x`, its reading is the pullback of
the reading of `u` along the coordinate expression of `f`. -/
theorem eq_pullback_iff {T : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ} :
    T = pullback f u hu ↔ ∀ x, (restrictCLM (densityChartComponent T x) :
      𝓓'(pullbackChartDomain f x, ℂ)) = chartPullback hu x := by
  refine ⟨fun h x ↦ h ▸ restrictCLM_densityChartComponent_pullback hu x, fun h ↦ ?_⟩
  -- The difference has vanishing readings, so it vanishes near every point.
  refine sub_eq_zero.1 (BundleTest.eq_of_forall_tsupport_subset (U := fun x ↦
    ⟨(densityChart I X x).source ∩ densityChart I X x ⁻¹' pullbackChartDomain f x,
      (densityChart I X x).isOpen_inter_preimage (pullbackChartDomain f x).isOpen⟩)
    (eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, mem_densityChart_source x,
      (densityChart I X x).map_source (mem_densityChart_source x), ?_⟩)
    (S' := (0 : BundleTest I ℝ (DensityBundle I X) →L_c[ℝ] ℝ)) fun x s hs ↦ ?_)
  · rw [mem_preimage, (densityChart I X x).left_inv (mem_densityChart_source x)]
    exact mem_densityChart_source (f x)
  · refine BundleTest.isVanishingOn_iff.1
      (Bundle.Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM
        (trivializationAt ℝ (DensityBundle I X) x) (contMDiffOn_densityChart x)
        (densityChart_source_subset x) (contMDiffOn_densityChart_symm x)
        (pullbackChartDomain f x).isOpen fun φ hφ ↦ ?_) s hs
    have hΩc : pullbackChartDomain f x ≤ ⟨(densityChart I X x).target,
        (densityChart I X x).open_target⟩ := fun _ hz ↦ hz.1
    obtain ⟨φ', rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset hΩc hφ
    have h' := congrArg (fun S : 𝓓'(pullbackChartDomain f x, ℂ) ↦ (S φ').re)
      ((h x).trans (restrictCLM_densityChartComponent_pullback hu x).symm)
    simp only [restrictCLM_apply, densityChartComponent_apply, Complex.ofReal_re] at h'
    ext
    rw [Bundle.Trivialization.chartDistributionCLM_apply_apply, _root_.zero_apply,
      _root_.sub_apply]
    exact sub_eq_zero.2 h'

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4, on manifolds).
If `ξ ≠ 0` and `u` is microlocally smooth at `(f x, η)` for every covector `η` at `f x` with
`η ∘ D f(x) = ξ`, then `f^* u` is microlocally smooth at `(x, ξ)`. -/
theorem isMicrolocallySmoothAt_pullback {x : X} {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : ∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ξ →
      IsMicrolocallySmoothAt u (f x) η) :
    IsMicrolocallySmoothAt (pullback f u hu) x ξ := by
  set c := densityChart I X x
  set c' := densityChart J Y (f x)
  have hx := mem_densityChart_source (I := I) x
  have hfx := mem_densityChart_source (I := J) (f x)
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_densityChart x
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := contMDiffOn_densityChart_symm x
  have hc' : ContMDiffOn J 𝓘(ℝ, E') ∞ c' c'.source := contMDiffOn_densityChart (f x)
  have hc's : ContMDiffOn 𝓘(ℝ, E') J ∞ c'.symm c'.target := contMDiffOn_densityChart_symm (f x)
  have hc'x := mdifferentiableAt_densityChart (I := J) hfx
  have hc'sx := mdifferentiableAt_densityChart_symm (I := J) (c'.map_source hfx)
  have hcsx := mdifferentiableAt_densityChart_symm (I := I) (c.map_source hx)
  have hxΩ : c x ∈ pullbackChartDomain f x := by
    refine ⟨c.map_source hx, ?_⟩
    rw [mem_preimage, mem_preimage, c.left_inv hx]
    exact hfx
  rw [isMicrolocallySmoothAt_iff (pullback f u hu) hc hcs (densityChart_source_subset x) hx]
  intro v
  -- The component along `v` is `v` times the reading in the preferred density chart.
  rw [Bundle.Trivialization.chartComponent_eq_sum _ _ _ _ (Module.Basis.singleton Unit ℝ)]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Module.Basis.singleton_apply,
    Finset.sum_singleton]
  refine Distribution.IsMicrolocallySmoothAt.smul ?_ _
  rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff (Ω' := pullbackChartDomain f x)
    (fun _ hz ↦ hz.1) hxΩ]
  rw [← densityChartComponent_def, restrictCLM_densityChartComponent_pullback]
  refine Distribution.isMicrolocallySmoothAt_pullback _ _ _ hxΩ
    (fun h0 ↦ hξ ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hc hcs
      hx).1 h0)) fun η hη ↦ ?_
  -- The covector `ζ` at `f x` read as `η` in the chart `c'` pulls back to `ξ`.
  set ζ : TangentSpace J (f x) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ E' η : E' →L[ℝ] ℝ) ∘L mfderiv J 𝓘(ℝ, E') c' (f x)
  have hζ := toDual_symm_comp_mfderiv_densityChart_symm (I := J) hfx η
  have key := OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hx hfx hcsx
    (f.contMDiff.mdifferentiableAt (by simp)) hc'x hc'sx ζ
  rw [hζ] at key
  have hAD : (ζ ∘L mfderiv I J f x) ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x) =
      ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x) :=
    (InnerProductSpace.toDual ℝ E).symm.injective (key.symm.trans hη)
  have hcx := mdifferentiableAt_densityChart (I := I) hx
  -- `D c⁻¹ (c x)` is onto, so `ζ ∘ D f(x) = ξ`.
  have hζξ : ζ ∘L mfderiv I J f x = ξ := by
    ext w
    rw [← c.mfderiv_symm_apply_mfderiv_apply hx hcx hcsx w]
    -- Both sides are evaluated through `TangentSpace I x = E`.
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (mfderiv I 𝓘(ℝ, E) c x w)) hAD
  -- So `u` is microlocally smooth at `(f x, ζ)`, which is `(c' (f x), η)` read in `c'`.
  have h1 := ((isMicrolocallySmoothAt_iff u hc' hc's (densityChart_source_subset (f x)) hfx
    ζ).1 (h ζ hζξ)) 1
  rw [hζ] at h1
  have hΦ : pullbackChartMap f x (c x) = c' (f x) := by
    rw [pullbackChartMap, comp_apply, comp_apply, (densityChart I X x).left_inv hx]
  rw [hΦ, densityChartComponent_def]
  exact h1

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4, on manifolds). Every
covector `(x, ξ)` of the wave front set of `f^* u` is the pullback `ξ = η ∘ D f(x)` of a covector
`(f x, η)` of the wave front set of `u`. -/
theorem waveFrontSet_pullback_subset :
    waveFrontSet I (pullback f u hu) ⊆ {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
      TotalSpace.mk (f p.proj) η ∈ waveFrontSet J u ∧ η ∘L mfderiv I J f p.proj = p.snd} := by
  intro p hp
  obtain ⟨hξ, hns⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (isMicrolocallySmoothAt_pullback hu hξ fun η hη ↦ ?_)
  by_contra hη'
  refine hcon ⟨η, mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hξ ?_, hη'⟩, hη⟩
  have h0' : η = 0 := h0
  rw [← hη, h0', ContinuousLinearMap.zero_comp]

end Glue

end ChartPullback

end BundleTest

end TauCeti
