/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.ChartPreimage
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexValued
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Pulling scalar distributions back along smooth maps of manifolds

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `T` be a scalar distribution on `Y` with values in `ℝ` or in `ℂ`, or
more generally in a field `𝕜` between them
(`TauCeti.BundleDistribution J Y ℝ (Bundle.Trivial Y ℝ) 𝕜`). The *normal set* of `f` consists of the
covectors `(f x, η)` with `η ≠ 0` and `η ∘ D f(x) = 0`. If no covector of the wave front set of `T`
(`TauCeti.BundleTest.waveFrontSet`) lies in the normal set of `f`, then `T` has a pullback
`f^* T`, a scalar distribution on `X` (`TauCeti.BundleDistribution.pullback`). This is Hörmander's
pullback on a manifold (Hörmander I, Theorem 8.2.4 and the discussion after it). It extends the
composition of continuous functions with `f` (`TauCeti.BundleDistribution.pullback_ofSection`).
When `f` is a submersion its normal set is empty, so every scalar distribution has a pullback
(`TauCeti.BundleTest.comp_mfderiv_ne_zero_of_surjective`). The wave front set of `f^* T`
lies in the pullback of that of `T` (`ContMDiffMap.covectorPullback`,
`TauCeti.BundleDistribution.waveFrontSet_pullback_subset`):

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

The pullback is functorial. Along the identity it is the identity
(`TauCeti.BundleDistribution.pullback_id`), and for smooth maps `f : X → Y` and `g : Y → Z`,

`(g ∘ f)^* T = f^* (g^* T)`

whenever `g^* T` and `(g ∘ f)^* T` are defined (`TauCeti.BundleDistribution.pullback_comp`,
Hörmander I, Theorem 8.2.4). Then `f^* (g^* T)` is defined as well: pulling covectors back is
functorial, `(g ∘ f)^* Γ = f^* (g^* Γ)` (`ContMDiffMap.covectorPullback_comp`), so a covector of
`g^* WF(T)` in the normal set of `f` would come from a covector of `WF(T)` in the normal set of
`g ∘ f` (`ContMDiffMap.comp_mfderiv_ne_zero_of_comp`). If `f` is a submersion, the
composition law holds for every `T` for which `g^* T` is defined
(`TauCeti.BundleDistribution.pullback_comp_of_surjective`).

The pullback commutes with multiplication by smooth functions `g` on `Y`,
`f^* (g T) = (g ∘ f) f^* T` (`TauCeti.BundleDistribution.pullback_smulLeftDualCLM`), as the
Euclidean pullback does (`Distribution.pullback_smulLeftCLMOfContDiffOn`) and the readings of
`g T` are those of `T` multiplied by `g` read in the chart
(`TauCeti.BundleDistribution.chartReading_smulLeftDualCLM`).

## The construction

Scalar distributions are compatible families of chart distributions: the reading of a scalar
distribution in the preferred chart `c_x` at a point `x` (`TauCeti.BundleDistribution.chartReading`)
transforms like a function under changes of charts, and compatible families of chart distributions
glue (`TauCeti.BundleDistribution.ofChartReadings`). The pullback is defined chart by chart: its
reading at `x` is, on the open set `f.chartPreimage c_x c_(f x)` where the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` is defined, the Euclidean pullback `κ_x^* T_(f x)`
(`Distribution.pullback`) of the reading of `T` at `f x`
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`).

Three facts make this a compatible family of distributions with values in `𝕜`.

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
* The scalar distributions have values in a field `𝕜` between `ℝ` and `ℂ`. For `𝕜 = ℝ` the readings
  are real, and so are their pullbacks, since the Euclidean pullback commutes with complex
  conjugation (`Distribution.pullback_mapCLM_conj`); for `𝕜 = ℂ` there is nothing to check.

The readings pair test functions with the preferred frames of the density lines, which read
densities in the Haar measure `μ_E` of the basis `Module.finBasis ℝ E`
(`TauCeti.BundleDistribution.chartReading_ofSection`), while `Distribution.pullback` is normalized
for the volume of the inner product spaces. With `μ_E = c_E • volume`, the reading of `f^* T` at
`x` is therefore `c_E / c_{E'}` times `κ_x^* T_(f x)`; this is the normalization for which the
pullback of the distribution of a function `g` is the distribution of `g ∘ f`.

## Main declarations

* `ContMDiffMap.covectorPullback`: the pullback `{(x, η ∘ D f(x)) | (f x, η) ∈ Γ}` of a set `Γ`
  of covectors, with `ContMDiffMap.covectorPullback_id` and `ContMDiffMap.covectorPullback_comp`:
  it is functorial, by the chain rule `ContMDiffMap.mfderiv_comp`.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_iff_chartReading`,
  `TauCeti.BundleTest.IsMicrolocallySmoothAt.chartReading`: microlocal smoothness of a scalar
  distribution is microlocal smoothness of its chart readings.
* `TauCeti.BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading`: a covector of the
  wave front set of a chart reading is read from a covector of the wave front set.
* `TauCeti.BundleDistribution.chartCone`: the reading `Γ_α` of a set `Γ` of covectors in the
  preferred chart at `α`, the image of `Γ` under the reading of covectors
  `TauCeti.BundleDistribution.chartReadingCovector`, with
  `TauCeti.BundleDistribution.waveFrontSet_chartReading_subset_chartCone`: the wave front set of
  the reading of `T` lies in the reading of the wave front set of `T`.
* `TauCeti.BundleDistribution.readCovector`: the reading of a single covector in the preferred
  chart, with `TauCeti.BundleDistribution.readCovector_injective` and
  `TauCeti.BundleDistribution.eq_zero_or_mem_chartCone_iff`: it is injective over the chart
  domain, and the readings of the covectors of `Γ` are exactly the vectors of `Γ_α`.
* `TauCeti.BundleDistribution.chartCone_preimage_openInclusion`: the part over an open subset of a
  set of covectors, read in its preferred charts.
* `TauCeti.BundleDistribution.adjoint_fderiv_readCovector` and
  `TauCeti.BundleDistribution.adjoint_fderiv_readCovector_eq_zero_iff` express pullback and
  vanishing of a covector in charts for a map continuous at the point.
* `TauCeti.BundleDistribution.covectorPullback_chartCone_subset_chartCone_covectorPullback`
  compares Euclidean and manifold pullbacks of covector sets in charts.
* `TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_of_mem_chartCone`,
  `TauCeti.BundleDistribution.adjoint_fderiv_apply_ne_zero_chartReading`: nonvanishing of
  covector pullbacks in the preferred charts, in particular for wave front covectors.
* `TauCeti.BundleTest.comp_mfderiv_ne_zero_of_surjective`: submersions satisfy the wave front
  hypothesis for every continuous linear functional on bundle tests.
* `TauCeti.BundleDistribution.pullback`: the pullback `f^* T`.
* `TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`,
  `TauCeti.BundleDistribution.eq_pullback_iff`: `f^* T` is the scalar distribution whose readings
  are the Euclidean pullbacks of the readings of `T` along the coordinate expressions of `f`, up to
  the ratio of the Haar constants of the models.
* `TauCeti.BundleDistribution.exists_restrictCLM_chartReading_pullback` gives this formula near
  each point in the target of any preferred chart.
* `TauCeti.BundleDistribution.pullback_chartReading_eq_pullback_chartReading`: the Euclidean
  pullbacks of the readings of `T` along `f` do not depend on the chart of `Y`.
* `TauCeti.BundleDistribution.pullback_ofSection`: the pullback of the distribution of a
  continuous function `g` is the distribution of `g ∘ f`.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_pullback`,
  `TauCeti.BundleDistribution.waveFrontSet_pullback_subset`: the wave front set of `f^* T` lies in
  the pullback `{(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}` of that of `T`.
* `ContMDiffMap.comp_mfderiv_ne_zero_of_comp`: if every covector in `Γ` over `g (f x)` pulls
  back nontrivially along `g ∘ f` at `x`, every covector in `g^* Γ` over `f x` pulls back
  nontrivially along `f` at `x`. Applied to `WF(T)`, this gives the wave front hypothesis
  for pulling back `g^* T` along `f` (`ContMDiffMap.comp_mfderiv_ne_zero_of_comp_pullback`).
* `TauCeti.BundleDistribution.pullback_id`, `TauCeti.BundleDistribution.pullback_comp`: the
  pullback along the identity is the identity, and `(g ∘ f)^* T = f^* (g^* T)` whenever the left
  side and `g^* T` are defined.
* `TauCeti.BundleDistribution.pullback_smulLeftDualCLM`: `f^* (g T) = (g ∘ f) f^* T` for a smooth
  function `g` on `Y`.
* `TauCeti.BundleDistribution.pullback_sum`: the pullback of a finite sum is the sum of the
  pullbacks.
* `TauCeti.BundleDistribution.pullback_algebraMap_postcomp`,
  `TauCeti.BundleDistribution.pullback_conj_postcomp`: the pullback does not depend on the field of
  values, and commutes with complex conjugation.
* `TauCeti.BundleDistribution.pullback_congr`: pullbacks of equal scalar distributions are equal,
  whatever the proofs of the wave front condition.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 and §8.2 after it (the pullback on a manifold), and §6.3
  (distributions on manifolds as compatible families of chart distributions).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

-- In this section, keep the restricted charts and their inverses visible to `simp`.
-- The pullback formulas use `left_inv` on their sources before changing coordinates.
attribute [-simp] TauCeti.coe_baseSetChart TauCeti.coe_baseSetChart_symm

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
  MeasureTheory
open scoped Manifold ContDiff Distributions Topology InnerProduct CompactConvergenceCLM

namespace TauCeti.BundleDistribution

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯} in
private theorem extChartAt_mem_chartPreimage (x : X) :
    extChartAt I x x ∈ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) := by
  have hx : scalarDensityChart I x x ∈
      f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) :=
    f.map_mem_chartPreimage (mem_baseSetChart_source _ x) (mem_baseSetChart_source _ (f x))
  rwa [coe_baseSetChart] at hx

end TauCeti.BundleDistribution

/-! ### Microlocal smoothness in charts -/

section ScalarDistributions

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

namespace TauCeti.BundleDistribution

/-- **Microlocal smoothness of a scalar distribution, read in a preferred chart.** For `y` in the
source of the preferred chart `c_α` at `α`, the scalar distribution `T` is microlocally smooth at a
covector `ξ` at `y` exactly when its reading in `c_α` is microlocally smooth at `c_α y` in the
direction of `ξ` read in the chart. -/
theorem isMicrolocallySmoothAt_iff_chartReading (T : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜)
    (α : Y) {y : Y} (hy : y ∈ (scalarDensityChart J α).source) (ξ : TangentSpace J y →L[ℝ] ℝ) :
    BundleTest.IsMicrolocallySmoothAt T y ξ ↔
      (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart J α y)
        ((toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
          (scalarDensityChart J α y))) := by
  rw [BundleTest.isMicrolocallySmoothAt_iff T (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) (baseSetChart_source_subset _ α) hy ξ]
  -- The component along `v` is `v 1` times the reading, the component along `1`.
  refine ⟨fun h ↦ by simpa [chartComponent_eq_smul_chartReading] using h (.id ℝ ℝ),
    fun h v ↦ ?_⟩
  rw [chartComponent_eq_smul_chartReading]
  exact h.smul _

end TauCeti.BundleDistribution

namespace TauCeti.BundleTest

/-- **Chart readings inherit microlocal smoothness.** If a scalar distribution `T` is
microlocally smooth at a covector `ξ` at a point `y` of the preferred chart `c_α` at `α`, then its
reading in `c_α` is microlocally smooth at `c_α y` in the direction of `ξ` read in `c_α`. -/
theorem IsMicrolocallySmoothAt.chartReading {T : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜}
    {α y : Y} (hy : y ∈ (scalarDensityChart J α).source) {ξ : TangentSpace J y →L[ℝ] ℝ}
    (h : IsMicrolocallySmoothAt T y ξ) :
    (T.chartReading α).IsMicrolocallySmoothAt (scalarDensityChart J α y)
      ((toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
        (scalarDensityChart J α y))) :=
  (BundleDistribution.isMicrolocallySmoothAt_iff_chartReading T α hy ξ).1 h

/-- **Covectors of the wave front set of a reading.** If `(c_α y, η)` lies in the wave front set of
the reading of a scalar distribution `T` in the preferred chart `c_α`, then the covector
`⟪η, ·⟫ ∘ D c_α(y)` at `y`, which the chart reads as `η`, lies in the wave front set of `T`. -/
theorem mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading
    {T : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜} {α y : Y}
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

variable {T : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜}

section ChartReadings

/-! ### Covectors read in a chart -/

section ChartCone

omit [T2Space X] [T2Space Y]

variable (J) in
/-- The reading `ξ ∘ D(c_α⁻¹)(c_α y)` of a covector `ξ` at `y` in the preferred chart `c_α`,
identified with a vector of `E'` through the inner product, as in
`TauCeti.BundleDistribution.chartCone`. -/
def readCovector (α y : Y) (ξ : TangentSpace J y →L[ℝ] ℝ) : E' :=
  (toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J α).symm
    (scalarDensityChart J α y))

/-- The defining formula of `TauCeti.BundleDistribution.readCovector`. -/
theorem readCovector_def (α y : Y) (ξ : TangentSpace J y →L[ℝ] ℝ) :
    readCovector J α y ξ = (toDual ℝ E').symm (ξ ∘L mfderiv 𝓘(ℝ, E') J
      (scalarDensityChart J α).symm (scalarDensityChart J α y)) := by
  rw [readCovector]

/-- Reading covectors in a chart is additive. -/
@[simp]
theorem readCovector_add (α y : Y) (ξ η : TangentSpace J y →L[ℝ] ℝ) :
    readCovector J α y (ξ + η) = readCovector J α y ξ + readCovector J α y η := by
  simp only [readCovector_def, ← map_add]
  -- `add_comp` does not apply, since `D(c_α⁻¹)(c_α y)` takes values in the tangent space at
  -- `c_α⁻¹ (c_α y)` rather than at `y`.
  exact congrArg _ (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Reading covectors in a chart commutes with negation. -/
@[simp]
theorem readCovector_neg (α y : Y) (ξ : TangentSpace J y →L[ℝ] ℝ) :
    readCovector J α y (-ξ) = -readCovector J α y ξ :=
  (AddMonoidHom.mk' (readCovector J α y) (readCovector_add α y)).map_neg ξ

/-- Reading covectors in a chart commutes with scalar multiplication. -/
@[simp]
theorem readCovector_smul (α y : Y) (t : ℝ) (ξ : TangentSpace J y →L[ℝ] ℝ) :
    readCovector J α y (t • ξ) = t • readCovector J α y ξ := by
  simp only [readCovector_def]
  exact (congrArg (toDual ℝ E').symm (ContinuousLinearMap.smul_comp _ _ _)).trans (map_smul _ _ _)

/-- At a point of the chart domain, the reading of a covector vanishes only for the zero
covector. -/
@[simp]
theorem readCovector_eq_zero_iff {α y : Y} (hy : y ∈ (scalarDensityChart J α).source)
    {ξ : TangentSpace J y →L[ℝ] ℝ} : readCovector J α y ξ = 0 ↔ ξ = 0 :=
  (scalarDensityChart J α).toDual_symm_comp_mfderiv_symm_eq_zero_iff
    (contMDiffOn_baseSetChart (I := J) _ α) (contMDiffOn_baseSetChart_symm _ α) hy

/-- At a point of the chart domain, reading covectors in the chart is injective. -/
theorem readCovector_injective {α y : Y} (hy : y ∈ (scalarDensityChart J α).source) :
    Injective (readCovector J α y) :=
  (injective_iff_map_eq_zero (AddMonoidHom.mk' (readCovector J α y) (readCovector_add α y))).2
    fun _ ↦ (readCovector_eq_zero_iff hy).1

/-- At a point `y` of the source of the preferred chart `c_β` at `β`, every vector `ζ`, viewed as a
covector in the chart, is the reading of a covector at `y`. -/
theorem readCovector_surjective {β y : Y} (hy : y ∈ (scalarDensityChart J β).source) :
    Surjective (readCovector J β y) := fun ζ ↦ by
  obtain ⟨η, hη⟩ :=
    ((mdifferentiable_scalarDensityChart β).comp_mfderiv_symm_bijective hy).2 (toDual ℝ E' ζ)
  exact ⟨η, (congrArg (toDual ℝ E').symm hη).trans ((toDual ℝ E').symm_apply_apply ζ)⟩

/-- **Covectors pulled back along `f`, read in charts.** At a point `x` of the source of the
preferred chart `c_α` with `f x` in the source of the preferred chart `c_β`, the transpose of the
derivative of the coordinate expression `c_β ∘ f ∘ c_α⁻¹` sends a covector `η` at `f x` read in
`c_β` to `η ∘ D f(x)` read in `c_α`. Continuity at `x` suffices since both derivatives vanish
when `f` fails to be differentiable there. -/
theorem adjoint_fderiv_readCovector {f : X → Y} {α x : X} {β : Y}
    (hx : x ∈ (scalarDensityChart I α).source) (hfx : f x ∈ (scalarDensityChart J β).source)
    (hcont : ContinuousAt f x) (η : TangentSpace J (f x) →L[ℝ] ℝ) :
    (fderiv ℝ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
        (scalarDensityChart I α x)).adjoint (readCovector J β (f x) η) =
      readCovector I α x (η ∘L mfderiv I J f x) := by
  rw [readCovector_def, readCovector_def]
  have htarget := (scalarDensityChart I α).map_source hx
  by_cases hf : MDifferentiableAt I J f x
  · have hc := mdifferentiable_scalarDensityChart (I := I) α
    have hd := mdifferentiable_scalarDensityChart (I := J) β
    exact OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hx hfx
      (hc.symm.mdifferentiableAt htarget) hf (hd.mdifferentiableAt hfx)
      (hd.symm.mdifferentiableAt ((scalarDensityChart J β).map_source hfx)) η
  -- The restricted inverse chart agrees with the extended one near the chart image of `x`.
  have heq : (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
      =ᶠ[𝓝 (scalarDensityChart I α x)] (extChartAt J β ∘ f ∘ (extChartAt I α).symm) := by
    filter_upwards [(scalarDensityChart I α).open_target.mem_nhds htarget] with y hy
    have hs := (scalarDensityChart I α).map_target hy
    rw [baseSetChart_source, ← extChartAt_source I] at hs
    have he := (extChartAt I α).left_inv hs.1
    rw [extChartAt_baseSetChart_symm _ α hy] at he
    simp only [Function.comp_apply, coe_baseSetChart, he]
  rw [baseSetChart_source, ← extChartAt_source I] at hx
  rw [baseSetChart_source, ← extChartAt_source J] at hfx
  have hf0 := mfderiv_zero_of_not_mdifferentiableAt hf
  have hΦ := (ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
    hcont hx.1 hfx.1).mpr hf0
  rw [I.range_eq_univ, fderivWithin_univ] at hΦ
  rw [heq.fderiv_eq, coe_baseSetChart, hΦ, hf0]
  simp only [map_zero, zero_apply, comp_zero]
  exact ((congrArg _ (zero_comp _)).trans (map_zero _)).symm

/-- The transpose of the derivative in charts annihilates the reading of a covector exactly
when the covector annihilates the manifold differential. -/
theorem adjoint_fderiv_readCovector_eq_zero_iff {f : X → Y} {α x : X} {β : Y}
    (hx : x ∈ (scalarDensityChart I α).source) (hfx : f x ∈ (scalarDensityChart J β).source)
    (hc : ContinuousAt f x) (η : TangentSpace J (f x) →L[ℝ] ℝ) :
    (fderiv ℝ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm)
        (scalarDensityChart I α x)).adjoint (readCovector J β (f x) η) = 0 ↔
      η ∘L mfderiv I J f x = 0 := by
  rw [adjoint_fderiv_readCovector hx hfx hc, readCovector_eq_zero_iff hx]

variable (J) in
/-- The reading `(c_α p.proj, p.snd ∘ D(c_α⁻¹)(c_α p.proj))` of a covector `p` in the preferred
chart `c_α`, with the covector of `E'` identified with a vector through the inner product. The
reading `TauCeti.BundleDistribution.chartCone` of a set of covectors is its image. -/
def chartReadingCovector (α : Y) (p : CotangentBundle J Y) : E' × E' :=
  (scalarDensityChart J α p.proj, readCovector J α p.proj p.snd)

@[simp]
theorem chartReadingCovector_apply (α : Y) (p : CotangentBundle J Y) :
    chartReadingCovector J α p = (scalarDensityChart J α p.proj, readCovector J α p.proj p.snd) :=
  (rfl)

variable (J) in
/-- The **reading of a set `Γ` of covectors in the preferred chart** `c_α` at `α`: the pairs
`(c_α y, ξ ∘ D(c_α⁻¹)(c_α y))` for the covectors `ξ ∈ Γ` at the points `y` of the source of `c_α`,
the covector `ξ ∘ D(c_α⁻¹)(c_α y)` of `E'` being identified with a vector through the inner
product. This is how wave front sets are read in the chart
(`TauCeti.BundleDistribution.waveFrontSet_chartReading_subset_chartCone`). -/
def chartCone (Γ : Set (CotangentBundle J Y)) (α : Y) : Set (E' × E') :=
  chartReadingCovector J α '' {p ∈ Γ | p.proj ∈ (scalarDensityChart J α).source}

/-- The chart cone is the image of the covectors based in the chart domain. -/
theorem chartCone_def (Γ : Set (CotangentBundle J Y)) (α : Y) :
    chartCone J Γ α =
      chartReadingCovector J α '' {p ∈ Γ | p.proj ∈ (scalarDensityChart J α).source} :=
  (rfl)

theorem mem_chartCone_iff {Γ : Set (CotangentBundle J Y)} {α : Y} {q : E' × E'} :
    q ∈ chartCone J Γ α ↔ ∃ p ∈ Γ, p.proj ∈ (scalarDensityChart J α).source ∧
      (scalarDensityChart J α p.proj, readCovector J α p.proj p.snd) = q := by
  simp [chartCone_def, and_assoc]

/-- Reading covectors in a chart is monotone in the set of covectors. -/
theorem chartCone_mono {Γ Γ' : Set (CotangentBundle J Y)} (h : Γ ⊆ Γ') (α : Y) :
    chartCone J Γ α ⊆ chartCone J Γ' α := by
  rw [chartCone_def, chartCone_def]
  exact image_mono fun _ hp ↦ ⟨h hp.1, hp.2⟩

/-- A vector of the reading of `Γ` in the preferred chart at `α`, at the image of a point `y` of
the chart domain, is the reading of a covector of `Γ` at `y`. -/
theorem exists_of_mem_chartCone_of_mem_source {Γ : Set (CotangentBundle J Y)} {α y : Y}
    (hy : y ∈ (scalarDensityChart J α).source) {a : E'}
    (ha : (scalarDensityChart J α y, a) ∈ chartCone J Γ α) :
    ∃ ξ : TangentSpace J y →L[ℝ] ℝ, TotalSpace.mk y ξ ∈ Γ ∧ readCovector J α y ξ = a := by
  obtain ⟨⟨y', ξ⟩, hp, hys, hpq⟩ := mem_chartCone_iff.1 ha
  obtain rfl : y' = y :=
    (scalarDensityChart J α).injOn hys hy (congrArg Prod.fst hpq)
  exact ⟨ξ, hp, congrArg Prod.snd hpq⟩

/-- A point of the reading of `Γ` in the preferred chart at `α` lies over the chart target, as the
image of a point of the chart domain. -/
theorem exists_mem_source_of_mem_chartCone {Γ : Set (CotangentBundle J Y)} {α : Y}
    {q : E' × E'} (hq : q ∈ chartCone J Γ α) :
    ∃ y ∈ (scalarDensityChart J α).source, scalarDensityChart J α y = q.1 := by
  obtain ⟨p, -, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact ⟨p.proj, hps, rfl⟩

/-- Over a point of the chart domain, a covector belongs to `Γ` exactly when its reading
belongs to the chart cone. -/
theorem readCovector_mem_chartCone_iff {Γ : Set (CotangentBundle J Y)} {α y : Y}
    (hy : y ∈ (scalarDensityChart J α).source) {ξ : TangentSpace J y →L[ℝ] ℝ} :
    (scalarDensityChart J α y, readCovector J α y ξ) ∈ chartCone J Γ α ↔
      TotalSpace.mk y ξ ∈ Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_chartCone_iff.2 ⟨_, h, hy, rfl⟩⟩
  obtain ⟨ξ', hξ', hread⟩ := exists_of_mem_chartCone_of_mem_source hy h
  rwa [← readCovector_injective hy hread]

/-- Being `0` or a covector of `Γ` at `y` is read in the preferred chart at `α` as being `0` or a
vector of the reading of `Γ` at `c_α y`. -/
theorem eq_zero_or_mem_chartCone_iff {Γ : Set (CotangentBundle J Y)} {α y : Y}
    (hy : y ∈ (scalarDensityChart J α).source) {ξ : TangentSpace J y →L[ℝ] ℝ} :
    (readCovector J α y ξ = 0 ∨
        (scalarDensityChart J α y, readCovector J α y ξ) ∈ chartCone J Γ α) ↔
      (ξ = 0 ∨ TotalSpace.mk y ξ ∈ Γ) := by
  rw [readCovector_eq_zero_iff hy, readCovector_mem_chartCone_iff hy]

/-- Let `c` be a chart at `x` and `c_β` the preferred chart at `β`, with `f x` in its source.
A vector of the reading of `Γ` at `(c_β ∘ f ∘ c⁻¹) (c x)` is the reading of a covector of
`Γ` at `f x`. -/
theorem exists_of_mem_chartCone {M D : Type*} [TopologicalSpace M] [TopologicalSpace D]
    {c : OpenPartialHomeomorph M D} {f : M → Y} {Γ : Set (CotangentBundle J Y)} {β : Y} {x : M}
    (hx : x ∈ c.source) (hfx : f x ∈ (scalarDensityChart J β).source)
    {η : E'} (hη : ((scalarDensityChart J β ∘ f ∘ c.symm) (c x), η) ∈ chartCone J Γ β) :
    ∃ ξ : TangentSpace J (f x) →L[ℝ] ℝ,
      TotalSpace.mk (f x) ξ ∈ Γ ∧ readCovector J β (f x) ξ = η := by
  simp only [Function.comp_apply, c.left_inv hx] at hη
  exact exists_of_mem_chartCone_of_mem_source hfx hη

variable {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯}

/-- **Nonvanishing in charts.** If every covector of `Γ` over `f x` pulls back nontrivially
along `f` at `x`, then the same holds for the reading of `Γ` in the preferred chart at `β`
and the coordinate expression `c_β ∘ f ∘ c_α⁻¹`. -/
theorem adjoint_fderiv_apply_ne_zero_of_mem_chartCone {Γ : Set (CotangentBundle J Y)}
    (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) (α : X) (β : Y) :
    ∀ z ∈ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J β), ∀ η,
      ((scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) z, η) ∈ chartCone J Γ β →
        (fderiv ℝ (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) z).adjoint η ≠
          0 := by
  intro z hz η hη
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 hz
  obtain ⟨x, hx, rfl⟩ := (scalarDensityChart I α).surjOn hzc
  rw [(scalarDensityChart I α).left_inv hx] at hfz
  obtain ⟨ξ, hξ, rfl⟩ := exists_of_mem_chartCone hx hfz hη
  exact mt (adjoint_fderiv_readCovector_eq_zero_iff hx hfz
    f.contMDiff.continuous.continuousAt ξ).mp (hN _ hξ x rfl)

/-- **The pulled-back cone in charts.** On the domain `B` of the coordinate expression
`g = c_β ∘ f ∘ c_α⁻¹`, the Euclidean pullback along `g` of the reading of `Γ` in `c_β` lies in the
reading of `f^* Γ` in `c_α`. -/
theorem covectorPullback_chartCone_subset_chartCone_covectorPullback
    {Γ : Set (CotangentBundle J Y)} (α : X) (β : Y) {B : Set E}
    (hB : B ⊆ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J β)) :
    covectorPullback (scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm) B
        (chartCone J Γ β) ⊆ chartCone I (f.covectorPullback Γ) α ∩ B ×ˢ univ := by
  rintro ⟨z, ζ⟩ hq
  obtain ⟨hzB, η, hη, he⟩ := mem_covectorPullback.1 hq
  refine ⟨?_, hzB, trivial⟩
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 (hB hzB)
  obtain ⟨x, hx, rfl⟩ := (scalarDensityChart I α).surjOn hzc
  rw [(scalarDensityChart I α).left_inv hx] at hfz
  obtain ⟨ξ, hξ, rfl⟩ := exists_of_mem_chartCone hx hfz hη
  refine mem_chartCone_iff.2 ⟨⟨x, ξ ∘L mfderiv I J f x⟩, f.mem_covectorPullback.2 ⟨ξ, hξ, rfl⟩, hx,
    Prod.ext rfl ?_⟩
  exact (adjoint_fderiv_readCovector hx hfz f.contMDiff.continuous.continuousAt ξ).symm.trans he

/-- A covector of `U` is read in the preferred chart of `Y` at `α` as it is read in that of `U`. -/
theorem readCovector_openInclusion {U : Opens Y} (α : U) {p : CotangentBundle J U}
    (hp : p.proj ∈ (scalarDensityChart J α).source) :
    readCovector J (α : Y) (CotangentBundle.openInclusion U p).proj
      (CotangentBundle.openInclusion U p).snd = readCovector J α p.proj p.snd := by
  have hz := (scalarDensityChart J α).map_source hp
  have hev : Subtype.val ∘ (scalarDensityChart J α).symm =ᶠ[𝓝 (scalarDensityChart J α p.proj)]
      (scalarDensityChart J (α : Y)).symm :=
    Filter.eventuallyEq_of_mem ((scalarDensityChart J α).open_target.mem_nhds hz)
      fun w hw ↦ coe_scalarDensityChart_opens_symm_apply α hw
  refine (readCovector_def _ _ _).trans (Eq.trans ?_ (readCovector_def _ _ _).symm)
  refine congrArg (InnerProductSpace.toDual ℝ E').symm (ContinuousLinearMap.ext fun v ↦ ?_)
  have h1 := (Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, E')) (I := J)
    (f := (scalarDensityChart J α).symm) (x := scalarDensityChart J α p.proj) v).symm
  rw [hev.mfderiv_eq] at h1
  rw [CotangentBundle.proj_openInclusion, ← scalarDensityChart_opens_apply]
  exact (CotangentBundle.openInclusion_snd_apply U p _).trans
    (congrArg p.snd ((Manifold.tangentSpaceOpenEquiv_symm_apply _ _).trans h1.symm))

/-- Over a part `B` of the target of the preferred chart of `U` at `α`, the covectors of `Γ` read in
the chart of `Y` are the readings in the chart of `U` of the covectors of `U` lying in `Γ`. -/
theorem chartCone_inter_subset_chartCone_preimage_openInclusion {U : Opens Y} (α : U)
    (Γ : Set (CotangentBundle J Y)) {B : Set E'} (hB : B ⊆ (scalarDensityChart J α).target) :
    chartCone J Γ (α : Y) ∩ B ×ˢ univ ⊆
      chartCone J (CotangentBundle.openInclusion U ⁻¹' Γ) α ∩ B ×ˢ univ := by
  rintro q ⟨hq, hqB⟩
  refine ⟨?_, hqB⟩
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  obtain ⟨z, rfl⟩ : p ∈ range (CotangentBundle.openInclusion (I := J) U) := by
    rw [CotangentBundle.range_openInclusion]
    exact (CotangentBundle.mem_overOpen U p).2
      (mem_of_scalarDensityChart_mem_opens_target α hps (hB hqB.1))
  rw [CotangentBundle.proj_openInclusion] at hps
  have hz := (mem_scalarDensityChart_opens_source_iff α).2 hps
  exact mem_chartCone_iff.2 ⟨z, hp, hz,
    Prod.ext ((scalarDensityChart_opens_apply α _).trans
      (by rw [CotangentBundle.proj_openInclusion])) (readCovector_openInclusion α hz).symm⟩

/-- **Cones of an open subset in charts.** In the preferred chart at `α`, the part over `U` of a set
`Γ` of covectors of `Y` is read as the part of the reading of `Γ` over the target of the chart of
`U`. -/
theorem chartCone_preimage_openInclusion {U : Opens Y} (Γ : Set (CotangentBundle J Y)) (α : U) :
    chartCone J (CotangentBundle.openInclusion U ⁻¹' Γ) α =
      chartCone J Γ (α : Y) ∩ (scalarDensityChart J α).target ×ˢ univ := by
  refine Subset.antisymm (fun q hq ↦ ?_) fun q hq ↦
    (chartCone_inter_subset_chartCone_preimage_openInclusion α Γ subset_rfl hq).1
  obtain ⟨p, hp, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact ⟨mem_chartCone_iff.2 ⟨CotangentBundle.openInclusion U p, hp,
    CotangentBundle.proj_openInclusion U p ▸ (mem_scalarDensityChart_opens_source_iff α).1 hps,
    Prod.ext (by
      rw [CotangentBundle.proj_openInclusion]
      exact (scalarDensityChart_opens_apply α _).symm) (readCovector_openInclusion α hps)⟩,
    (scalarDensityChart J α).map_source hps, mem_univ _⟩

end ChartCone

variable {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯}

variable (T) in
/-- **The wave front set of a reading lies in the reading of the wave front set.** The wave front
set of the reading of a scalar distribution `T` in the preferred chart at `α` lies in the reading
of the wave front set of `T` in that chart. -/
theorem waveFrontSet_chartReading_subset_chartCone (α : Y) :
    (T.chartReading α).waveFrontSet ⊆ chartCone J (BundleTest.waveFrontSet J T) α := by
  rintro ⟨z, ζ⟩ hp
  have hz := (Distribution.mem_waveFrontSet_iff.1 hp).1
  obtain ⟨y, hy, rfl⟩ := (scalarDensityChart J α).surjOn hz
  -- The covector `⟪ζ, ·⟫ ∘ D c_α(y)` at `y`, read in `c_α` as `ζ`, lies in the wave front set.
  exact mem_chartCone_iff.2 ⟨_,
    BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading hy hp, hy,
    Prod.ext rfl ((scalarDensityChart J α).toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv
      (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α) hy ζ)⟩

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
          0 :=
  fun z hz η hη ↦ adjoint_fderiv_apply_ne_zero_of_mem_chartCone h β α z hz η
    (waveFrontSet_chartReading_subset_chartCone T α hη)

end ChartReadings

/-! ### Constructing the pullback -/

variable {f : C^∞⟮I, X; J, Y⟯}
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

section Pullback

variable (h : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

section ChartPullback

omit [T2Space X]

include h in
/-- The Euclidean pullback of the reading of `T` at `f x` along the coordinate expression
`c_(f x) ∘ f ∘ c_x⁻¹` of `f` in the preferred charts. -/
private def chartPullback (x : X) :
    𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ) :=
  (T.chartReading (f x)).pullback (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
    (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x)))
    f.mapsTo_chartPreimage (adjoint_fderiv_apply_ne_zero_chartReading h x (f x))

include h in
/-- The chart distributions of the pullback: the Euclidean pullbacks `chartPullback`, scaled by the
ratio of the Haar constants of the models. -/
private def pullbackReading (x : X) :
    𝓓'(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℂ) :=
  ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
      Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) • chartPullback h x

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
  have hτsurj : ∀ y ∈ τ.source, Surjective (fderiv ℝ τ y) :=
    surjective_fderiv_scalarDensityChart_symm_trans (f x) (f x') subset_rfl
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

/-- The Euclidean pullbacks of the readings of `T` along the coordinate expressions of `f` form a
compatible family: with the chart transitions `σ = c_x ∘ c_x'⁻¹` and `τ = c_(f x) ∘ c_(f x')⁻¹`,
`κ_x'^* T_(f x') = (κ_x ∘ σ)^* T_(f x) = σ^* κ_x^* T_(f x)`. -/
private theorem isCompatibleChartFamily_pullbackReading :
    IsCompatibleChartFamily I
      (fun x ↦ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)))
      (pullbackReading h) := by
  refine isCompatibleChartFamily_iff.2 fun x x' B hB hBW hBσ ↦ ?_
  simp only [pullbackReading, map_smul]
  congr 1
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
    surjective_fderiv_scalarDensityChart_symm_trans x x' fun _ hz ↦ hB hz
  rw [restrictCLM_chartPullback_eq h hB hBW hBσ (hκ.comp (hσ.1.mono hB) hBσ)
      (f.mapsTo_chartPreimage.comp hBσ)
      (adjoint_fderiv_apply_ne_zero_comp_of_surjective (hκ.differentiableOn (by simp))
        ((hσ.1.mono hB).differentiableOn (by simp)) hBσ hσsurj hN),
    chartPullback, pullback_comp_of_surjective hκ f.mapsTo_chartPreimage (hσ.1.mono hB) hBσ
      hσsurj hN, pullback_eq_compCLMOfSubmersion _ hBσ hσsurj,
    compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hσ.1 hσ.2 hB hBσ]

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
    surjective_fderiv_scalarDensityChart_symm_trans β₂ β₁ subset_rfl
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
  exact pullback_congr_left htarget

/-- The Euclidean pullbacks of the readings of `T` have values in `𝕜`, as `T` does. -/
private theorem pullbackReading_apply_mem_range (x : X)
    (φ : 𝓓(f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)), ℝ)) :
    pullbackReading h x φ ∈ range (algebraMap 𝕜 ℂ) :=
  apply_mem_range_algebraMap_of_mapCLM_conj (fun h𝕜 ↦ by
    rw [pullbackReading, map_smul, chartPullback, ← pullback_mapCLM_conj]
    congr 2
    exact mapCLM_conj_chartReading h𝕜 T (f x)) φ

end ChartPullback

variable (T f) in
/-- **The pullback of a scalar distribution along a smooth map** (Hörmander I, Theorem 8.2.4).
Let `T` be a scalar distribution on `Y` such that no covector `(f x, η)` of its wave front set
satisfies `η ∘ D f(x) = 0`, that is, the wave front set of `T` does not meet the normal set of `f`.
Then `f^* T` is the scalar distribution on `X` whose reading in the preferred chart `c_x` at each
`x` is, where the coordinate expression `κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` is defined, the
Euclidean pullback `κ_x^* T_(f x)` of the reading of `T` at `f x`, up to the constant ratio of the
Haar measures in which the preferred frames of the density lines of `X` and `Y` read densities
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`). -/
def pullback : BundleDistribution I X ℝ (Trivial X ℝ) 𝕜 :=
  ofChartReadings (fun _ ↦ f.chartPreimage_le) extChartAt_mem_chartPreimage
    (pullbackReading_apply_mem_range h) (isCompatibleChartFamily_pullbackReading h)

/-- **The pullback in charts.** On the domain of the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f` in the preferred charts at `x` and `f x`, the reading of `f^* T`
at `x` is the Euclidean pullback `κ_x^* T_(f x)` of the reading of `T` at `f x`, scaled by the
ratio of the constants `c_E` with `μ_E = c_E • volume`. This compares the Haar measure `μ_E` of the
basis `Module.finBasis ℝ E`, in which the preferred frames of the density lines read densities,
with the volume of `E`, in which `Distribution.pullback` is normalized. -/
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
    extChartAt_mem_chartPreimage (pullbackReading_apply_mem_range h)
    (isCompatibleChartFamily_pullbackReading h) x

/-- **The pullback in charts, on a smaller set.** On an open set `W` of the domain of the
coordinate expression `κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f`, the reading of `f^* T` at `x` is the
Euclidean pullback `κ_x^* T_(f x)` on `W`, scaled as in
`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`. -/
theorem restrictCLM_chartReading_pullback_of_le (x : X) {W : Opens E}
    (hW : W ≤ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))) :
    (Distribution.restrictCLM ((T.pullback f h).chartReading x) : 𝓓'(W, ℂ)) =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
        (T.chartReading (f x)).pullback
          (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
          ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
            (contMDiffOn_baseSetChart _ (f x))).mono hW)
          (f.mapsTo_chartPreimage.mono_left hW)
          fun z hz ↦ adjoint_fderiv_apply_ne_zero_chartReading h x (f x) z (hW hz) := by
  rw [← Distribution.restrictCLM_restrictCLM hW f.chartPreimage_le,
    restrictCLM_chartReading_pullback, map_smul, Distribution.restrictCLM_pullback _ _ hW]

/-- **The pullback near a point, read in any chart.** Let `z` be a point of the target of the
preferred chart `c_α`, and `β = f (c_α⁻¹ z)`. On a neighbourhood `B` of `z`, inside the domain of
the coordinate expression `g = c_β ∘ f ∘ c_α⁻¹` of `f`, the reading of `f^* T` at `α` is the
Euclidean pullback `g^* T_β` of the reading of `T` at `β`, scaled by the ratio of the constants
`c_E` with `μ_E = c_E • volume` as in
`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`, for every scalar distribution `T`
on `Y` whose wave front set does not meet the normal set of `f`. -/
theorem exists_restrictCLM_chartReading_pullback (α : X) {z : E}
    (hz : z ∈ (scalarDensityChart I α).target) :
    ∃ (B : Opens E) (_ : z ∈ B) (hB : B ≤ f.chartPreimage (scalarDensityChart I α)
      (scalarDensityChart J (f ((scalarDensityChart I α).symm z)))),
      ∀ (T : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜) (h : ∀ p ∈ BundleTest.waveFrontSet J T,
        ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0),
        (Distribution.restrictCLM ((T.pullback f h).chartReading α) : 𝓓'(B, ℂ)) =
          ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
              Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
            (T.chartReading (f ((scalarDensityChart I α).symm z))).pullback
              (scalarDensityChart J (f ((scalarDensityChart I α).symm z)) ∘ f ∘
                (scalarDensityChart I α).symm)
              ((f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ α)
                (contMDiffOn_baseSetChart _ _)).mono hB)
              (f.mapsTo_chartPreimage.mono_left hB)
              (fun w hw ↦ adjoint_fderiv_apply_ne_zero_chartReading h α _ w (hB hw)) := by
  -- The point `x = c_α⁻¹ z`, the chart transition `σ = c_x ∘ c_α⁻¹` and the domain `W` of the
  -- coordinate expression `κ = c_(f x) ∘ f ∘ c_x⁻¹`.
  set x := (scalarDensityChart I α).symm z
  set σ := (scalarDensityChart I α).symm.trans (scalarDensityChart I x)
  have hσ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) x α
  set W := f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))
  let B : Opens E := ⟨σ.source ∩ σ ⁻¹' W, σ.isOpen_inter_preimage W.isOpen⟩
  have hBσ : (B : Set E) ⊆ σ.source := inter_subset_left
  have hBW : MapsTo σ B W := fun _ hw ↦ hw.2
  -- On `B`, `c_α⁻¹` lands in the domain of `c_x`, where `c_x⁻¹ ∘ σ = c_α⁻¹`.
  have hsymm (w : E) (hw : w ∈ B) :
      (scalarDensityChart I x).symm (σ w) = (scalarDensityChart I α).symm w :=
    (scalarDensityChart I x).left_inv ((OpenPartialHomeomorph.trans_source _ _).subset hw.1).2
  have hzB : z ∈ B := by
    have hx : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
    exact ⟨(OpenPartialHomeomorph.trans_source _ _).symm.subset ⟨by simpa using hz, hx⟩,
      f.map_mem_chartPreimage hx (mem_baseSetChart_source _ (f x))⟩
  have hB : B ≤ f.chartPreimage (scalarDensityChart I α) (scalarDensityChart J (f x)) :=
    fun w hw ↦ f.mem_chartPreimage.2
      ⟨by simpa using ((OpenPartialHomeomorph.trans_source _ _).subset hw.1).1,
        by simpa [hsymm w hw] using (f.mem_chartPreimage.1 (hBW hw)).2⟩
  refine ⟨B, hzB, hB, fun T h ↦ ?_⟩
  have hκ : ContDiffOn ℝ ∞ (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) W :=
    f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x))
  have hσsurj := surjective_fderiv_scalarDensityChart_symm_trans x α hBσ
  have hgκ : EqOn (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I α).symm)
      ((scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm) ∘ σ) B :=
    fun w hw ↦ by simp only [comp_apply, hsymm w hw]
  calc (Distribution.restrictCLM ((T.pullback f h).chartReading α) : 𝓓'(B, ℂ))
      = compCLMOfOpenPartialHomeomorph σ hσ.1 hσ.2 hBσ
          ((mapsTo_scalarDensityChart_symm_trans x α).mono_left hBσ)
          ((T.pullback f h).chartReading x) :=
        restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph _ x α hBσ
    _ = compCLMOfOpenPartialHomeomorph σ hσ.1 hσ.2 hBσ hBW
          (Distribution.restrictCLM ((T.pullback f h).chartReading x)) := by
        rw [← restrictCLM_compCLMOfOpenPartialHomeomorph le_rfl f.chartPreimage_le,
          Distribution.restrictCLM_self]
    _ = _ := by
        rw [restrictCLM_chartReading_pullback, map_smul,
          ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hσ.1 hσ.2 hBσ hBW
            (hsurj := hσsurj),
          ← Distribution.pullback_eq_compCLMOfSubmersion_pullback hκ f.mapsTo_chartPreimage
            (hσ.1.mono hBσ) hBW hσsurj _ _ hgκ]

/-- **Characterization of the pullback.** A scalar distribution on `X` is `f^* T` exactly when its
reading at every `x` restricts, on the domain of the coordinate expression
`κ_x = c_(f x) ∘ f ∘ c_x⁻¹` of `f`, to the Euclidean pullback `κ_x^* T_(f x)`, scaled as in
`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`. -/
theorem eq_pullback_iff {S : BundleDistribution I X ℝ (Trivial X ℝ) 𝕜} :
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
    (pullbackReading_apply_mem_range h) (isCompatibleChartFamily_pullbackReading h)

end Pullback

/-! ### Linearity -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A complex distribution multiplied by a real number `r`, as a real or as a complex scalar:
`Complex.coe_smul`, stated for the scalar actions on distributions so that it can rewrite. -/
private theorem ofReal_smul_eq_smul {Ω : Opens E} (r : ℝ) (S : 𝓓'(Ω, ℂ)) : (r : ℂ) • S = r • S :=
  Complex.coe_smul r S

/-- Pullbacks of equal scalar distributions are equal, whatever the proofs of the wave front
condition. -/
theorem pullback_congr {S : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜} (hST : S = T)
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    S.pullback f hS = T.pullback f hT := by
  subst hST
  rfl

/-- The pullback is additive. -/
theorem pullback_add {S : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜}
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (S + T).pullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_add_subset S T) hp).elim (hS p) (hT p)) =
      S.pullback f hS + T.pullback f hT := by
  refine ((eq_pullback_iff (T := S + T) _).2 fun x ↦ ?_).symm
  rw [chartReading_add, map_add, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_add S T (f x)),
    Distribution.pullback_add, smul_add]
  exact fun z hz η hη ↦ ((mem_union _ _ _).1 (mem_of_subset_of_mem
    (Distribution.waveFrontSet_add_subset _ _) hη)).elim
      (adjoint_fderiv_apply_ne_zero_chartReading hS x (f x) z hz η)
      (adjoint_fderiv_apply_ne_zero_chartReading hT x (f x) z hz η)

/-- The pullback is homogeneous. -/
theorem pullback_smul (a : 𝕜)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (a • T).pullback f (fun p hp ↦
      hT p (mem_of_subset_of_mem (BundleTest.waveFrontSet_smul_subset a T) hp)) =
      a • T.pullback f hT := by
  refine ((eq_pullback_iff (T := a • T) _).2 fun x ↦ ?_).symm
  rw [chartReading_smul, Distribution.restrictCLM_smul, restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_smul a T (f x)), Distribution.pullback_smul,
    smul_comm]
  exact fun z hz η hη ↦ adjoint_fderiv_apply_ne_zero_chartReading hT x (f x) z hz η
    (mem_of_subset_of_mem (Distribution.waveFrontSet_smul_subset _ _) hη)

/-- The pullback of the zero distribution is zero. -/
@[simp]
theorem pullback_zero :
    (0 : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜).pullback f
      (fun p hp ↦ absurd (BundleTest.waveFrontSet_zero.subset hp) (notMem_empty p)) = 0 := by
  refine ((eq_pullback_iff _).2 fun x ↦ ?_).symm
  rw [chartReading_zero, map_zero, Distribution.pullback_congr_left (chartReading_zero (f x)),
    Distribution.pullback_zero]
  · exact (smul_zero (M := ℝ) (A := 𝓓'(f.chartPreimage (scalarDensityChart I x)
      (scalarDensityChart J (f x)), ℂ)) _).symm
  · exact fun _ _ _ hη ↦ absurd (Distribution.waveFrontSet_zero.subset hη) (notMem_empty _)

/-- The pullback commutes with negation. -/
@[simp]
theorem pullback_neg
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (-T).pullback f (fun p hp ↦ hT p ((BundleTest.waveFrontSet_neg T).subset hp)) =
      -T.pullback f hT := by
  refine ((eq_pullback_iff (T := -T) _).2 fun x ↦ ?_).symm
  rw [chartReading_neg, map_neg, restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_neg T (f x)), Distribution.pullback_neg,
    smul_neg]
  exact fun z hz η hη ↦ adjoint_fderiv_apply_ne_zero_chartReading hT x (f x) z hz η
    ((Distribution.waveFrontSet_neg _).subset hη)

/-- The pullback commutes with subtraction. -/
theorem pullback_sub {S : BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜}
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (S - T).pullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_sub_subset S T) hp).elim (hS p) (hT p)) =
      S.pullback f hS - T.pullback f hT := by
  refine ((eq_pullback_iff (T := S - T) _).2 fun x ↦ ?_).symm
  rw [chartReading_sub, map_sub, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_sub S T (f x)),
    Distribution.pullback_sub _ _ (adjoint_fderiv_apply_ne_zero_chartReading hS x (f x))
      (adjoint_fderiv_apply_ne_zero_chartReading hT x (f x)), smul_sub]
  exact fun z hz η hη ↦ ((mem_union _ _ _).1 (mem_of_subset_of_mem
    (Distribution.waveFrontSet_sub_subset _ _) hη)).elim
      (adjoint_fderiv_apply_ne_zero_chartReading hS x (f x) z hz η)
      (adjoint_fderiv_apply_ne_zero_chartReading hT x (f x) z hz η)

/-- The pullback of a finite sum is the sum of the pullbacks. -/
theorem pullback_sum {ι : Type*} (s : Finset ι) (S : ι → BundleDistribution J Y ℝ (Trivial Y ℝ) 𝕜)
    (hS : ∀ i, ∀ p ∈ BundleTest.waveFrontSet J (S i), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0) :
    (∑ i ∈ s, S i).pullback f (fun p hp ↦
      (mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset s S hp)).elim fun i ⟨_, hi⟩ ↦
        hS i p hi) =
      ∑ i ∈ s, (S i).pullback f (hS i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pullback_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [pullback_add (hS i) fun p hp ↦
      (mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset s S hp)).elim fun j ⟨_, hj⟩ ↦ hS j p hj,
      ih]

/-- **The pullback commutes with multiplication by smooth functions**: for a smooth function `g`
on `Y`, `f^* (g T) = (g ∘ f) f^* T`. -/
theorem pullback_smulLeftDualCLM (g : C^∞⟮J, Y; ℝ⟯)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    pullback (BundleTest.smulLeftDualCLM g T) f (fun p hp ↦
      hT p (BundleTest.waveFrontSet_smulLeftDualCLM_subset g T hp).1) =
      BundleTest.smulLeftDualCLM (g.comp f) (T.pullback f hT) := by
  refine ((eq_pullback_iff _).2 fun x ↦ ?_).symm
  -- In the charts at `x` and `f x`, `g ∘ f` reads as `g` read at `f x` composed with the
  -- coordinate expression `κ = c_(f x) ∘ f ∘ c_x⁻¹` of `f`.
  have hκ : ContDiffOn ℝ ∞ (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
      (f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))) :=
    f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x))
  have hg : EqOn ((g.comp f) ∘ (scalarDensityChart I x).symm)
      ((g ∘ (scalarDensityChart J (f x)).symm) ∘
        (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm))
      (f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x))) := fun z hz ↦ by
    simp [(scalarDensityChart J (f x)).left_inv (f.mem_chartPreimage.1 hz).2]
  rw [chartReading_smulLeftDualCLM, Distribution.restrictCLM_smulLeftCLMOfContDiffOn _
    f.chartPreimage_le, restrictCLM_chartReading_pullback, smulLeftCLMOfContDiffOn_congr _
    ((g.contDiffOn_comp_scalarDensityChart_symm (f x)).comp hκ f.mapsTo_chartPreimage) hg,
    map_smul, ← Distribution.pullback_smulLeftCLMOfContDiffOn hκ f.mapsTo_chartPreimage
      (g.contDiffOn_comp_scalarDensityChart_symm (f x))]
  congr 2
  exact (chartReading_smulLeftDualCLM g T (f x)).symm

/-! ### Extension of the values and conjugation -/

/-- **The pullback does not depend on the field of values**: the pullback of `T`, read as a
complex-valued distribution, is the pullback of `T` read as a complex-valued distribution. -/
theorem pullback_algebraMap_postcomp
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    pullback (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) f
        (fun p hp ↦ hT p ((BundleTest.waveFrontSet_algebraMap_postcomp T).subset hp)) =
      ((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _
        (T.pullback f hT) := by
  refine ((eq_pullback_iff _).2 fun x ↦ ?_).symm
  rw [chartReading_algebraMap_postcomp, restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_algebraMap_postcomp (𝕜' := ℂ) T (f x)).symm]

/-- **The pullback commutes with complex conjugation.** -/
theorem pullback_conj_postcomp {T : BundleDistribution J Y ℝ (Trivial Y ℝ) ℂ}
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    pullback (Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) f
        (BundleTest.comp_mfderiv_ne_zero_conj_postcomp hT) =
      Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _
        (T.pullback f hT) := by
  refine ((eq_pullback_iff _).2 fun x ↦ ?_).symm
  rw [chartReading_conj_postcomp, ← Distribution.mapCLM_restrictCLM,
    restrictCLM_chartReading_pullback, map_smul, ← Distribution.pullback_mapCLM_conj,
    Distribution.pullback_congr_left (chartReading_conj_postcomp T (f x)).symm]

/-! ### The wave front set of the pullback -/

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ξ` be
a covector at `x ∈ X`. If `T` is microlocally smooth at every covector `η` at `f x` with
`η ∘ D f(x) = ξ`, then `f^* T` is microlocally smooth at `ξ`, including when `ξ = 0`. -/
theorem isMicrolocallySmoothAt_pullback
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    {x : X} {ξ : TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ξ →
      BundleTest.IsMicrolocallySmoothAt T (f x) η) :
    BundleTest.IsMicrolocallySmoothAt (T.pullback f hT) x ξ := by
  -- Regularity at zero is equivalent to regularity in all nonzero directions.
  suffices hne : ∀ ζ : TangentSpace I x →L[ℝ] ℝ, ζ ≠ 0 →
      (∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ζ →
        BundleTest.IsMicrolocallySmoothAt T (f x) η) →
      BundleTest.IsMicrolocallySmoothAt (T.pullback f hT) x ζ by
    by_cases hξ : ξ = 0
    · subst ξ
      have hs := h 0 (ContinuousLinearMap.zero_comp _)
      rw [BundleTest.isMicrolocallySmoothAt_zero_iff_notMem_singularSupport,
        BundleTest.notMem_singularSupport_iff_forall_isMicrolocallySmoothAt] at hs ⊢
      refine fun ζ hζ ↦ hne ζ hζ fun η he ↦ hs η ?_
      rintro rfl
      exact hζ (he.symm.trans (ContinuousLinearMap.zero_comp _))
    exact hne ξ hξ h
  intro ξ hξ h
  have hx : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
  have hfx : f x ∈ (scalarDensityChart J (f x)).source := mem_baseSetChart_source _ (f x)
  have hcx : scalarDensityChart I x x ∈
      f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) :=
    f.map_mem_chartPreimage hx hfx
  -- It suffices to show that the reading of `f^* T` in the chart at `x` is microlocally smooth.
  refine (isMicrolocallySmoothAt_iff_chartReading _ x hx ξ).2 ?_
  rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff f.chartPreimage_le hcx,
    restrictCLM_chartReading_pullback]
  refine Distribution.IsMicrolocallySmoothAt.real_smul ?_ _
  refine Distribution.isMicrolocallySmoothAt_pullback _ _ _ hcx
    (mt (readCovector_eq_zero_iff hx).1 hξ) fun ζ hζ ↦ ?_
  -- The covector `ζ` reads a covector `η` at `f x`, with `η ∘ D f(x) = ξ`.
  obtain ⟨η, hζη⟩ := readCovector_surjective hfx ζ
  have hηξ : η ∘L mfderiv I J f x = ξ := by
    apply readCovector_injective hx
    rw [← adjoint_fderiv_readCovector hx hfx f.contMDiff.continuous.continuousAt, hζη, hζ]
    exact (readCovector_def _ _ _).symm
  have hT' := (h η hηξ).chartReading hfx
  rw [← readCovector_def, hζη] at hT'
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
      f.covectorPullback (BundleTest.waveFrontSet J T) :=
  fun _ hp ↦ ContMDiffMap.mem_covectorPullback.2 <|
    BundleTest.waveFrontSet_subset_of_isMicrolocallySmoothAt
      (fun _ _ _ ↦ isMicrolocallySmoothAt_pullback hT) hp

/-! ### Agreement with the pullback of functions -/

/-- **Agreement with the pullback of functions.** For a continuous function `g` on `Y` whose
distribution satisfies the wave front condition of `TauCeti.BundleDistribution.pullback`, for
instance a smooth one, whose wave front set is empty
(`TauCeti.BundleDistribution.waveFrontSet_ofSection_eq_empty`), the pullback along `f` of the
distribution of `g` is the distribution of `g ∘ f`. -/
theorem pullback_ofSection [SigmaCompactSpace X] [SigmaCompactSpace Y] {g : Y → ℝ}
    (hg : Continuous g)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J (ofSection J ℝ (W := Trivial Y ℝ) g), ∀ x,
      f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (ofSection J ℝ (W := Trivial Y ℝ) g).pullback f hT =
      ofSection I ℝ (W := Trivial X ℝ) (g ∘ f) := by
  refine ((eq_pullback_iff hT).2 fun α ↦ ?_).symm
  set c := scalarDensityChart I α
  set d := scalarDensityChart J (f α)
  set W := f.chartPreimage c d
  set k' := Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume
  have hk' : (k' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E').addHaar volume)
  -- The reading of `g` at `f α` is `k'` times the regular distribution of `F = g ∘ d⁻¹` for the
  -- volume of `E'`.
  set F : E' → ℂ := fun y ↦ (g (d.symm y) : ℂ)
  have hF : ContinuousOn F d.target :=
    Complex.continuous_ofReal.comp_continuousOn (hg.comp_continuousOn d.continuousOn_symm)
  have hR : (ofSection J ℝ (W := Trivial Y ℝ) g).chartReading (f α) =
      (k' : ℂ) • ofFun ⟨d.target, d.open_target⟩ F volume ⊤ := by
    rw [chartReading_ofSection (hg.locallyIntegrableSection_trivial J),
      ofFun_addHaar_eq_smul _ (Module.finBasis ℝ E').addHaar volume, ofReal_smul_eq_smul]
  have hRF := hR ▸ adjoint_fderiv_apply_ne_zero_chartReading hT α (f α)
  have hFΦ : ∀ z ∈ W, ∀ η, ((d ∘ f ∘ c.symm) z, η) ∈
      (ofFun ⟨d.target, d.open_target⟩ F volume ⊤).waveFrontSet →
        (fderiv ℝ (d ∘ f ∘ c.symm) z).adjoint η ≠ 0 := fun z hz η hη ↦
    hRF z hz η ((waveFrontSet_smul hk' _).symm.subset hη)
  have hG : LocallyIntegrableOn (fun y ↦ ((g ∘ f) (c.symm y) : ℂ)) c.target
      (Module.finBasis ℝ E).addHaar :=
    (Complex.continuous_ofReal.comp_continuousOn ((hg.comp f.contMDiff.continuous).comp_continuousOn
      c.continuousOn_symm)).locallyIntegrableOn c.open_target.measurableSet
  rw [Distribution.pullback_congr_left hR (hT := hRF), pullback_smul_of_ne_zero _ _ hk',
    pullback_ofFun _ _ hF hFΦ,
    chartReading_ofSection ((hg.comp f.contMDiff.continuous).locallyIntegrableSection_trivial I),
    restrictCLM_ofFun f.chartPreimage_le hG,
    ofFun_addHaar_eq_smul _ (Module.finBasis ℝ E).addHaar volume, ofReal_smul_eq_smul, smul_smul,
    div_mul_cancel₀ _ (by exact_mod_cast hk')]
  -- On `W`, `F` read along `d ∘ f ∘ c⁻¹` is `g ∘ f` read along `c⁻¹`.
  refine congrArg _ (ofFun_congr_ae ((ae_restrict_iff' W.isOpen.measurableSet).2
    (Filter.Eventually.of_forall fun z hz ↦ ?_)))
  have hzd : f (c.symm z) ∈ d.source := (f.mem_chartPreimage.1 hz).2
  simpa [F] using congrArg g (d.left_inv hzd).symm

end TauCeti.BundleDistribution

end ScalarDistributions

namespace TauCeti

/-! ### Admissibility under composition -/

section Admissibility

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]

variable [MeasurableSpace E'] [BorelSpace E']
variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [T2Space Z] [IsManifold K ∞ Z]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- If the wave front set of a scalar distribution `T` on `Z` meets neither the normal set of
`g` nor that of `g ∘ f`, then `g^* T` satisfies the wave front hypothesis for `f`. Under the
additional source assumptions of `TauCeti.BundleDistribution.pullback`, this gives
`f^* (g^* T)`. -/
theorem _root_.ContMDiffMap.comp_mfderiv_ne_zero_of_comp_pullback
    (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleDistribution K Z ℝ (Trivial Z ℝ) 𝕜}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ x, g.comp f x = p.proj →
      p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    ∀ p ∈ BundleTest.waveFrontSet J (T.pullback g hg), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 :=
  fun p hp ↦ g.comp_mfderiv_ne_zero_of_comp (by simp) f hgf p
    (BundleDistribution.waveFrontSet_pullback_subset hg hp)

end Admissibility

end TauCeti

namespace TauCeti.BundleDistribution

/-! ### The identity and composition -/

section Comp

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The pullback along the identity** is the identity. Every scalar distribution satisfies the
hypothesis of the pullback along the identity, a submersion
(`TauCeti.BundleTest.comp_mfderiv_ne_zero_of_surjective`). -/
@[simp]
theorem pullback_id (S : BundleDistribution I X ℝ (Trivial X ℝ) 𝕜)
    (h : ∀ p ∈ BundleTest.waveFrontSet I S, ∀ x, (ContMDiffMap.id : C^∞⟮I, X; I, X⟯) x = p.proj →
      p.snd ∘L mfderiv I I (ContMDiffMap.id : C^∞⟮I, X; I, X⟯) x ≠ 0) :
    S.pullback ContMDiffMap.id h = S := by
  -- On the domain `D` of the coordinate expression `c_x ∘ c_x⁻¹` of the identity, which is the
  -- identity of `D`, the pullback of the reading of `S` is its restriction.
  -- The Haar constants of the source and of the target cancel.
  refine ((eq_pullback_iff h).2 fun x ↦ ?_).symm
  rw [div_self (Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E).addHaar volume),
    one_smul]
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
smooth maps and `T` a scalar distribution on `Z`. If the wave front set of `T` meets neither the
normal set of `g` nor that of `g ∘ f`, then the wave front set of `g^* T` does not meet the normal
set of `f` (`ContMDiffMap.comp_mfderiv_ne_zero_of_comp_pullback`), so that
`f^* (g^* T)` is defined, and

`(g ∘ f)^* T = f^* (g^* T)`.

Neither map needs to be a submersion. When `f` is a submersion, the condition on `g ∘ f` follows
from that on `g` (`TauCeti.BundleDistribution.pullback_comp_of_surjective`). -/
theorem pullback_comp (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleDistribution K Z ℝ (Trivial Z ℝ) 𝕜}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ x, g.comp f x = p.proj →
      p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    T.pullback (g.comp f) hgf =
      (T.pullback g hg).pullback f (g.comp_mfderiv_ne_zero_of_comp_pullback f hg hgf) := by
  -- Compare readings where the coordinate expressions of both `f` and `g ∘ f` are defined.
  refine ext_restrictCLM_chartReading
    (W := fun x ↦ f.chartPreimage (scalarDensityChart I x) (scalarDensityChart J (f x)) ⊓
      (g.comp f).chartPreimage (scalarDensityChart I x) (scalarDensityChart K (g (f x))))
    (fun x ↦ inf_le_left.trans f.chartPreimage_le)
    (fun x ↦ ⟨extChartAt_mem_chartPreimage x, by
      rw [← g.comp_apply f]
      exact extChartAt_mem_chartPreimage (f := g.comp f) x⟩)
    fun x ↦ ?_
  set c := scalarDensityChart I x
  set d := scalarDensityChart J (f x)
  set e := scalarDensityChart K (g (f x))
  set W := f.chartPreimage c d ⊓ (g.comp f).chartPreimage c e
  have hWf : W ≤ f.chartPreimage c d := inf_le_left
  have hWgf : W ≤ (g.comp f).chartPreimage c e := inf_le_right
  have hκf : ContDiffOn ℝ ∞ (d ∘ f ∘ c.symm) W :=
    (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ x)
      (contMDiffOn_baseSetChart _ (f x))).mono hWf
  have hκg : ContDiffOn ℝ ∞ (e ∘ g ∘ d.symm) (g.chartPreimage d e) :=
    g.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ (f x))
      (contMDiffOn_baseSetChart _ (g (f x)))
  have hWg : MapsTo (d ∘ f ∘ c.symm) W (g.chartPreimage d e) :=
    f.mapsTo_chartPreimage_inf_chartPreimage_comp g
  have hEq : EqOn ((e ∘ g ∘ d.symm) ∘ (d ∘ f ∘ c.symm)) (e ∘ g.comp f ∘ c.symm) W :=
    (f.eqOn_comp_chartPreimage g).mono hWf
  -- The wave front hypotheses in charts.
  have hNg := adjoint_fderiv_apply_ne_zero_chartReading hg (f x) (g (f x))
  have hNgf := adjoint_fderiv_apply_ne_zero_chartReading hgf x (g (f x))
  have hNcomp := adjoint_fderiv_apply_ne_zero_of_eqOn hEq.symm fun z hz ↦ hNgf z (hWgf hz)
  have hNfg := adjoint_fderiv_apply_ne_zero_of_comp (hκf.differentiableOn (by simp)) hWg
    hκg g.mapsTo_chartPreimage hNg hNcomp
  -- Restrict the intermediate reading to the domain of the coordinate expression of `g`.
  rw [restrictCLM_chartReading_pullback_of_le hgf x hWgf]
  -- The restriction proof `hWgf` depends on the chart centre, so reduce it definitionally.
  dsimp only [ContMDiffMap.comp_apply]
  rw [restrictCLM_chartReading_pullback_of_le _ x hWf,
    ← Distribution.pullback_restrictCLM _ g.chartPreimage_le hWg]
  -- Pull the intermediate Haar factor out and cancel it by composition in Euclidean space.
  let r := (Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume : ℝ) /
    Measure.addHaarScalarFactor (Module.finBasis ℝ E'').addHaar volume
  rw [Distribution.pullback_congr_left ((restrictCLM_chartReading_pullback hg (f x)).trans
      (ofReal_smul_eq_smul r _).symm)
      (hT := fun z hz η hη ↦ hNfg z hz η (waveFrontSet_smul_subset _ _ hη)),
    Distribution.pullback_smul _ _ _ hNfg, ofReal_smul_eq_smul, smul_smul]
  have hk := Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E').addHaar volume
  unfold r
  rw [div_mul_div_cancel₀ hk,
    ← Distribution.pullback_comp hκf hWg hκg g.mapsTo_chartPreimage hNg hNcomp]
  exact congrArg _ (Distribution.pullback_congr _ _ hEq hNcomp)

/-- **Composition with a submersion in the source.** If `f : X → Y` is a submersion, the pullback
along `g ∘ f` of a scalar distribution `T` for which `g^* T` is defined is defined as well
(`ContMDiffMap.comp_mfderiv_comp_ne_zero_of_surjective`), and

`(g ∘ f)^* T = f^* (g^* T)`. -/
theorem pullback_comp_of_surjective (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (hfsurj : ∀ x, Surjective (mfderiv I J f x)) {T : BundleDistribution K Z ℝ (Trivial Z ℝ) 𝕜}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0) :
    T.pullback (g.comp f) (g.comp_mfderiv_comp_ne_zero_of_surjective f hfsurj hg) =
      (T.pullback g hg).pullback f (BundleTest.comp_mfderiv_ne_zero_of_surjective hfsurj) :=
  pullback_comp g f hg _

end Comp

end TauCeti.BundleDistribution
