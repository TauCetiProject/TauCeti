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
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Pulling scalar distributions back along smooth maps of manifolds

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces `E` and `E'`. Its *normal set* consists of the nonzero covectors `η` at points
`f x` with `η ∘ D f(x) = 0`. If no covector of the wave front set of a scalar distribution `T` on
`Y` (`TauCeti.BundleTest.waveFrontSet`) lies in the normal set of `f`, then `T` has a pullback
`f^* T`, a scalar distribution on `X` (`TauCeti.BundleDistribution.pullback`, Hörmander I,
Theorem 8.2.4 and its manifold form in §8.2). It extends the composition of continuous functions
with `f` (`TauCeti.BundleDistribution.pullback_ofSection`), is linear in `T`
(`TauCeti.BundleDistribution.pullback_add`, `TauCeti.BundleDistribution.pullback_smul`,
`TauCeti.BundleDistribution.pullback_zero`, `TauCeti.BundleDistribution.pullback_neg`,
`TauCeti.BundleDistribution.pullback_sub`), and its wave front set
lies in the pullback of that of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`

(`TauCeti.BundleDistribution.waveFrontSet_pullback_subset`). A submersion has empty normal set, so
every scalar distribution pulls back along it
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_surjective`).

## The construction

Read in the preferred charts `c_α` at `α ∈ X` and `c_β` at `β ∈ Y`
(`TauCeti.scalarDensityChart`), `f` is the smooth map `Φ = c_β ∘ f ∘ c_α⁻¹`
(`ContMDiffMap.chartReadingMap`) on an open subset of the target of `c_α`
(`ContMDiffMap.chartReadingDomain`). The transpose of `DΦ` sends the reading of a covector `η`
at `f x` to the reading of `η ∘ D f(x)`
(`ContMDiffMap.adjoint_fderiv_chartReadingMap_toDual_symm`, an instance of
`OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`), and microlocal smoothness of
`T` at a covector gives that of its reading `T_β` (`TauCeti.BundleDistribution.chartReading`) at
the covector read in the chart (`TauCeti.BundleDistribution.isMicrolocallySmoothAt_chartReading`).
So the hypothesis on `T` gives the Euclidean hypothesis of `Distribution.pullback` for `T_β` and
`Φ` (`ContMDiffMap.adjoint_fderiv_chartReadingMap_ne_zero`). The pullbacks `Φ^* T_{f α}` form a
compatible family of chart distributions: on the overlap of the charts at `α` and `α'`, both
`κ^* Φ_α^* T_{f α}` and `Φ_{α'}^* T_{f α'}`, for the chart transition `κ`, are the pullback of
`T_{f α}` along the reading of `f` in the charts at `α'` and `f α`, by the functoriality of the
Euclidean pullback (`Distribution.pullback_eq_pullback_compCLMOfSubmersion`,
`Distribution.pullback_eq_compCLMOfSubmersion_pullback`) and the transformation law of the
readings of `T`. They therefore glue to a scalar distribution on `X`
(`TauCeti.BundleDistribution.ofChartReadings`).

The readings pair test functions with the preferred frames of the density lines, which read
densities in the Haar measure `μ_E` of the basis `Module.finBasis ℝ E`
(`TauCeti.BundleDistribution.chartReading_ofSection`), while `Distribution.pullback` is normalized
for the volume of the inner product spaces. With `μ_E = c_E • volume`, the reading of `f^* T` at
`α` is `c_E / c_{E'}` times `Φ^* T_{f α}`
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`); this is the normalization for
which the pullback of the distribution of a function `g` is the distribution of `g ∘ f`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4, and §8.2 after it (the pullback on manifolds), and §6.3
  (distributions on manifolds as compatible families of chart distributions).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace Distribution ContinuousLinearMap MeasureTheory
open InnerProductSpace
open scoped Manifold ContDiff Distributions Topology

/-! ### Microlocal smoothness of the readings -/

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- If a scalar distribution `T` is microlocally smooth at a covector `ξ` at a point `y` of the
source of the preferred chart `c_β`, then its reading in that chart is microlocally smooth at
`c_β y` in the direction of `ξ` read in the chart. -/
theorem isMicrolocallySmoothAt_chartReading {T : BundleDistribution I M ℝ (Trivial M ℝ)}
    {β y : M} (hy : y ∈ (scalarDensityChart I β).source) {ξ : TangentSpace I y →L[ℝ] ℝ}
    (h : BundleTest.IsMicrolocallySmoothAt T y ξ) :
    (T.chartReading β).IsMicrolocallySmoothAt (scalarDensityChart I β y)
      ((toDual ℝ E).symm
        (ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I β).symm (scalarDensityChart I β y))) :=
  chartReading_def T β ▸ (BundleTest.isMicrolocallySmoothAt_iff T (contMDiffOn_baseSetChart _ β)
    (contMDiffOn_baseSetChart_symm _ β) (baseSetChart_source_subset _ β) hy ξ).1 h (.id ℝ ℝ)

end TauCeti.BundleDistribution

namespace ContMDiffMap

open TauCeti

variable {E H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-! ### The readings of a smooth map in the preferred charts -/

section ChartReading

variable (f : C^∞⟮I, X; J, Y⟯)

/-- The open set of the points `z` of the target of the preferred chart `c_α` at `α` whose point
`c_α⁻¹ z` is mapped by `f` into the source of the preferred chart `c_β` at `β`: the domain of the
reading `c_β ∘ f ∘ c_α⁻¹` of `f` in these charts (`ContMDiffMap.chartReadingMap`). -/
def chartReadingDomain (α : X) (β : Y) : Opens E :=
  ⟨(scalarDensityChart I α).target ∩
      (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J β).source),
    (scalarDensityChart I α).isOpen_inter_preimage_symm
      ((scalarDensityChart J β).open_source.preimage f.contMDiff.continuous)⟩

/-- The **reading of `f` in the preferred charts** `c_α` at `α` and `c_β` at `β`, the map
`c_β ∘ f ∘ c_α⁻¹` between their targets, defined on `ContMDiffMap.chartReadingDomain`. -/
def chartReadingMap (α : X) (β : Y) : E → E' :=
  scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm

@[simp]
theorem mem_chartReadingDomain {α : X} {β : Y} {z : E} :
    z ∈ f.chartReadingDomain α β ↔ z ∈ (scalarDensityChart I α).target ∧
      f ((scalarDensityChart I α).symm z) ∈ (scalarDensityChart J β).source :=
  Iff.rfl

/-- The reading of `f` in the preferred charts at `α` and `β` is `c_β ∘ f ∘ c_α⁻¹`. -/
theorem chartReadingMap_eq (α : X) (β : Y) :
    f.chartReadingMap α β = scalarDensityChart J β ∘ f ∘ (scalarDensityChart I α).symm :=
  (rfl)

theorem chartReadingMap_apply (α : X) (β : Y) (z : E) :
    f.chartReadingMap α β z =
      scalarDensityChart J β (f ((scalarDensityChart I α).symm z)) :=
  (rfl)

theorem chartReadingDomain_le (α : X) (β : Y) :
    f.chartReadingDomain α β ≤
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ :=
  fun _ hz ↦ hz.1

/-- The chart image of `α` lies in the domain of the reading of `f` at `α` and `f α`. -/
theorem extChartAt_mem_chartReadingDomain (α : X) :
    extChartAt I α α ∈ f.chartReadingDomain α (f α) := by
  have hα : α ∈ (scalarDensityChart I α).source := mem_baseSetChart_source _ α
  have hcα : scalarDensityChart I α α = extChartAt I α α :=
    eqOn_baseSetChart_extChartAt _ α hα
  refine ⟨hcα ▸ (scalarDensityChart I α).map_source hα, ?_⟩
  rw [← hcα, mem_preimage, mem_preimage, (scalarDensityChart I α).left_inv hα]
  exact mem_baseSetChart_source _ (f α)

/-- The reading of `f` maps its domain into the target of the chart at `β`. -/
theorem mapsTo_chartReadingMap (α : X) (β : Y) :
    MapsTo (f.chartReadingMap α β) (f.chartReadingDomain α β)
      (⟨(scalarDensityChart J β).target, (scalarDensityChart J β).open_target⟩ : Opens E') :=
  fun _ hz ↦ (scalarDensityChart J β).map_source hz.2

/-- The reading of `f` in the preferred charts is smooth on its domain. -/
theorem contDiffOn_chartReadingMap (α : X) (β : Y) :
    ContDiffOn ℝ ∞ (f.chartReadingMap α β) (f.chartReadingDomain α β) := by
  rw [← contMDiffOn_iff_contDiffOn]
  have hf : ContMDiffOn 𝓘(ℝ, E) J ∞ (f ∘ (scalarDensityChart I α).symm)
      (f.chartReadingDomain α β) :=
    f.contMDiff.comp_contMDiffOn ((contMDiffOn_baseSetChart_symm _ α).mono fun _ hz ↦ hz.1)
  exact (contMDiffOn_baseSetChart _ β).comp hf fun _ hz ↦ hz.2

/-- The transpose of the derivative of the reading of `f` at `c_α x` sends the reading, in the
preferred chart at `β`, of a covector `η` at `f x` to the reading, in the preferred chart at `α`, of
`η ∘ D f(x)`. -/
theorem adjoint_fderiv_chartReadingMap_toDual_symm {α x : X} {β : Y}
    (hx : x ∈ (scalarDensityChart I α).source) (hfx : f x ∈ (scalarDensityChart J β).source)
    (η : TangentSpace J (f x) →L[ℝ] ℝ) :
    (fderiv ℝ (f.chartReadingMap α β) (scalarDensityChart I α x)).adjoint
        ((toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J β).symm
          (scalarDensityChart J β (f x)))) =
      (toDual ℝ E).symm ((η ∘L mfderiv I J f x) ∘L
        mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm (scalarDensityChart I α x)) :=
  OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hx hfx
    (mdifferentiableAt_baseSetChart_symm _ α ((scalarDensityChart I α).map_source hx))
    (f.contMDiff.mdifferentiable (by simp) _) (mdifferentiableAt_baseSetChart _ β hfx)
    (mdifferentiableAt_baseSetChart_symm _ β ((scalarDensityChart J β).map_source hfx)) η

end ChartReading

/-! ### The wave front condition read in charts -/

section Admissible

variable [T2Space Y] {f : C^∞⟮I, X; J, Y⟯}

omit [T2Space Y] in
/-- Every vector `η` of the model is the reading, in the preferred chart `c_β`, of a covector at
a point of its source. -/
private theorem exists_toDual_symm_comp_mfderiv_scalarDensityChart_symm {β y : Y}
    (hy : y ∈ (scalarDensityChart J β).source) (η : E') :
    ∃ ξ : TangentSpace J y →L[ℝ] ℝ, (toDual ℝ E').symm (ξ ∘L
      mfderiv 𝓘(ℝ, E') J (scalarDensityChart J β).symm (scalarDensityChart J β y)) = η := by
  set c := scalarDensityChart J β
  have hcy : MDifferentiableAt J 𝓘(ℝ, E') c (c.symm (c y)) := by
    rw [c.left_inv hy]
    exact mdifferentiableAt_baseSetChart _ β hy
  have hcsy : MDifferentiableAt 𝓘(ℝ, E') J c.symm (c y) :=
    mdifferentiableAt_baseSetChart_symm _ β (c.map_source hy)
  -- `ξ = ⟪η, ·⟫ ∘ D c(y)`, where `D c(y)` inverts `D c⁻¹(c y)`.
  refine ⟨toDual ℝ E' η ∘L mfderiv J 𝓘(ℝ, E') c (c.symm (c y)), ?_⟩
  apply (toDual ℝ E').injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext w
  exact congrArg (toDual ℝ E' η) (c.mfderiv_apply_mfderiv_symm_apply (c.map_source hy) hcy hcsy w)

variable (f) in
/-- **The wave front condition in charts.** If no covector `η` at `f x` in the wave front set of a
scalar distribution `T` on `Y` satisfies `η ∘ D f(x) = 0`, then the reading of `T` in the preferred
chart at `β` satisfies the Euclidean condition of `Distribution.pullback` for the reading of `f` in
the preferred charts at `α` and `β`. -/
theorem adjoint_fderiv_chartReadingMap_ne_zero {T : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0)
    (α : X) (β : Y) :
    ∀ z ∈ f.chartReadingDomain α β, ∀ η,
      (f.chartReadingMap α β z, η) ∈ (T.chartReading β).waveFrontSet →
        (fderiv ℝ (f.chartReadingMap α β) z).adjoint η ≠ 0 := by
  intro z hz η hη h0
  set c := scalarDensityChart I α
  set c' := scalarDensityChart J β
  obtain ⟨-, hη0, hns⟩ := Distribution.mem_waveFrontSet_iff.1 hη
  have hx : c.symm z ∈ c.source := c.map_target hz.1
  have hcx : c (c.symm z) = z := c.right_inv hz.1
  have hfx : f (c.symm z) ∈ c'.source := hz.2
  -- The covector `ξ` at `f x` read in `c'` as `η`, for `x = c⁻¹ z`.
  obtain ⟨ξ, hread⟩ := exists_toDual_symm_comp_mfderiv_scalarDensityChart_symm hfx η
  -- The transpose of the derivative of the reading of `f` sends `η` to `ξ ∘ D f(x)` read in `c`.
  rw [← hcx, ← hread, f.adjoint_fderiv_chartReadingMap_toDual_symm hx hfx ξ] at h0
  have hξf : ξ ∘L mfderiv I J f (c.symm z) = 0 :=
    (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff (contMDiffOn_baseSetChart _ α)
      (contMDiffOn_baseSetChart_symm _ α) hx).1 h0
  have hξ : ξ ≠ 0 := by
    rintro rfl
    exact hη0 (hread.symm.trans ((toDual ℝ E').symm.map_eq_zero_iff.2 (zero_comp _)))
  refine hT _ ξ (BundleTest.mem_waveFrontSet_iff.2 ⟨hξ, fun hs ↦ hns ?_⟩) hξf
  -- Microlocal smoothness of `T` at `ξ` is microlocal smoothness of its reading at `(c' (f x), η)`.
  exact hread ▸ BundleDistribution.isMicrolocallySmoothAt_chartReading hfx hs

end Admissible

end ContMDiffMap

/-! ### The pullback -/

namespace TauCeti.BundleDistribution

variable {E H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

section Submersion

variable [T2Space Y] {f : C^∞⟮I, X; J, Y⟯}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- **Submersions pull back every distribution.** If the differential of `f` is surjective at
every point, no nonzero covector `η` at `f x` satisfies `η ∘ D f(x) = 0`, so every scalar
distribution on `Y` satisfies the wave front condition of `TauCeti.BundleDistribution.pullback`. -/
theorem comp_mfderiv_ne_zero_of_surjective (hf : ∀ x, Surjective (mfderiv I J f x))
    (T : BundleDistribution J Y ℝ (Trivial Y ℝ)) :
    ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0 :=
  fun x η hη h0 ↦ (BundleTest.mem_waveFrontSet_iff.1 hη).1 <| ContinuousLinearMap.ext fun v ↦ by
    obtain ⟨w, rfl⟩ := hf x v
    exact DFunLike.congr_fun h0 w

end Submersion

section Pullback

variable [T2Space X] [T2Space Y] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] {f : C^∞⟮I, X; J, Y⟯} {T : BundleDistribution J Y ℝ (Trivial Y ℝ)}

variable (f T) in
/-- The chart distributions of the pullback of `T` along `f`: at `α`, the Euclidean pullback of the
reading of `T` at `f α` along the reading of `f` in the preferred charts at `α` and `f α`, scaled by
the ratio of the Haar constants of the models. -/
private def pullbackReading
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) (α : X) :
    𝓓'(f.chartReadingDomain α (f α), ℂ) :=
  ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
      Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
    (T.chartReading (f α)).pullback (f.chartReadingMap α (f α))
      (f.contDiffOn_chartReadingMap α (f α)) (f.mapsTo_chartReadingMap α (f α))
      (f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α))

omit [T2Space X] [T2Space Y] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] in
/-- A point `y` of the overlap of the preferred charts at `β` and `α`, in the domain of the reading
of `f` at `β` and `f β` and mapped by the chart transition into the domain of the reading at `α`
and `f α`, reads a point `x = c_β⁻¹ y` of the source of `c_α` with `f x` in the sources of the
preferred charts at `f β` and at `f α`. -/
private theorem mem_sources_of_mem_chartReadingDomain {α β : X} {y : E}
    (hy : y ∈ ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).source)
    (hyβ : y ∈ f.chartReadingDomain β (f β))
    (hyα : (scalarDensityChart I β).symm.trans (scalarDensityChart I α) y ∈
      f.chartReadingDomain α (f α)) :
    (scalarDensityChart I β).symm y ∈ (scalarDensityChart I α).source ∧
      f ((scalarDensityChart I β).symm y) ∈ (scalarDensityChart J (f β)).source ∧
      f ((scalarDensityChart I β).symm y) ∈ (scalarDensityChart J (f α)).source := by
  have hyc : (scalarDensityChart I β).symm y ∈ (scalarDensityChart I α).source := hy.2
  refine ⟨hyc, hyβ.2, ?_⟩
  have h : f ((scalarDensityChart I α).symm ((scalarDensityChart I β).symm.trans
      (scalarDensityChart I α) y)) ∈ (scalarDensityChart J (f α)).source := hyα.2
  rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    (scalarDensityChart I α).left_inv hyc] at h

omit [T2Space X] in
/-- The chart distributions of the pullback form a compatible family: on the overlap of two
preferred charts at `α` and `β`, the Euclidean pullbacks along the readings of `f` are related by
the chart transition. -/
private theorem isCompatibleChartFamily_pullbackReading
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    IsCompatibleChartFamily I (fun α ↦ f.chartReadingDomain α (f α))
      (pullbackReading f T hT) := by
  refine isCompatibleChartFamily_iff.2 fun α β B hB hBβ hBα ↦ ?_
  set cα := scalarDensityChart I α
  set cβ := scalarDensityChart I β
  set dα := scalarDensityChart J (f α)
  set dβ := scalarDensityChart J (f β)
  set κ := cβ.symm.trans cα
  set κ' := dβ.symm.trans dα
  have hκ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) α β
  have hκ' := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := J) (f α) (f β)
  have hpt (y : E) (hy : y ∈ B) : cβ.symm y ∈ cα.source ∧ f (cβ.symm y) ∈ dβ.source ∧
      f (cβ.symm y) ∈ dα.source :=
    mem_sources_of_mem_chartReadingDomain (hB hy) (hBβ hy) (hBα hy)
  -- The open set of the target of `dβ` read by `κ'` in the target of `dα`.
  let Ω'' : Opens E' := ⟨κ'.source, κ'.open_source⟩
  have hΩ'' : Ω'' ≤ ⟨dβ.target, dβ.open_target⟩ := fun _ hz ↦ hz.1
  have hΦB : MapsTo (f.chartReadingMap β (f β)) B Ω'' := fun y hy ↦
    (⟨dβ.map_source (hpt y hy).2.1, by simpa [dβ.left_inv (hpt y hy).2.1] using (hpt y hy).2.2⟩ :
      dβ (f (cβ.symm y)) ∈ κ'.source)
  have hBα' : (B : Set E) ≤ f.chartReadingDomain β (f α) := fun y hy ↦
    ⟨(hBβ hy).1, (hpt y hy).2.2⟩
  have hR : (Distribution.restrictCLM (T.chartReading (f β)) : 𝓓'(Ω'', ℂ)) =
      compCLMOfSubmersion volume volume κ' hκ'.1 (mapsTo_scalarDensityChart_symm_trans _ _)
        (fun _ hz ↦ surjective_fderiv_scalarDensityChart_symm_trans _ _ hz)
        (T.chartReading (f α)) := by
    rw [compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ'.1 hκ'.2 subset_rfl]
    exact restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph T (f α) (f β) subset_rfl
  -- On `B`, the reading of `f` at `β` and `f α` is the reading at `β` and `f β` followed by `κ'`,
  -- and the reading at `α` and `f α` preceded by `κ`.
  have hκ'Φ : EqOn (f.chartReadingMap β (f α)) (κ' ∘ f.chartReadingMap β (f β)) B :=
    fun y hy ↦ (congrArg dα (dβ.left_inv (hpt y hy).2.1)).symm
  have hΦκ : EqOn (f.chartReadingMap β (f α)) (f.chartReadingMap α (f α) ∘ κ) B :=
    fun y hy ↦ (congrArg (fun x ↦ dα (f x)) (cα.left_inv (hpt y hy).1)).symm
  have hh (y : E) (hy : y ∈ B) :=
    f.adjoint_fderiv_chartReadingMap_ne_zero hT β (f α) y (hBα' hy)
  simp only [pullbackReading, map_smul]
  congr 1
  rw [Distribution.restrictCLM_pullback _ _ hBβ, ← Distribution.pullback_restrictCLM _ hΩ'' hΦB,
    Distribution.pullback_congr_left hR,
    ← Distribution.pullback_eq_pullback_compCLMOfSubmersion _ _ _ _ _
      ((f.contDiffOn_chartReadingMap β (f α)).mono hBα')
      ((f.mapsTo_chartReadingMap β (f α)).mono_left hBα') hκ'Φ hh,
    Distribution.pullback_eq_compCLMOfSubmersion_pullback (f.contDiffOn_chartReadingMap α (f α))
      (f.mapsTo_chartReadingMap α (f α)) (hκ.1.mono hB) hBα
      (fun _ hy ↦ surjective_fderiv_scalarDensityChart_symm_trans _ _ (hB hy)) _ _ hΦκ,
    compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ.1 hκ.2 hB]
  exact Distribution.adjoint_fderiv_apply_ne_zero_compCLMOfSubmersion
    (((f.contDiffOn_chartReadingMap β (f β)).mono hBβ).differentiableOn (by simp)) hΦB hκ'.1
    (mapsTo_scalarDensityChart_symm_trans _ _)
    (fun _ hz ↦ surjective_fderiv_scalarDensityChart_symm_trans _ _ hz) hκ'Φ hh

omit [T2Space X] in
/-- The chart distributions of the pullback are real distributions. -/
private theorem mapCLM_conj_pullbackReading
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) (α : X) :
    Distribution.mapCLM Complex.conjCLE.toContinuousLinearMap (pullbackReading f T hT α) =
      pullbackReading f T hT α := by
  rw [pullbackReading, map_smul, Distribution.mapCLM_conj_pullback]
  exact congrArg _ (Distribution.pullback_congr_left (mapCLM_conj_chartReading T (f α)))

variable (T) in
/-- **The pullback of a scalar distribution along a smooth map** (Hörmander I, Theorem 8.2.4, and
§8.2 for manifolds). Let `f : X → Y` be smooth, and let `T` be a scalar distribution on `Y` such
that no covector `η ≠ 0` at a point `f x` of its wave front set satisfies `η ∘ D f(x) = 0`: the
wave front set of `T` does not meet the normal set of `f`. Then `f^* T` is the scalar distribution
on `X` whose reading in the preferred chart at each `α`, near the chart image of `α`, is the
Euclidean pullback `Distribution.pullback` of the reading of `T` in the preferred chart at `f α`
along the reading `c_{f α} ∘ f ∘ c_α⁻¹` of `f`, up to the constant ratio of the Haar measures in
which the preferred frames of the density lines of `X` and `Y` read densities
(`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`). These local pullbacks agree on
overlaps of charts, by the functoriality of the Euclidean pullback, and glue to `f^* T`
(`TauCeti.BundleDistribution.ofChartReadings`). -/
def pullback (f : C^∞⟮I, X; J, Y⟯)
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    BundleDistribution I X ℝ (Trivial X ℝ) :=
  ofChartReadings (fun α ↦ f.chartReadingDomain_le α (f α)) f.extChartAt_mem_chartReadingDomain
    (mapCLM_conj_pullbackReading hT) (isCompatibleChartFamily_pullbackReading hT)

/-- **The pullback in charts.** Near the chart image of `α`, the reading of `f^* T` in the
preferred chart at `α` is the Euclidean pullback of the reading of `T` in the preferred chart at
`f α` along the reading of `f`, scaled by the ratio of the constants `c_E` with
`μ_E = c_E • volume`, comparing the Haar measure `μ_E` of the basis `Module.finBasis ℝ E`, in which
the preferred frames of the density lines read densities, with the volume of `E`, in which
`Distribution.pullback` is normalized. -/
theorem restrictCLM_chartReading_pullback
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) (α : X) :
    (Distribution.restrictCLM ((T.pullback f hT).chartReading α) :
        𝓓'(f.chartReadingDomain α (f α), ℂ)) =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
        (T.chartReading (f α)).pullback (f.chartReadingMap α (f α))
          (f.contDiffOn_chartReadingMap α (f α)) (f.mapsTo_chartReadingMap α (f α))
          (f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α)) :=
  restrictCLM_chartReading_ofChartReadings (fun α ↦ f.chartReadingDomain_le α (f α))
    f.extChartAt_mem_chartReadingDomain (mapCLM_conj_pullbackReading hT)
    (isCompatibleChartFamily_pullbackReading hT) α

/-- **Uniqueness of the pullback.** A scalar distribution on `X` is `f^* T` exactly when its
readings in the preferred charts are given by
`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback` near the chart image of each
point. -/
theorem eq_pullback_iff
    {hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0}
    {S : BundleDistribution I X ℝ (Trivial X ℝ)} :
    S = T.pullback f hT ↔ ∀ α, (Distribution.restrictCLM (S.chartReading α) :
        𝓓'(f.chartReadingDomain α (f α), ℂ)) =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ) /
          Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) •
        (T.chartReading (f α)).pullback (f.chartReadingMap α (f α))
          (f.contDiffOn_chartReadingMap α (f α)) (f.mapsTo_chartReadingMap α (f α))
          (f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α)) :=
  eq_ofChartReadings_iff (fun α ↦ f.chartReadingDomain_le α (f α))
    f.extChartAt_mem_chartReadingDomain (mapCLM_conj_pullbackReading hT)
    (isCompatibleChartFamily_pullbackReading hT)

/-! ### Linearity -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A complex distribution multiplied by a real number `r`, as a real or as a complex scalar:
`Complex.coe_smul`, stated for the scalar actions on distributions so that it can rewrite. -/
private theorem ofReal_smul_eq_smul {Ω : Opens E} (r : ℝ) (S : 𝓓'(Ω, ℂ)) : (r : ℂ) • S = r • S :=
  Complex.coe_smul r S

/-- **Additivity of the pullback.** The wave front set of `S + T` lies in the union of those of
`S` and `T`, so it does not meet the normal set of `f` when neither of them does. -/
theorem pullback_add {S : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J S → η ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    (S + T).pullback f (fun x η hη ↦
      ((mem_union _ _ _).1 (mem_of_subset_of_mem (BundleTest.waveFrontSet_add_subset S T)
        hη)).elim (hS x η) (hT x η)) =
      S.pullback f hS + T.pullback f hT := by
  refine (eq_pullback_iff.2 fun α ↦ ?_).symm
  rw [chartReading_add, map_add, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_add S T (f α)),
    Distribution.pullback_add, smul_add]
  exact fun z hz η hη ↦ ((mem_union _ _ _).1 (mem_of_subset_of_mem
    (Distribution.waveFrontSet_add_subset _ _) hη)).elim
      (f.adjoint_fderiv_chartReadingMap_ne_zero hS α (f α) z hz η)
      (f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α) z hz η)

/-- **Homogeneity of the pullback.** -/
theorem pullback_smul (a : ℝ)
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    (a • T).pullback f (fun x η hη ↦
      hT x η (mem_of_subset_of_mem (BundleTest.waveFrontSet_smul_subset a T) hη)) =
      a • T.pullback f hT := by
  refine (eq_pullback_iff.2 fun α ↦ ?_).symm
  rw [chartReading_smul, ofReal_smul_eq_smul, map_smul, restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_smul a T (f α)), Distribution.pullback_smul,
    ofReal_smul_eq_smul, smul_comm]
  exact fun z hz η hη ↦ f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α) z hz η
    (mem_of_subset_of_mem (Distribution.waveFrontSet_smul_subset _ _) hη)

variable (f) in
/-- The pullback of the zero distribution is zero. -/
@[simp]
theorem pullback_zero :
    (0 : BundleDistribution J Y ℝ (Trivial Y ℝ)).pullback f
      (fun _ _ hη ↦ absurd (BundleTest.waveFrontSet_zero.subset hη) (notMem_empty _)) = 0 := by
  refine (eq_pullback_iff.2 fun α ↦ ?_).symm
  rw [chartReading_zero, map_zero, Distribution.pullback_congr_left (chartReading_zero (f α)),
    Distribution.pullback_zero]
  · exact (smul_zero (M := ℝ) (A := 𝓓'(f.chartReadingDomain α (f α), ℂ)) _).symm
  · exact fun _ _ _ hη ↦ absurd (Distribution.waveFrontSet_zero.subset hη) (notMem_empty _)

/-- The pullback commutes with negation. -/
theorem pullback_neg
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    (-T).pullback f (fun x η hη ↦ hT x η ((BundleTest.waveFrontSet_neg T).subset hη)) =
      -T.pullback f hT := by
  refine (eq_pullback_iff.2 fun α ↦ ?_).symm
  rw [chartReading_neg, map_neg, restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_neg T (f α)), Distribution.pullback_neg,
    smul_neg]
  exact fun z hz η hη ↦ f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α) z hz η
    ((Distribution.waveFrontSet_neg _).subset hη)

/-- The pullback commutes with subtraction. -/
theorem pullback_sub {S : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J S → η ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    (S - T).pullback f (fun x η hη ↦
      ((mem_union _ _ _).1 (mem_of_subset_of_mem (BundleTest.waveFrontSet_sub_subset S T)
        hη)).elim (hS x η) (hT x η)) =
      S.pullback f hS - T.pullback f hT := by
  refine (eq_pullback_iff.2 fun α ↦ ?_).symm
  rw [chartReading_sub, map_sub, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback,
    Distribution.pullback_congr_left (chartReading_sub S T (f α)),
    Distribution.pullback_sub _ _ (f.adjoint_fderiv_chartReadingMap_ne_zero hS α (f α))
      (f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α)), smul_sub]
  exact fun z hz η hη ↦ ((mem_union _ _ _).1 (mem_of_subset_of_mem
    (Distribution.waveFrontSet_sub_subset _ _) hη)).elim
      (f.adjoint_fderiv_chartReadingMap_ne_zero hS α (f α) z hz η)
      (f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α) z hz η)

/-! ### The wave front set of the pullback -/

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ξ ≠ 0` be
a covector at `x`. If `T` is microlocally smooth at every covector `η` at `f x` with
`η ∘ D f(x) = ξ`, then `f^* T` is microlocally smooth at `ξ`. -/
theorem isMicrolocallySmoothAt_pullback
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0)
    {x : X} {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : ∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ξ →
      BundleTest.IsMicrolocallySmoothAt T (f x) η) :
    BundleTest.IsMicrolocallySmoothAt (T.pullback f hT) x ξ := by
  set c := scalarDensityChart I x
  set d := scalarDensityChart J (f x)
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_baseSetChart _ x
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := contMDiffOn_baseSetChart_symm _ x
  have hx : x ∈ c.source := mem_baseSetChart_source _ x
  have hfx : f x ∈ d.source := mem_baseSetChart_source _ (f x)
  have hcx : c x ∈ f.chartReadingDomain x (f x) := by
    rw [show c x = extChartAt I x x from eqOn_baseSetChart_extChartAt _ x hx]
    exact f.extChartAt_mem_chartReadingDomain x
  -- Every component of the local representative of `f^* T` at `x` is a multiple of its reading,
  -- which near `c x` is a multiple of the Euclidean pullback of the reading of `T` at `f x`.
  refine (BundleTest.isMicrolocallySmoothAt_iff _ hc hcs (baseSetChart_source_subset _ x) hx
    ξ).2 fun v ↦ ?_
  rw [chartComponent_eq_smul_chartReading]
  refine IsMicrolocallySmoothAt.smul ?_ _
  rw [← isInvariantMicrolocalRegularity_isMicrolocallySmoothAt.restrictCLM_iff
    (f.chartReadingDomain_le x (f x)) hcx, restrictCLM_chartReading_pullback]
  refine IsMicrolocallySmoothAt.real_smul (Distribution.isMicrolocallySmoothAt_pullback _ _ _ hcx
    (mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hx).1 hξ) fun η hη ↦ ?_) _
  -- The covector `ζ` at `f x` read in `d` as `η` satisfies `ζ ∘ D f(x) = ξ`.
  obtain ⟨ζ, hread⟩ := ContMDiffMap.exists_toDual_symm_comp_mfderiv_scalarDensityChart_symm hfx η
  have hadj := f.adjoint_fderiv_chartReadingMap_toDual_symm hx hfx ζ
  rw [hread, hη] at hadj
  -- `ζ ∘ D f(x)` and `ξ` agree after `D c⁻¹(c x)`, which `D c(x)` inverts.
  have hinj := (toDual ℝ E).symm.injective hadj
  have hζ : ζ ∘L mfderiv I J f x = ξ := by
    ext v
    have hD := c.mfderiv_symm_apply_mfderiv_apply hx (mdifferentiableAt_baseSetChart _ x hx)
      (mdifferentiableAt_baseSetChart_symm _ x (c.map_source hx)) v
    exact ((congrArg ξ hD).symm.trans ((DFunLike.congr_fun hinj _).trans
      (congrArg (ζ ∘L mfderiv I J f x) hD))).symm
  have hs := isMicrolocallySmoothAt_chartReading hfx (h ζ hζ)
  rw [hread] at hs
  rwa [ContMDiffMap.chartReadingMap_apply, c.left_inv hx]

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector `ξ` at `x`
in the wave front set of `f^* T` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set
of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`. -/
theorem waveFrontSet_pullback_subset
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0) :
    BundleTest.waveFrontSet I (T.pullback f hT) ⊆
      {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
        TotalSpace.mk (f p.proj) η ∈ BundleTest.waveFrontSet J T ∧
          η ∘L mfderiv I J f p.proj = p.snd} := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hξ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hmem
  refine hns (isMicrolocallySmoothAt_pullback hT hξ fun η hη ↦ ?_)
  by_contra hs
  refine hmem ⟨η, BundleTest.mem_waveFrontSet_iff.2 ⟨?_, hs⟩, hη⟩
  intro h0
  dsimp only at h0
  exact hξ (by rw [← hη, h0, zero_comp])

/-! ### Agreement with the pullback of functions -/

/-- **Agreement with the pullback of functions.** For a continuous function `g` on `Y` whose
distribution satisfies the wave front condition of `TauCeti.BundleDistribution.pullback`, for
instance a smooth one, whose wave front set is empty
(`TauCeti.BundleDistribution.waveFrontSet_ofSection_eq_empty`), the pullback along `f` of the
distribution of `g` is the distribution of `g ∘ f`. -/
theorem pullback_ofSection [SigmaCompactSpace X] [SigmaCompactSpace Y] {g : Y → ℝ}
    (hg : Continuous g)
    (hT : ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J (ofSection J ℝ (W := Trivial Y ℝ) g) →
        η ∘L mfderiv I J f x ≠ 0) :
    (ofSection J ℝ (W := Trivial Y ℝ) g).pullback f hT =
      ofSection I ℝ (W := Trivial X ℝ) (g ∘ f) := by
  refine (eq_pullback_iff.2 fun α ↦ ?_).symm
  set c := scalarDensityChart I α
  set d := scalarDensityChart J (f α)
  set W := f.chartReadingDomain α (f α)
  set k := Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume
  set k' := Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume
  have hk' : (k' : ℂ) ≠ 0 := by
    simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Module.finBasis ℝ E').addHaar (volume : Measure E')).ne'
  -- The reading of `g` at `f α` is `k'` times the regular distribution of `F = g ∘ d⁻¹` for the
  -- volume of `E'`.
  set F : E' → ℂ := fun y ↦ (g (d.symm y) : ℂ)
  have hF : ContinuousOn F d.target :=
    Complex.continuous_ofReal.comp_continuousOn (hg.comp_continuousOn d.continuousOn_symm)
  have hR : (ofSection J ℝ (W := Trivial Y ℝ) g).chartReading (f α) =
      (k' : ℂ) • ofFun ⟨d.target, d.open_target⟩ F volume ⊤ := by
    rw [chartReading_ofSection (Continuous.locallyIntegrableSection J
        ((Trivial.homeomorphProd Y ℝ).symm.continuous.comp (continuous_id.prodMk hg))),
      Measure.isAddLeftInvariant_eq_smul (Module.finBasis ℝ E').addHaar volume, ENNReal.smul_def,
      ofFun_smul_measure, ofReal_smul_eq_smul]
  have hRF := hR ▸ f.adjoint_fderiv_chartReadingMap_ne_zero hT α (f α)
  have hFΦ : ∀ z ∈ W, ∀ η, (f.chartReadingMap α (f α) z, η) ∈
      (ofFun ⟨d.target, d.open_target⟩ F volume ⊤).waveFrontSet →
        (fderiv ℝ (f.chartReadingMap α (f α)) z).adjoint η ≠ 0 := fun z hz η hη ↦
    hRF z hz η ((waveFrontSet_smul hk' _).symm.subset hη)
  have hG : LocallyIntegrableOn (fun y ↦ ((g ∘ f) (c.symm y) : ℂ)) c.target
      (Module.finBasis ℝ E).addHaar :=
    (Complex.continuous_ofReal.comp_continuousOn ((hg.comp f.contMDiff.continuous).comp_continuousOn
      c.continuousOn_symm)).locallyIntegrableOn c.open_target.measurableSet
  rw [Distribution.pullback_congr_left hR (hT := hRF), pullback_smul_of_ne_zero _ _ hk',
    pullback_ofFun _ _ hF hFΦ, chartReading_ofSection (Continuous.locallyIntegrableSection I
      ((Trivial.homeomorphProd X ℝ).symm.continuous.comp
        (continuous_id.prodMk (hg.comp f.contMDiff.continuous)))),
    restrictCLM_ofFun (f.chartReadingDomain_le α (f α)) hG,
    Measure.isAddLeftInvariant_eq_smul (Module.finBasis ℝ E).addHaar volume,
    ENNReal.smul_def, ofFun_smul_measure, ofReal_smul_eq_smul, smul_smul,
    div_mul_cancel₀ _ (by exact_mod_cast hk')]
  -- On `W`, `F` read along `d ∘ f ∘ c⁻¹` is `g ∘ f` read along `c⁻¹`.
  refine congrArg _ (ofFun_congr_ae ((ae_restrict_iff' W.isOpen.measurableSet).2
    (Eventually.of_forall fun z hz ↦ ?_)))
  have hzd : f (c.symm z) ∈ d.source := hz.2
  simpa [F, ContMDiffMap.chartReadingMap_apply] using congrArg g (d.left_inv hzd).symm

end Pullback

end TauCeti.BundleDistribution
