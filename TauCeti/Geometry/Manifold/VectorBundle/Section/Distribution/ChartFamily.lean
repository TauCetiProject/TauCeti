/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.Density.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Scalar distributions on a manifold as compatible families of chart distributions

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`. A scalar distribution on `M` (`TauCeti.BundleDistribution I M ℝ (Bundle.Trivial M ℝ)`) is a
continuous linear functional on the test densities, the compactly supported smooth sections of the
density line `|Λ|`, written as the bundle `ℝ →L |Λ|` of scalar dual densities. Read in the
preferred chart `c_α` at a point `α` (`TauCeti.baseSetChart`), with the preferred frame of the
density line, which is the Lebesgue density of the same chart, it is a complex distribution
`T_α` on the chart target (`TauCeti.BundleDistribution.chartReading`): `T_α φ = T (φ |dc_α|)`.

Because the frame of `|Λ|` is the density of the chart, these readings transform like functions:
on the overlap of two preferred charts, `T_β = κ^* T_α` for the chart transition `κ = c_α ∘ c_β⁻¹`,
where `κ^*` is the pullback of distributions along a change of variables
(`Distribution.compCLMOfOpenPartialHomeomorph`), with no Jacobian factor
(`TauCeti.BundleDistribution.restrictCLM_chartReading`). The Jacobian is absorbed by the test
densities: a test density read in the chart `c_β` as `φ` is read in `c_α` as the pushforward
`κ_* φ = |det Dκ⁻¹| φ ∘ κ⁻¹` (`TauCeti.chartTestCLM_monoCLM_eq_chartTestCLM_pushforwardCLM`),
since the density frames of two charts differ by the absolute determinant of the transition
(`TauCeti.DensityBundle.trivializationAt_apply_eq_abs_det_mul`).

Conversely, this is how Hörmander defines distributions on a manifold (Hörmander I, §6.3): a
family of real distributions `S_α` on open subsets `W_α` of the preferred chart targets, with
`c_α α ∈ W_α`, which is compatible, `S_β = κ^* S_α` wherever both are defined, consists of the
readings of a unique scalar distribution on `M`
(`TauCeti.BundleDistribution.existsUnique_restrictCLM_chartReading_eq`,
`TauCeti.BundleDistribution.ofChartReadings`). Operations defined chart by chart on Euclidean
distributions and compatible with changes of variables, such as the pullback along smooth maps
under Hörmander's wave front condition, thereby define the same operations on a manifold.

## The argument

The glued distribution is built with `TauCeti.BundleTest.existsUnique_gluing`. At each point `p`,
a cutoff `ψ_p` equal to `1` near `p` and supported where `S_p` is defined turns `S_p` into a
functional on all test densities, `s ↦ Re S_p (ψ_p s read in c_p)`, using the chart localization
`Bundle.Trivialization.chartLocalizationCLM`. Two such functionals agree on the test densities
supported where both cutoffs are `1`: a test density supported in the domains of two charts is
the chart extension of a test function `φ` in the first and of `φ'` in the second, and the change
of chart for test densities gives `φ = κ_* φ'`, so `S_p φ = S_q φ'` by compatibility. The readings
of the glued distribution are then computed with a partition of unity subordinate to the sets
where the cutoffs are `1`.

## Main declarations

* `TauCeti.DensityBundle.trivializationAt_apply_eq_abs_det_mul`: the preferred frames of the
  density line at two points differ by the absolute determinant of the chart transition.
* `TauCeti.chartTestCLM_monoCLM_eq_chartTestCLM_pushforwardCLM`: the change of chart for test
  densities.
* `TauCeti.scalarDensityChart`, `TauCeti.chartDensityCLM`: the preferred chart at a point, and the
  test density `φ |dc_α|` of a test function on its target, with
  `TauCeti.chartDensityCLM_eq_chartDensityCLM_pushforwardCLM` (change of chart) and
  `TauCeti.exists_chartDensityCLM_eq` (test densities supported in a chart come from the chart).
* `TauCeti.BundleDistribution.chartReading`: the reading of a scalar distribution in the preferred
  chart at a point.
* `TauCeti.BundleDistribution.restrictCLM_chartReading`: the readings transform by pullback along
  the chart transitions, so they form a compatible family
  (`TauCeti.BundleDistribution.IsCompatibleChartFamily`).
* `TauCeti.BundleDistribution.ext_restrictCLM_chartReading`: a scalar distribution is determined by
  its readings near each point.
* `TauCeti.BundleDistribution.existsUnique_restrictCLM_chartReading_eq`,
  `TauCeti.BundleDistribution.ofChartReadings`: a compatible family of real chart distributions
  comes from a unique scalar distribution.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds as compatible families of chart distributions,
  and densities).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The preferred frames of the density line -/

/-- **The density frames of two charts differ by the Jacobian of the transition.** At a point `x`
of the chart domains at `α` and `β`, the coordinates of a density `d` in the preferred frames of
the density line at `α` and at `β` differ by the absolute determinant of the derivative of the
chart transition `ext_β ∘ ext_α⁻¹`. -/
theorem DensityBundle.trivializationAt_apply_eq_abs_det_mul [IsManifold I 1 M] {α β x : M}
    (hα : x ∈ (extChartAt I α).source) (hβ : x ∈ (extChartAt I β).source)
    (d : DensityBundle I M x) :
    (trivializationAt ℝ (DensityBundle I M) α ⟨x, d⟩).2 =
      |(fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (range I)
        (extChartAt I α x)).det| *
        (trivializationAt ℝ (DensityBundle I M) β ⟨x, d⟩).2 := by
  classical
  -- The chart coefficients of a density section only see its value at the point.
  let μ : (y : M) → DensityBundle I M y := Pi.single x d
  have h := RoughDensity.inChartAt_changeChart (I := I) μ (Module.finBasis ℝ E) hα hβ
  rw [RoughDensity.inChartAt_finBasis_eq_trivializationAt μ α ((extChartAt I α).map_source hα),
    RoughDensity.inChartAt_finBasis_eq_trivializationAt μ β ((extChartAt I β).map_source hβ),
    (extChartAt I α).left_inv hα, (extChartAt I β).left_inv hβ] at h
  simpa [μ] using h

variable [IsManifold I ∞ M]

/-- In the preferred frame at `α`, a scalar dual density `L : ℝ →L |Λ|` at a point of the chart
domain is read through its value `L 1`, read in the preferred frame of the density line. -/
theorem trivializationAt_scalarDensity_apply_one {α x : M} (hα : x ∈ (extChartAt I α).source)
    (L : Trivial M ℝ x →L[ℝ] DensityBundle I M x) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α
      ⟨x, L⟩).2 1 = (trivializationAt ℝ (DensityBundle I M) α ⟨x, L 1⟩).2 := by
  classical
  -- The paired densities in a chart only see the value of the section at the point.
  let φ : (y : M) → Trivial M ℝ y →L[ℝ] DensityBundle I M y := Pi.single x L
  have h := RoughDensity.inChartAt_pairing (G := ℝ) (W := Trivial M ℝ) φ (fun _ ↦ (1 : ℝ)) α
    ((extChartAt I α).map_source hα) (by simp)
  rw [RoughDensity.inChartAt_finBasis_eq_trivializationAt _ α ((extChartAt I α).map_source hα),
    (extChartAt I α).left_inv hα] at h
  simpa [φ] using h.symm

/-- The preferred frames of the scalar dual densities at `α` and `β` differ by the absolute
determinant of the derivative of the chart transition `ext_β ∘ ext_α⁻¹`. -/
theorem coordChangeL_scalarDensity_apply {α β x : M}
    (hα : x ∈ (extChartAt I α).source) (hβ : x ∈ (extChartAt I β).source) (w : ℝ →L[ℝ] ℝ) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).coordChangeL
      ℝ (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α) x w =
      |(fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (range I)
        (extChartAt I α x)).det| • w := by
  have hb (γ : M) (hγ : x ∈ (extChartAt I γ).source) : x ∈ (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) γ).baseSet := by
    rw [hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
      Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨by simp, by rwa [← extChartAt_source (I := I)]⟩
  ext
  rw [Trivialization.coordChangeL_apply _ _ ⟨hb β hβ, hb α hα⟩,
    trivializationAt_scalarDensity_apply_one hα,
    DensityBundle.trivializationAt_apply_eq_abs_det_mul hα hβ,
    ← trivializationAt_scalarDensity_apply_one hβ, Trivialization.apply_mk_symm _ (hb β hβ)]
  simp

/-! ### The change of chart for test densities -/

section Transition

variable [I.Boundaryless] [T2Space M]

variable {α β : M} {c c' : OpenPartialHomeomorph M E}
  (hct : c.source ⊆ (trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).baseSet)
  (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
  (hct' : c'.source ⊆ (trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).baseSet)
  (hcβ : ∀ x ∈ c'.source, c' x = extChartAt I β x)
  (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
  (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)

omit [T2Space M] in
include hct hcα hct' hcβ he he' in
/-- At a point `x` of the domains of `c` and `c'`, the frame of the scalar dual densities at `β`
is `|det Dκ(c' x)|⁻¹` times the frame at `α`, for the chart transition `κ = c ∘ c'⁻¹`. -/
private theorem symmL_scalarDensity_eq {x : M} (hx : x ∈ c.source) (hx' : x ∈ c'.source)
    (a : ℝ) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).symmL ℝ x
        (a • .id ℝ ℝ) =
      (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).symmL ℝ x
        ((|(fderiv ℝ (c'.symm.trans c) (c' x)).det|⁻¹ * a) • .id ℝ ℝ) := by
  have hκs : c' x ∈ (c'.symm.trans c).source := by
    simpa [c'.left_inv hx'] using ⟨c'.map_source hx', hx⟩
  have hκx : (c'.symm.trans c) (c' x) = c x := by simp [c'.left_inv hx']
  have hxα : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact (source_subset_of_subset_baseSet (G := ℝ) (W := Trivial M ℝ) c hct hx).1
  have hxβ : x ∈ (extChartAt I β).source := by
    rw [extChartAt_source]
    exact (source_subset_of_subset_baseSet (G := ℝ) (W := Trivial M ℝ) c' hct' hx').1
  -- Near `c x`, the transition `ext_β ∘ ext_α⁻¹` is the inverse of `κ`.
  have hD : fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (range I)
      (extChartAt I α x) = fderiv ℝ (c'.symm.trans c).symm ((c'.symm.trans c) (c' x)) := by
    rw [I.range_eq_univ, fderivWithin_univ, hκx, hcα x hx]
    refine (eventuallyEq_of_mem ((c'.symm.trans c).open_target.mem_nhds
      (by rw [← hcα x hx, ← hκx]; exact (c'.symm.trans c).map_source hκs))
      fun z hz ↦ ?_).fderiv_eq
    rw [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hz
    simp only [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.symm_symm,
      Function.comp_apply]
    rw [hcβ _ hz.2, symm_eq_extChartAt_symm (G := ℝ) (W := Trivial M ℝ) c hct hcα hz.1]
  rw [← Trivialization.symmL_coordChangeL (e := trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α) _ (𝕜 := ℝ) ⟨hct' hx', hct hx⟩,
    coordChangeL_scalarDensity_apply hxα hxβ, hD,
    (c'.symm.trans c).det_fderiv_symm_apply_of_contDiffOn he he' (by simp) hκs, abs_inv,
    smul_smul]

include hcα hcβ in
/-- **The change of chart for test densities.** Let `c` and `c'` be smooth charts agreeing with the
extended charts at `α` and at `β` on their sources, which lie over the preferred frames of the
scalar dual densities at `α` and at `β`. A test function `φ` supported in the source of the chart
transition `κ = c ∘ c'⁻¹`, extended to a test density through `c'` and the frame at `β`, is the
extension through `c` and the frame at `α` of its pushforward `κ_* φ = |det Dκ⁻¹| φ ∘ κ⁻¹`
(`TestFunction.pushforwardCLM`). -/
theorem chartTestCLM_monoCLM_eq_chartTestCLM_pushforwardCLM
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E)) (φ : 𝓓(B, ℝ)) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).chartTestCLM
        c' hc' hct' (TestFunction.postcompCLM (toSpanSingleton ℝ (.id ℝ ℝ))
          (TestFunction.monoCLM ℝ φ)) =
      (trivializationAt (ℝ →L[ℝ] ℝ)
        (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartTestCLM
        c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ (.id ℝ ℝ))
          (TestFunction.pushforwardCLM (c'.symm.trans c) he he' hB hBc φ)) := by
  have hφ (y : E) (hy : y ∉ (B : Set E)) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)
  have hmono : ⇑(TestFunction.monoCLM ℝ φ : 𝓓(⟨c'.target, c'.open_target⟩, ℝ)) = φ := by
    simp [show B ≤ ⟨c'.target, c'.open_target⟩ from fun _ hy ↦ (hB hy).1]
  refine BundleTest.ext fun x ↦ ?_
  by_cases hx' : x ∈ c'.source
  · rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx']
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply, hmono]
    by_cases hx : x ∈ c.source
    · -- On the overlap, the frames differ by the Jacobian `|det Dκ|`, absorbed by `κ_* φ`.
      rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx]
      have hκs : c' x ∈ (c'.symm.trans c).source := by
        simpa [c'.left_inv hx'] using ⟨c'.map_source hx', hx⟩
      have hκx : (c'.symm.trans c) (c' x) = c x := by simp [c'.left_inv hx']
      simp only [TestFunction.postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply]
      rw [← hκx, TestFunction.pushforwardCLM_apply_of_mem_source _ hκs,
        symmL_scalarDensity_eq hct hcα hct' hcβ he he' hx hx', smul_eq_mul]
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx]
      have hB' : c' x ∉ (B : Set E) := fun h ↦ hx (by simpa [c'.left_inv hx'] using (hB h).2)
      simp [hφ _ hB']
  · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx']
    by_cases hx : x ∈ c.source
    · rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx]
      have hκt : c x ∉ (c'.symm.trans c).target := fun h ↦ hx' (by simpa [c.left_inv hx] using h.2)
      rw [TestFunction.postcompCLM_apply, Function.comp_apply,
        TestFunction.pushforwardCLM_apply_of_notMem _ hκt]
      simp
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

end Transition

end TauCeti

/-! ### Readings of scalar distributions in preferred charts -/

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The **preferred chart for scalar test densities** at `α`: the extended chart at `α`, restricted
to the base set of the preferred frame of the scalar dual densities `ℝ →L |Λ|`, which is the chart
domain at `α`. It is an open partial homeomorphism onto an open subset of the model space. -/
abbrev scalarDensityChart (α : M) : OpenPartialHomeomorph M E :=
  baseSetChart (ℝ →L[ℝ] ℝ) I (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α

/-- The chart transitions between preferred charts are smooth with smooth inverses. -/
theorem contDiffOn_scalarDensityChart_symm_trans (α β : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((scalarDensityChart I β).symm.trans (scalarDensityChart I α))
        ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).symm
        ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).target :=
  OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn
    (contMDiffOn_baseSetChart _ β) (contMDiffOn_baseSetChart_symm _ β)
    (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α)

/-- The chart transition `c_α ∘ c_β⁻¹` maps its source into the target of `c_α`. -/
theorem mapsTo_scalarDensityChart_symm_trans (α β : M) :
    MapsTo ((scalarDensityChart I β).symm.trans (scalarDensityChart I α))
      ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).source
      (⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ : Opens E) :=
  fun _ hy ↦ (((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).map_source hy).1

/-! ### Test densities supported in a preferred chart -/

section ChartDensity

variable [T2Space M] {α : M} {W : Opens E}

variable (I W) in
/-- The test density `φ |dc_α|` of a test function `φ` on an open subset `W` of the target of the
preferred chart `c_α`: `φ` is read through the chart, and multiplied by the preferred frame of the
density line at `α`, the Lebesgue density `|dc_α|` of the chart. It is zero unless `W` lies in the
chart target. -/
def chartDensityCLM (α : M) : 𝓓(W, ℝ) →L[ℝ] DualDensityTest I M ℝ (Trivial M ℝ) :=
  (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartTestCLM
      (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α) ∘L
    TestFunction.postcompCLM (toSpanSingleton ℝ (.id ℝ ℝ)) ∘L TestFunction.monoCLM ℝ

/-- Test functions on `W` are determined by their test densities. -/
theorem chartDensityCLM_injective
    (hW : W ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩) :
    Injective (chartDensityCLM I W α) := by
  intro φ ψ h
  simp only [chartDensityCLM, ContinuousLinearMap.comp_apply] at h
  -- The values of the extended tests at `y` are `φ y • 1` and `ψ y • 1`.
  have h' := congrArg DFunLike.coe (Trivialization.chartTestCLM_injective _ _ _ _ h)
  ext y
  simpa [TestFunction.coe_monoCLM_of_le le_rfl hW] using congr($h' y 1)

/-- The support of the test density `φ |dc_α|` is the image under `c_α⁻¹` of the support of `φ`. -/
theorem tsupport_chartDensityCLM
    (hW : W ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩)
    (φ : 𝓓(W, ℝ)) :
    closure {x | chartDensityCLM I W α φ x ≠ 0} = (scalarDensityChart I α).symm '' tsupport φ := by
  have h := Trivialization.tsupport_chartTestSection (n := ⊤)
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α)
    (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α)
    (TestFunction.postcompCLM (toSpanSingleton ℝ (.id ℝ ℝ)) (TestFunction.monoCLM ℝ φ))
  rw [ContMDiffSection.tsupport_def] at h
  rw [chartDensityCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.coe_chartTestCLM, h, tsupport, tsupport]
  have hid : ContinuousLinearMap.id ℝ ℝ ≠ 0 := fun h ↦ by simpa using congr($h 1)
  congr 2
  ext y
  simp [TestFunction.coe_monoCLM_of_le le_rfl hW, hid]

/-- **Change of chart for test densities.** On an open set `B` of the source of the chart
transition `κ = c_α ∘ c_β⁻¹`, the test density of `φ` in the chart at `β` is the test density of
its pushforward `κ_* φ = |det Dκ⁻¹| φ ∘ κ⁻¹` in the chart at `α`. -/
theorem chartDensityCLM_eq_chartDensityCLM_pushforwardCLM {α β : M} {B : Opens E}
    (hB : (B : Set E) ⊆ ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).source)
    (hW : W ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩)
    (hBW : MapsTo ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)) B W)
    (φ : 𝓓(B, ℝ)) :
    chartDensityCLM I B β φ = chartDensityCLM I W α
      (TestFunction.pushforwardCLM ((scalarDensityChart I β).symm.trans (scalarDensityChart I α))
        (contDiffOn_scalarDensityChart_symm_trans α β).1
        (contDiffOn_scalarDensityChart_symm_trans α β).2 hB hBW φ) := by
  simp only [chartDensityCLM, ContinuousLinearMap.comp_apply]
  rw [chartTestCLM_monoCLM_eq_chartTestCLM_pushforwardCLM (baseSetChart_source_subset _ α)
    (eqOn_baseSetChart_extChartAt _ α) (baseSetChart_source_subset _ β)
    (eqOn_baseSetChart_extChartAt _ β) (contDiffOn_scalarDensityChart_symm_trans α β).1
    (contDiffOn_scalarDensityChart_symm_trans α β).2 (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart _ β) hB ((mapsTo_scalarDensityChart_symm_trans α β).mono_left hB)]
  congr 2
  ext y
  rw [TestFunction.coe_monoCLM_of_le le_rfl hW, TestFunction.coe_pushforwardCLM,
    TestFunction.coe_pushforwardCLM]

/-- **Test densities supported in a preferred chart.** For a compact set `K` in the part of the
source of the preferred chart `c_α` that the chart maps into `W`, there are an open neighbourhood
`N` of `K` and a continuous linear map `Φ` from test densities to test functions on `W` such that
every test density `s` supported in `N` is the test density `Φ s |dc_α|`. The map `Φ` reads `s` in
the chart after multiplication by a cutoff equal to `1` on `N`. -/
theorem exists_chartDensityCLM_eq (α : M)
    (hW : W ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩)
    {K : Set M} (hK : IsCompact K)
    (hKW : K ⊆ (scalarDensityChart I α).source ∩ scalarDensityChart I α ⁻¹' W) :
    ∃ N : Set M, IsOpen N ∧ K ⊆ N ∧
      ∃ Φ : DualDensityTest I M ℝ (Trivial M ℝ) →L[ℝ] 𝓓(W, ℝ),
        ∀ s : DualDensityTest I M ℝ (Trivial M ℝ), closure {x | s x ≠ 0} ⊆ N →
          chartDensityCLM I W α (Φ s) = s := by
  set c := scalarDensityChart I α
  -- A cutoff `ψ` equal to `1` on an open neighbourhood `N` of `K`, with compact support over `W`.
  obtain ⟨ψ, hψ, hψ1, hψK, hψU, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset I (c.isOpen_inter_preimage W.isOpen) hKW
  obtain ⟨N, hNo, hKN, hN1⟩ := mem_nhdsSet_iff_exists.1 hψ1
  set ψ' : C^∞⟮I, M; ℝ⟯ := ⟨ψ, hψ⟩ with hψ'
  have hψc : tsupport ψ' ⊆ c.source := hψU.trans inter_subset_left
  let L : Compacts E := ⟨c '' tsupport ψ', hψK.isCompact.image_of_continuousOn
    (c.continuousOn.mono hψc)⟩
  have hL : (L : Set E) ⊆ c.target := image_subset_iff.2 fun _ hz ↦ c.map_source (hψc hz)
  have hLW : (L : Set E) ⊆ W := image_subset_iff.2 fun _ hz ↦ (hψU hz).2
  set t := trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α
  set Ψ := t.chartLocalizationCLM c (contMDiffOn_baseSetChart_symm _ α)
    (baseSetChart_source_subset _ α) ψ' L hL (mapsTo_image _ _)
  refine ⟨N, hNo, hKN, TestFunction.ofSupportedInCLM ℝ hLW ∘L
    ContDiffMapSupportedIn.postcompCLM (apply ℝ ℝ 1) ∘L Ψ, fun s hs ↦ ?_⟩
  -- `s` is the chart extension of its chart localization along `ψ`, which is `1` near `supp s`.
  have hs' : t.chartTestCLM c (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α)
      (TestFunction.ofSupportedIn hL (Ψ s)) = s := by
    refine BundleTest.ext fun z ↦ ?_
    rw [Trivialization.coe_chartTestCLM, Trivialization.chartLocalizationCLM_apply,
      Trivialization.chartTestSection_chartLocalization _ _ _ _ _ _ _ _
        (contMDiffOn_baseSetChart _ α) hψc, ContMDiffSection.smul_apply]
    by_cases hz : z ∈ closure {x | s x ≠ 0}
    · rw [hψ', ContMDiffMap.coeFn_mk, hN1 (hs hz), one_smul]
    · rw [Bundle.apply_eq_zero_of_notMem_closure hz, smul_zero]
  refine Eq.trans ?_ hs'
  rw [chartDensityCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  congr 1
  ext y
  simp [TestFunction.coe_monoCLM_of_le le_rfl hW]

end ChartDensity

end TauCeti

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The **reading** of a scalar distribution `T` in the preferred chart `c_α` at `α`
(`TauCeti.scalarDensityChart`): the complex distribution `φ ↦ T (φ |dc_α|)` on the chart target,
where the test function `φ` is extended to a test density through the chart and the preferred
frame of the density line, the Lebesgue density `|dc_α|` of the chart. It is the component along
`1` of the local representative of `T` (`Bundle.Trivialization.chartComponent`). -/
def chartReading (T : BundleDistribution I M ℝ (Trivial M ℝ)) (α : M) :
    𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ) :=
  (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartComponent
    (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α) T
    (.id ℝ ℝ)

/-- The reading of `T` pairs a test function `φ` with `T` at the test density `φ |dc_α|`. -/
theorem chartReading_apply (T : BundleDistribution I M ℝ (Trivial M ℝ)) (α : M)
    (φ : 𝓓(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℝ)) :
    T.chartReading α φ = (T ((trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartTestCLM (scalarDensityChart I α)
        (contMDiffOn_baseSetChart _ α) (baseSetChart_source_subset _ α)
        (TestFunction.postcompCLM (toSpanSingleton ℝ (.id ℝ ℝ)) φ)) : ℂ) :=
  Trivialization.chartComponent_apply _ _ _ _ T _ φ

/-- The readings of a scalar distribution are real distributions: complex conjugation fixes
them. -/
@[simp]
theorem mapCLM_conj_chartReading (T : BundleDistribution I M ℝ (Trivial M ℝ)) (α : M) :
    mapCLM Complex.conjCLE.toContinuousLinearMap (T.chartReading α) = T.chartReading α :=
  Trivialization.mapCLM_conj_chartComponent _ _ _ _ T _

/-- **The readings of a scalar distribution transform like functions**: on an open set `B` of the
overlap of the preferred charts at `α` and `β`, the reading at `β` is the pullback of the reading at
`α` along the chart transition `κ = c_α ∘ c_β⁻¹`, `T_β = κ^* T_α`, with no Jacobian factor. -/
theorem restrictCLM_chartReading (T : BundleDistribution I M ℝ (Trivial M ℝ)) (α β : M)
    {B : Opens E}
    (hB : (B : Set E) ⊆ ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).source) :
    (Distribution.restrictCLM (T.chartReading β) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph ((scalarDensityChart I β).symm.trans (scalarDensityChart I α))
        (contDiffOn_scalarDensityChart_symm_trans α β).1
        (contDiffOn_scalarDensityChart_symm_trans α β).2 hB
        ((mapsTo_scalarDensityChart_symm_trans α β).mono_left hB) (T.chartReading α) := by
  ext φ
  rw [Distribution.restrictCLM_apply, compCLMOfOpenPartialHomeomorph_apply, chartReading_apply,
    chartReading_apply, chartTestCLM_monoCLM_eq_chartTestCLM_pushforwardCLM
      (baseSetChart_source_subset _ α) (eqOn_baseSetChart_extChartAt _ α)
      (baseSetChart_source_subset _ β) (eqOn_baseSetChart_extChartAt _ β)]

/-- Restricted to an open subset `W` of the chart target, the reading at `α` pairs a test function
`φ` on `W` with `T` at its test density `φ |dc_α|`. -/
theorem restrictCLM_chartReading_apply (T : BundleDistribution I M ℝ (Trivial M ℝ)) (α : M)
    {W : Opens E} (φ : 𝓓(W, ℝ)) :
    (Distribution.restrictCLM (T.chartReading α) : 𝓓'(W, ℂ)) φ =
      (T (chartDensityCLM I W α φ) : ℂ) := by
  rw [Distribution.restrictCLM_apply, chartReading_apply, chartDensityCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-! ### Gluing compatible chart distributions -/

variable (I) in
/-- A family of complex distributions `S α` on open subsets `W α` of the targets of the preferred
charts `c_α` is **compatible** when, wherever two of them are defined, `S β` is the pullback
`κ^* S α` along the chart transition `κ = c_α ∘ c_β⁻¹`: on every open set `B ≤ W β` of the source of
`κ` mapped by `κ` into `W α`, the restriction of `S β` to `B` is `κ^* S α`. The readings of a scalar
distribution form such a family (`TauCeti.BundleDistribution.isCompatibleChartFamily_chartReading`).
-/
def IsCompatibleChartFamily (W : M → Opens E) (S : ∀ α, 𝓓'(W α, ℂ)) : Prop :=
  ∀ α β (B : Opens E)
    (hB : (B : Set E) ⊆ ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)).source),
    B ≤ W β → ∀ hBα : MapsTo ((scalarDensityChart I β).symm.trans (scalarDensityChart I α)) B (W α),
      (Distribution.restrictCLM (S β) : 𝓓'(B, ℂ)) =
        compCLMOfOpenPartialHomeomorph
          ((scalarDensityChart I β).symm.trans (scalarDensityChart I α))
          (contDiffOn_scalarDensityChart_symm_trans α β).1
          (contDiffOn_scalarDensityChart_symm_trans α β).2 hB hBα (S α)

/-- The readings of a scalar distribution in the preferred charts form a compatible family. -/
theorem isCompatibleChartFamily_chartReading (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    IsCompatibleChartFamily I (fun α ↦ ⟨(scalarDensityChart I α).target,
      (scalarDensityChart I α).open_target⟩) T.chartReading := fun α β _ hB _ _ ↦
  restrictCLM_chartReading T α β hB

section Gluing

variable {W : M → Opens E}
  (hW : ∀ α, W α ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩)
  {S : ∀ α, 𝓓'(W α, ℂ)}

include hW in
/-- Compatible chart distributions take the same value on test functions with the same test
density. -/
private theorem apply_eq_apply_of_chartDensityCLM_eq
    (hS : IsCompatibleChartFamily I W S)
    {α β : M} {φ : 𝓓(W α, ℝ)} {φ' : 𝓓(W β, ℝ)}
    (h : chartDensityCLM I (W α) α φ = chartDensityCLM I (W β) β φ') : S α φ = S β φ' := by
  set κ := (scalarDensityChart I β).symm.trans (scalarDensityChart I α)
  -- The support of `φ'` lies in the open set `B` of the chart target at `β` read by `κ` in `W α`.
  let B : Opens E := ⟨W β ∩ (κ.source ∩ κ ⁻¹' W α),
    (W β).isOpen.inter (κ.isOpen_inter_preimage (W α).isOpen)⟩
  have hφ'B : tsupport φ' ⊆ B := by
    intro y hy
    have hyβ := hW β (φ'.tsupport_subset hy)
    have hx : (scalarDensityChart I β).symm y ∈
        closure {x | chartDensityCLM I (W α) α φ x ≠ 0} := by
      rw [h, tsupport_chartDensityCLM (hW β)]
      exact mem_image_of_mem _ hy
    rw [tsupport_chartDensityCLM (hW α)] at hx
    obtain ⟨z, hz, hzy⟩ := hx
    have hzα := hW α (φ.tsupport_subset hz)
    have hxα : (scalarDensityChart I β).symm y ∈ (scalarDensityChart I α).source :=
      hzy ▸ (scalarDensityChart I α).map_target hzα
    refine ⟨φ'.tsupport_subset hy, ⟨hyβ, hxα⟩, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hzy,
      (scalarDensityChart I α).right_inv hzα]
    exact φ.tsupport_subset hz
  have hBβ : B ≤ W β := fun _ hy ↦ hy.1
  have hBκ : (B : Set E) ⊆ κ.source := fun _ hy ↦ hy.2.1
  have hBα : MapsTo κ B (W α) := fun _ hy ↦ hy.2.2
  obtain ⟨φB, rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset hBβ hφ'B
  -- `κ_* φB` has the test density of `φB`, which is that of `φ`.
  have hpush : TestFunction.pushforwardCLM κ (contDiffOn_scalarDensityChart_symm_trans α β).1
      (contDiffOn_scalarDensityChart_symm_trans α β).2 hBκ hBα φB = φ := by
    refine chartDensityCLM_injective (hW α) ?_
    rw [← chartDensityCLM_eq_chartDensityCLM_pushforwardCLM hBκ (hW α), h, chartDensityCLM,
      chartDensityCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 2
    ext y
    rw [TestFunction.coe_monoCLM_of_le le_rfl ((hBβ).trans (hW β)),
      TestFunction.coe_monoCLM_of_le le_rfl (hW β), TestFunction.coe_monoCLM_of_le le_rfl hBβ]
  rw [← hpush, ← compCLMOfOpenPartialHomeomorph_apply, ← hS α β B hBκ hBβ hBα,
    Distribution.restrictCLM_apply]

include hW in
/-- **A scalar distribution is determined by its readings near each point**: if the readings of
`T` and `T'` in every preferred chart `c_α` agree on an open set `W α` containing `c_α α`, then
`T = T'`. -/
theorem ext_restrictCLM_chartReading (hα : ∀ α, extChartAt I α α ∈ W α)
    {T T' : BundleDistribution I M ℝ (Trivial M ℝ)}
    (h : ∀ α, (Distribution.restrictCLM (T.chartReading α) : 𝓓'(W α, ℂ)) =
      Distribution.restrictCLM (T'.chartReading α)) :
    T = T' := by
  -- On test densities supported in the part `O α` of the chart domain read in `W α`, both are read
  -- from the same chart distribution.
  refine BundleTest.eq_of_forall_tsupport_subset (U := fun α ↦
    ⟨_, (scalarDensityChart I α).isOpen_inter_preimage (W α).isOpen⟩)
    (eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, mem_baseSetChart_source _ x, by
      rw [mem_preimage, coe_baseSetChart]; exact hα x⟩) fun α s hs ↦ ?_
  obtain ⟨N, -, hsN, Ψ, hΨ⟩ := exists_chartDensityCLM_eq α (hW α) s.isCompact_tsupport hs
  have h' := congr($(h α) (Ψ s))
  rw [restrictCLM_chartReading_apply, restrictCLM_chartReading_apply, hΨ s hsN] at h'
  exact Complex.ofReal_injective h'

include hW in
/-- If, near each point `p`, `T` is read from the real chart distribution `S p` through maps `Φ p`
inverting the test densities on test densities supported in `N p`, then the readings of `T` are the
`S α`. -/
private theorem restrictCLM_chartReading_eq_of_forall
    (hreal : ∀ α, mapCLM Complex.conjCLE.toContinuousLinearMap (S α) = S α)
    (hS : IsCompatibleChartFamily I W S) {N : M → Set M} (hNo : ∀ p, IsOpen (N p))
    (hpN : ∀ p, p ∈ N p) {Φ : ∀ p, DualDensityTest I M ℝ (Trivial M ℝ) →L[ℝ] 𝓓(W p, ℝ)}
    (hΦ : ∀ p s, closure {x | s x ≠ 0} ⊆ N p → chartDensityCLM I (W p) p (Φ p s) = s)
    {T : BundleDistribution I M ℝ (Trivial M ℝ)}
    (hT : ∀ p s, closure {x | s x ≠ 0} ⊆ N p → T s = (S p (Φ p s)).re) (α : M) :
    (Distribution.restrictCLM (T.chartReading α) : 𝓓'(W α, ℂ)) = S α := by
  ext φ
  rw [restrictCLM_chartReading_apply]
  set s := chartDensityCLM I (W α) α φ
  -- `s` is supported in the part of the chart domain at `α` read in `W α`.
  have hsO : closure {x | s x ≠ 0} ⊆
      (scalarDensityChart I α).source ∩ scalarDensityChart I α ⁻¹' W α := by
    rw [tsupport_chartDensityCLM (hW α)]
    rintro _ ⟨z, hz, rfl⟩
    have hzα := hW α (φ.tsupport_subset hz)
    exact ⟨(scalarDensityChart I α).map_target hzα, by
      rw [mem_preimage, (scalarDensityChart I α).right_inv hzα]; exact φ.tsupport_subset hz⟩
  obtain ⟨N', -, hsN', Ψ, hΨ⟩ := exists_chartDensityCLM_eq α (hW α) s.isCompact_tsupport hsO
  have hΨφ : Ψ s = φ := chartDensityCLM_injective (hW α) (hΨ s hsN')
  -- Split `s` with a partition of unity subordinate to the sets `N p`.
  obtain ⟨n, χ, j, hχ, hsum⟩ := s.isCompact_tsupport.exists_finite_smooth_sum_eq_one_subordinate
    I hNo fun x _ ↦ mem_iUnion.2 ⟨x, hpN x⟩
  have hs : ∑ k, BundleTest.smulLeftCLM (χ k) s = s :=
    BundleTest.sum_smulLeftCLM_eq_self Finset.univ hsum
  conv_lhs => rw [← hs, map_sum, Complex.ofReal_sum]
  conv_rhs => rw [← hΨφ, ← hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hχN : closure {x | BundleTest.smulLeftCLM (χ k) s x ≠ 0} ⊆ N (j k) :=
    fun x hx ↦ hχ k (BundleTest.tsupport_smulLeftCLM_subset _ _ hx).1
  have hχs : closure {x | BundleTest.smulLeftCLM (χ k) s x ≠ 0} ⊆ N' :=
    fun x hx ↦ hsN' (BundleTest.tsupport_smulLeftCLM_subset _ _ hx).2
  have h := congr($(hreal α) (Ψ (BundleTest.smulLeftCLM (χ k) s)))
  rw [mapCLM_apply] at h
  rw [hT _ _ hχN, apply_eq_apply_of_chartDensityCLM_eq hW hS
    ((hΦ _ _ hχN).trans (hΨ _ hχs).symm), Complex.conj_eq_iff_re.1 h]

include hW in
/-- **Hörmander's chart description of distributions on a manifold.** Let `S α` be real
distributions on open subsets `W α` of the targets of the preferred charts `c_α`, with
`c_α α ∈ W α`, which are compatible: wherever both are defined, `S β` is the pullback `κ^* S α`
along the chart transition `κ = c_α ∘ c_β⁻¹`. Then there is a unique scalar distribution `T` on `M`
whose reading in every preferred chart restricts to `S α` on `W α`. -/
theorem existsUnique_restrictCLM_chartReading_eq (hα : ∀ α, extChartAt I α α ∈ W α)
    (hreal : ∀ α, mapCLM Complex.conjCLE.toContinuousLinearMap (S α) = S α)
    (hS : IsCompatibleChartFamily I W S) :
    ∃! T : BundleDistribution I M ℝ (Trivial M ℝ),
      ∀ α, (Distribution.restrictCLM (T.chartReading α) : 𝓓'(W α, ℂ)) = S α := by
  -- At each point `p`, a cutoff turns `S p` into a functional `T₀ p` on all test densities.
  choose N hNo hpN Φ hΦ using fun p : M ↦ exists_chartDensityCLM_eq p (hW p) isCompact_singleton
    (singleton_subset_iff.2 ⟨mem_baseSetChart_source _ p, by
      rw [mem_preimage, coe_baseSetChart]; exact hα p⟩)
  let T₀ (p : M) : DualDensityTest I M ℝ (Trivial M ℝ) →L_c[ℝ] ℝ :=
    { toFun := fun s ↦ (S p (Φ p s)).re
      map_add' := fun s s' ↦ by simp
      map_smul' := fun a s ↦ by simp
      cont := Complex.continuous_re.comp ((S p).continuous.comp (Φ p).continuous) }
  have hU : ⨆ p, (⟨N p, hNo p⟩ : Opens M) = ⊤ :=
    eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hpN x (mem_singleton x)⟩
  -- The functionals `T₀ p` are compatible, so they glue.
  have hcompat (p q : M) (s : DualDensityTest I M ℝ (Trivial M ℝ))
      (hs : closure {x | s x ≠ 0} ⊆ N p ∩ N q) : T₀ p s = T₀ q s :=
    congrArg Complex.re (apply_eq_apply_of_chartDensityCLM_eq hW hS
      ((hΦ p s (hs.trans inter_subset_left)).trans (hΦ q s (hs.trans inter_subset_right)).symm))
  have hread := restrictCLM_chartReading_eq_of_forall hW hreal hS hNo
    (fun p ↦ hpN p (mem_singleton p)) hΦ
    fun p _ hs ↦ BundleTest.glue_apply_of_tsupport_subset hU hcompat p hs
  exact ⟨BundleTest.glue hU hcompat, hread, fun T hT ↦
    ext_restrictCLM_chartReading hW hα fun α ↦ (hT α).trans (hread α).symm⟩

variable (hα : ∀ α, extChartAt I α α ∈ W α)
  (hreal : ∀ α, mapCLM Complex.conjCLE.toContinuousLinearMap (S α) = S α)
  (hS : IsCompatibleChartFamily I W S)

/-- The scalar distribution on `M` with the compatible readings `S α` on `W α`
(`TauCeti.BundleDistribution.existsUnique_restrictCLM_chartReading_eq`). -/
def ofChartReadings : BundleDistribution I M ℝ (Trivial M ℝ) :=
  (existsUnique_restrictCLM_chartReading_eq hW hα hreal hS).exists.choose

/-- The reading of `ofChartReadings` in the preferred chart at `α` restricts to `S α` on `W α`. -/
@[simp]
theorem restrictCLM_chartReading_ofChartReadings (α : M) :
    (Distribution.restrictCLM ((ofChartReadings hW hα hreal hS).chartReading α) : 𝓓'(W α, ℂ)) =
      S α :=
  (existsUnique_restrictCLM_chartReading_eq hW hα hreal hS).exists.choose_spec α

/-- A scalar distribution is `ofChartReadings` exactly when its readings restrict to the `S α`. -/
theorem eq_ofChartReadings_iff {T : BundleDistribution I M ℝ (Trivial M ℝ)} :
    T = ofChartReadings hW hα hreal hS ↔
      ∀ α, (Distribution.restrictCLM (T.chartReading α) : 𝓓'(W α, ℂ)) = S α :=
  ⟨fun h ↦ h ▸ restrictCLM_chartReading_ofChartReadings hW hα hreal hS, fun h ↦
    (existsUnique_restrictCLM_chartReading_eq hW hα hreal hS).unique h
      (restrictCLM_chartReading_ofChartReadings hW hα hreal hS)⟩

end Gluing

end TauCeti.BundleDistribution
