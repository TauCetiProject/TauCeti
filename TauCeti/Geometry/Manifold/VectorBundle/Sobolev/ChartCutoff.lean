/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Interior estimates for functionals on bundle tests

Let `V → M` be a smooth real vector bundle with model fibre `F` over a manifold without boundary,
compact or not. A real functional `T` on the bundle tests `TauCeti.BundleTest I F V`, for instance a
distributional section of a bundle (`TauCeti.BundleDistribution`), is read near a compact set
through finitely many cutoffs. A **bundle chart cutoff** (`TauCeti.BundleChartCutoff`) consists of a
chart `c` with smooth inverse, a frame `t` over its source and a test function `ψ` on the chart
target. It reads `T` as the tempered distributions `ψ T_v`
(`TauCeti.BundleChartCutoff.localization`), where `T_v` is the component of `T` along `v : F` in
the chart and the frame.

The main result, `TauCeti.BundleChartCutoff.exists_forall_norm_le_of_isLocallyAt`, turns local
regularity into an estimate. Let `N` send functionals to tempered distributions, and suppose that
the values of `N T` only involve the values of `T` on tests supported in a compact set `K`. Let `X`
and `Y` be Banach spaces of tempered distributions such that `N T ∈ Y` whenever `T` is locally of
class `X`. Then for finitely many bundle chart cutoffs `(cᵢ, tᵢ, ψᵢ)`, such that at each point of
`K` some `ψᵢ` does not vanish, and a basis `(bⱼ)` of `F`, there is a constant `C` with

`‖N T‖_Y ≤ C maxᵢⱼ ‖ψᵢ T_{bⱼ}‖_X`

for every functional `T` whose readings `ψᵢ T_{bⱼ}` lie in `X`. Nothing is assumed about `T` away
from the cutoffs.

## The argument

Near each point of `K` some `ψᵢ` has a multiple `h ψᵢ` equal to one. A partition of unity `(ρₓ)`
subordinate to finitely many such neighbourhoods rebuilds a functional from an arbitrary tuple
`(vᵢⱼ)` of tempered distributions, as the sum of the functionals

`s ↦ Re (h v_{ij}) (ρₓ sⱼ)`,

where `sⱼ` is the `j`-th coordinate of `s` in the chart and the frame of `ψᵢ`. This functional is
locally of class `X` when the `vᵢⱼ` are in `X`, and agrees with `T` on the tests supported in `K`
when `vᵢⱼ = ψᵢ T_{bⱼ}`. So `N`, applied to the functionals rebuilt from tuples in `X`, is an
everywhere defined linear map from tuples in `X` to `Y`, which is bounded by the closed graph
theorem.

On a compact manifold a square chart partition (`TauCeti.SquareChartPartition`) is a family of
bundle chart cutoffs (`TauCeti.SquareChartPartition.bundleChartCutoff`) which do not vanish
simultaneously anywhere, with the same localizations. There the condition `∑ᵢ χᵢ² = 1` gives the
simpler reconstruction `TauCeti.SquareChartPartition.reconstruction`, valid on all of `M`.

## Main declarations

* `TauCeti.BundleChartCutoff`: a chart, a frame over its source and a test function on its target.
* `TauCeti.BundleChartCutoff.localization`: the cut-off component `ψ T_v` of a functional `T`.
* `TauCeti.BundleChartCutoff.memSobolev_localization` and
  `TauCeti.BundleChartCutoff.memBesov_localization`: the localizations of a functional locally of
  class `H^{s,p}` or `B^s_{p,q}` near the support of the cutoff lie in `H^{s,p}` or `B^s_{p,q}`.
* `TauCeti.BundleChartCutoff.exists_forall_norm_le_of_isLocallyAt`: interior estimates from local
  regularity.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Appendix B.1 (local Sobolev spaces on manifolds, defined chart by chart).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on manifolds through cutoffs and charts).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Complex ContMDiffSection Distribution
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM Topology

namespace TauCeti

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

section Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F]
  (V : M → Type*) [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]

/-- A **bundle chart cutoff** for a vector bundle `V → M`: a smooth chart `c` of `M` with smooth
inverse, a frame of `V` over its source, and a complex test function `ψ` on the target of `c`. It
reads a functional on bundle tests of `V` as tempered distributions on the model space
(`TauCeti.BundleChartCutoff.localization`). -/
structure BundleChartCutoff extends ChartTestData I F V ⊤ where
  /-- The chart has a smooth inverse on its target. -/
  contMDiffOn_chart_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm chart.target
  /-- The cutoff, a test function on the chart target. -/
  cutoff : 𝓓(⟨chart.target, chart.open_target⟩, ℂ)

end Structure

namespace BundleChartCutoff

section Sets

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] (C : BundleChartCutoff I F V)

/-- The points of the manifold where the cutoff `ψ` does not vanish: the points `x` of the chart
source with `ψ (c x) ≠ 0`. -/
def nonvanishingSet : Set M := C.chart.source ∩ C.chart ⁻¹' {y | C.cutoff y ≠ 0}

theorem mem_nonvanishingSet {x : M} :
    x ∈ C.nonvanishingSet ↔ x ∈ C.chart.source ∧ C.cutoff (C.chart x) ≠ 0 :=
  Iff.rfl

theorem isOpen_nonvanishingSet : IsOpen C.nonvanishingSet :=
  C.chart.isOpen_inter_preimage (isOpen_ne_fun C.cutoff.continuous continuous_const)

/-- The support of the cutoff read on the manifold: the image of `tsupport ψ` under the inverse of
the chart. -/
def support : Set M := C.chart.symm '' tsupport C.cutoff

theorem isCompact_support : IsCompact C.support :=
  C.cutoff.hasCompactSupport.isCompact.image_of_continuousOn
    (C.chart.continuousOn_symm.mono C.cutoff.tsupport_subset)

end Sets

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (C : BundleChartCutoff I F V)

/-! ### Localization of functionals -/

/-- The **localization** of a real functional `T` on bundle tests by the bundle chart cutoff: the
tempered distribution `ψ T_v`, where `T_v` is the component `φ ↦ T (φ • v)` of `T` along `v : F` in
the chart and the frame (`Bundle.Trivialization.chartComponent`). -/
def localization (v : F) : (BundleTest I F V →L_c[ℝ] ℝ) →ₗ[ℝ] 𝓢'(E, ℂ) where
  toFun T := (C.trivialization.chartComponent C.chart C.contMDiffOn_chart C.source_subset T
    v).cutoffTempered C.cutoff
  map_add' T S := by
    rw [Bundle.Trivialization.chartComponent_add, cutoffTempered_add]
  map_smul' a T := by
    rw [Bundle.Trivialization.chartComponent_smul, cutoffTempered_smul]
    rfl

theorem localization_apply (v : F) (T : BundleTest I F V →L_c[ℝ] ℝ) :
    C.localization v T = (C.trivialization.chartComponent C.chart C.contMDiffOn_chart
      C.source_subset T v).cutoffTempered C.cutoff :=
  (rfl)

/-- The value of a localization on a Schwartz function only involves the values of the functional on
two bundle tests, which are supported in the support of the cutoff and do not depend on the
functional. -/
theorem exists_localization_apply (v : F) (f : 𝓢(E, ℂ)) :
    ∃ g g' : BundleTest I F V, closure {x | g x ≠ 0} ⊆ C.support ∧
      closure {x | g' x ≠ 0} ⊆ C.support ∧ ∀ T : BundleTest I F V →L_c[ℝ] ℝ,
        C.localization v T f = (T g : ℂ) + Complex.I * (T g' : ℂ) := by
  let χf := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (f.smooth ⊤) C.cutoff
  let g (φ : 𝓓(⟨C.chart.target, C.chart.open_target⟩, ℝ)) : BundleTest I F V :=
    C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart C.source_subset
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)
  have hχf : tsupport χf ⊆ tsupport C.cutoff := by
    refine closure_mono fun y hy ↦ ?_
    contrapose hy
    simp [χf, Function.notMem_support.1 hy]
  have hg (β : ℂ →L[ℝ] ℝ) :
      closure {x | g (TestFunction.postcompCLM β χf) x ≠ 0} ⊆ C.support := by
    have h := Bundle.Trivialization.tsupport_chartTestSection (n := ⊤) C.trivialization C.chart
      C.contMDiffOn_chart C.source_subset
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v)
        (TestFunction.postcompCLM β χf))
    rw [ContMDiffSection.tsupport_def] at h
    simp only [g]
    rw [Bundle.Trivialization.coe_chartTestCLM, h]
    exact image_mono (((TestFunction.tsupport_postcompCLM_subset _ _).trans
      (TestFunction.tsupport_postcompCLM_subset _ _)).trans hχf)
  refine ⟨g (TestFunction.postcompCLM reCLM χf), g (TestFunction.postcompCLM imCLM χf), hg _, hg _,
    fun T ↦ ?_⟩
  rw [localization_apply, cutoffTempered_def, complexPairing_apply,
    Bundle.Trivialization.chartComponent_apply, Bundle.Trivialization.chartComponent_apply]

/-- If a functional satisfies an invariant notion of local regularity near the support of the
cutoff, then so does its component along `v` near every point of the support of `ψ`. -/
theorem chartComponent_of_isLocallyAt {R : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop}
    (hR : IsInvariantLocalRegularity R) {T : BundleTest I F V →L_c[ℝ] ℝ}
    (hT : ∀ x ∈ C.support, BundleTest.IsLocallyAt R T x) (v : F) {y : E}
    (hy : y ∈ tsupport C.cutoff) :
    R _ (C.trivialization.chartComponent C.chart C.contMDiffOn_chart C.source_subset T v) y := by
  have hyt := C.cutoff.tsupport_subset hy
  have h := (BundleTest.isLocallyAt_iff hR T C.contMDiffOn_chart C.contMDiffOn_chart_symm
    C.source_subset (C.chart.map_target hyt)).1 (hT _ (mem_image_of_mem _ hy)) v
  rwa [C.chart.right_inv hyt] at h

section Membership

open scoped ENNReal

variable [MeasurableSpace E] [BorelSpace E] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : BundleTest I F V →L_c[ℝ] ℝ}

/-- Let `1 < p < ∞`. The localizations of a functional which is `H^{s,p}` near every point of the
support of the cutoff lie in `H^{s,p}`. -/
theorem memSobolev_localization (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hT : ∀ x ∈ C.support, BundleTest.IsLocallyMemSobolevAt s p T x) (v : F) :
    TemperedDistribution.MemSobolev s p (C.localization v T) :=
  memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt fun _ hy ↦
    C.chartComponent_of_isLocallyAt (isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
      (fun x hx ↦ BundleTest.isLocallyMemSobolevAt_def.1 (hT x hx)) v hy

/-- The localizations of a functional which is `B^s_{p,q}` near every point of the support of the
cutoff lie in `B^s_{p,q}`. -/
theorem memBesov_localization {β : ContDiffBump (0 : E)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hT : ∀ x ∈ C.support, BundleTest.IsLocallyMemBesovAt β s p q T x) (v : F) :
    (C.localization v T).MemBesov β s p q :=
  memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt fun _ hy ↦
    C.chartComponent_of_isLocallyAt (isInvariantLocalRegularity_isLocallyMemBesovAt β p q s)
      (fun x hx ↦ BundleTest.isLocallyMemBesovAt_def.1 (hT x hx)) v hy

end Membership

/-! ### Rebuilding a functional from one chart -/

section Insertion

variable (ρ : C^∞⟮I, M; ℝ⟯) (hρc : HasCompactSupport ρ) (hρ : tsupport ρ ⊆ C.chart.source)
  (h : 𝓓(⟨C.chart.target, C.chart.open_target⟩, ℂ))

/-- Multiplication of a bundle test by `ρ`, read in the chart and the frame of `C`. -/
private def chartLocalizationCLM :
    BundleTest I F V →L[ℝ] 𝓓_{(⟨C.chart '' tsupport ρ, hρc.isCompact.image_of_continuousOn
      (C.chart.continuousOn.mono hρ)⟩ : Compacts E)}(E, F) :=
  C.trivialization.chartLocalizationCLM C.chart C.contMDiffOn_chart_symm C.source_subset ρ _
    (image_subset_iff.2 fun _ hz ↦ C.chart.map_source (hρ hz)) (mapsTo_image _ _)

/-- The bundle test `s` goes to the Schwartz function `y ↦ h y ρ (c⁻¹ y) β (t (s (c⁻¹ y)))`,
extended by zero. -/
private def testCoord (β : F →L[ℝ] ℝ) : BundleTest I F V →L[ℝ] 𝓢(E, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (h : E → ℂ)).restrictScalars ℝ ∘L
    ContDiffMapSupportedIn.toSchwartzMapCLM ℝ ∘L
      ContDiffMapSupportedIn.postcompCLM (ofRealCLM ∘L β) ∘L C.chartLocalizationCLM ρ hρc hρ

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem testCoord_apply_of_mem (β : F →L[ℝ] ℝ) (s : BundleTest I F V) {y : E}
    (hy : y ∈ C.chart.target) :
    C.testCoord ρ hρc hρ h β s y = h y * (ρ (C.chart.symm y) *
      β (C.trivialization ⟨C.chart.symm y, s (C.chart.symm y)⟩).2 : ℝ) := by
  have hh := h.hasCompactSupport.hasTemperateGrowth h.contDiff
  simp only [testCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [SchwartzMap.smulLeftCLM_apply_apply hh, smul_eq_mul]
  congr 1
  simp only [chartLocalizationCLM, Bundle.Trivialization.chartLocalizationCLM_apply]
  simp [C.trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy]

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem testCoord_apply_of_notMem (β : F →L[ℝ] ℝ) (s : BundleTest I F V) {y : E}
    (hy : y ∉ C.chart.target) : C.testCoord ρ hρc hρ h β s y = 0 := by
  have hh := h.hasCompactSupport.hasTemperateGrowth h.contDiff
  simp only [testCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [SchwartzMap.smulLeftCLM_apply_apply hh,
    image_eq_zero_of_notMem_tsupport fun hy' ↦ hy (h.tsupport_subset hy'), zero_smul]

/-- The functional `s ↦ Re w (h ρ β(s))` on bundle tests, where `β(s)` is the coordinate of `s`
along `β` in the chart and the frame of `C`. -/
private def insertionCLM (β : F →L[ℝ] ℝ) (w : 𝓢'(E, ℂ)) : BundleTest I F V →L_c[ℝ] ℝ where
  toFun s := (w (C.testCoord ρ hρc hρ h β s)).re
  map_add' s s' := by simp
  map_smul' a s := by simp [← Complex.coe_smul]
  cont := continuous_re.comp (w.continuous.comp (C.testCoord ρ hρc hρ h β).continuous)

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem insertionCLM_apply (β : F →L[ℝ] ℝ) (w : 𝓢'(E, ℂ)) (s : BundleTest I F V) :
    C.insertionCLM ρ hρc hρ h β w s = (w (C.testCoord ρ hρc hρ h β s)).re :=
  (rfl)

/-- The functional `s ↦ Re w (h ρ β(s))` as a real-linear function of `w`. -/
private def insertion (β : F →L[ℝ] ℝ) : 𝓢'(E, ℂ) →ₗ[ℝ] (BundleTest I F V →L_c[ℝ] ℝ) where
  toFun := C.insertionCLM ρ hρc hρ h β
  map_add' w w' := by
    ext s
    simp [insertionCLM_apply]
  map_smul' a w := by
    ext s
    simp [insertionCLM_apply]

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem insertion_apply (β : F →L[ℝ] ℝ) (w : 𝓢'(E, ℂ)) (s : BundleTest I F V) :
    C.insertion ρ hρc hρ h β w s = (w (C.testCoord ρ hρc hρ h β s)).re :=
  (rfl)

omit [T2Space M] [FiniteDimensional ℝ F] in
/-- The functional `s ↦ Re w (h ρ β(s))` vanishes off the support of `ρ`. -/
private theorem isVanishingOn_insertion (β : F →L[ℝ] ℝ) (w : 𝓢'(E, ℂ)) :
    BundleTest.IsVanishingOn (C.insertion ρ hρc hρ h β w) (tsupport ρ)ᶜ := by
  refine BundleTest.isVanishingOn_iff.2 fun s hs ↦ ?_
  have : C.testCoord ρ hρc hρ h β s = 0 := by
    ext y
    by_cases hy : y ∈ C.chart.target
    · rw [testCoord_apply_of_mem _ _ _ _ _ _ _ hy, _root_.zero_apply]
      by_cases hz : C.chart.symm y ∈ tsupport ρ
      · have hs0 : s (C.chart.symm y) = 0 := not_not.1 fun hne ↦ hs (subset_closure hne) hz
        have hb := C.source_subset (C.chart.map_target hy)
        have h0 := C.trivialization.apply_mk_symm hb 0
        rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hb, map_zero] at h0
        simp [hs0, h0]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · rw [testCoord_apply_of_notMem _ _ _ _ _ _ _ hy, _root_.zero_apply]
  rw [insertion_apply, this, map_zero, zero_re]

/-- If the real parts of the products `χ w` satisfy an invariant notion of local regularity, then so
does the functional `s ↦ Re w (h ρ β(s))` near every point of `M`. In the chart of `C` its
components are such real parts, and it vanishes off the support of `ρ`. -/
private theorem isLocallyAt_insertion [I.Boundaryless]
    {R : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hR : IsInvariantLocalRegularity R)
    (β : F →L[ℝ] ℝ) {w : 𝓢'(E, ℂ)}
    (hw : ∀ (Ω : Opens E) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω, R Ω (mapCLM (ofRealCLM ∘L reCLM)
      (TemperedDistribution.toDistribution Ω
        (TemperedDistribution.smulLeftCLM ℂ (χ : E → ℂ) w))) y) (x : M) :
    BundleTest.IsLocallyAt R (C.insertion ρ hρc hρ h β w) x := by
  by_cases hx : x ∈ tsupport ρ
  · -- In the chart of `C`, the component along `v` is the real part of a multiple of `w`.
    refine BundleTest.IsLocallyAt.intro _ C.contMDiffOn_chart C.contMDiffOn_chart_symm
      C.source_subset (hρ hx) fun v ↦ ?_
    have hf : ContDiffOn ℝ ∞ (fun y ↦ β v * ρ (C.chart.symm y)) C.chart.target :=
      contDiffOn_const.mul (ρ.contMDiff.comp_contMDiffOn C.contMDiffOn_chart_symm).contDiffOn
    obtain ⟨g, hg⟩ : ∃ g : 𝓓(⟨C.chart.target, C.chart.open_target⟩, ℂ),
        ∀ y, g y = (β v * ρ (C.chart.symm y) : ℝ) * h y :=
      ⟨TestFunction.smulLeftCLMOfContDiffOn (𝕜 := ℝ) hf h, fun y ↦ by simp⟩
    convert hw _ g _ (C.chart.map_source (hρ hx)) using 1
    ext φ
    rw [Bundle.Trivialization.chartComponent_apply, insertion_apply]
    have : C.testCoord ρ hρc hρ h β (C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart
        C.source_subset (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)) =
        SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) (TestFunction.toSchwartzMapCLM ℝ
          (TestFunction.postcompCLM ofRealCLM φ)) := by
      ext y
      rw [SchwartzMap.smulLeftCLM_apply_apply (g.hasCompactSupport.hasTemperateGrowth g.contDiff)]
      by_cases hy : y ∈ C.chart.target
      · have hs := C.source_subset (C.chart.map_target hy)
        rw [testCoord_apply_of_mem _ _ _ _ _ _ _ hy, hg]
        simp [Bundle.Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ (C.chart.map_target hy),
          C.chart.right_inv hy, Bundle.Trivialization.symmL_apply _ hs,
          Bundle.Trivialization.apply_mk_symm _ hs]
        ring
      · rw [testCoord_apply_of_notMem _ _ _ _ _ _ _ hy,
          image_eq_zero_of_notMem_tsupport fun hy' ↦ hy (g.tsupport_subset hy'), zero_smul]
    rw [this]
    simp [TemperedDistribution.toDistribution_apply]
  · -- Off the support of `ρ` the functional vanishes.
    obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
    refine BundleTest.IsLocallyAt.intro _ hc hcs hct hxc fun v ↦
      hR.of_notMem_dsupport (c.map_source hxc) fun hd ↦ ?_
    have hmem := Bundle.Trivialization.dsupport_chartComponent_inter_target_subset _ c hc hct _ v
      ⟨hd, c.map_source hxc⟩
    rw [mem_preimage, c.left_inv hxc] at hmem
    exact BundleTest.notMem_dsupport_iff.2 ⟨(tsupport ρ)ᶜ,
      (_root_.isClosed_tsupport _).isOpen_compl, hx,
      C.isVanishingOn_insertion ρ hρc hρ h β w⟩ hmem

/-- If `h ψ = 1` where `ρ` does not vanish, then the functionals rebuilt from the localizations
`ψ T_{bⱼ}` along a basis add up to `ρ T`. -/
private theorem sum_insertion_localization {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ F)
    (hh : ∀ y ∈ C.chart.target, ρ (C.chart.symm y) ≠ 0 → h y * C.cutoff y = 1)
    (T : BundleTest I F V →L_c[ℝ] ℝ) (s : BundleTest I F V) :
    ∑ j, C.insertion ρ hρc hρ h (b.coord j).toContinuousLinearMap (C.localization (b j) T) s =
      T (BundleTest.smulLeftCLM ρ s) := by
  have hL : C.chart '' tsupport ρ ⊆ C.chart.target :=
    image_subset_iff.2 fun _ hz ↦ C.chart.map_source (hρ hz)
  let τ : 𝓓(⟨C.chart.target, C.chart.open_target⟩, F) :=
    TestFunction.ofSupportedIn hL (C.chartLocalizationCLM ρ hρc hρ s)
  have hτ : C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart C.source_subset τ =
      BundleTest.smulLeftCLM ρ s := by
    refine BundleTest.ext fun x ↦ ?_
    rw [Bundle.Trivialization.coe_chartTestCLM, BundleTest.smulLeftCLM_apply]
    simp only [τ, chartLocalizationCLM, Bundle.Trivialization.chartLocalizationCLM_apply]
    refine (congr($(C.trivialization.chartTestSection_chartLocalization C.chart
      C.contMDiffOn_chart_symm C.source_subset ρ _ hL (mapsTo_image _ _) C.contMDiffOn_chart hρ
      ((BundleTest.ofCompactlySupported I F V).symm s).val) x)).trans ?_
    simp
  have key (j : κ) : C.insertion ρ hρc hρ h (b.coord j).toContinuousLinearMap
      (C.localization (b j) T) s = T (C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart
        C.source_subset (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b j))
          (TestFunction.postcompCLM (b.coord j).toContinuousLinearMap τ))) := by
    rw [insertion_apply, localization_apply, cutoffTempered_apply _ _
      (χ := TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
        (TestFunction.postcompCLM (b.coord j).toContinuousLinearMap τ)),
      complexPairing_postcompCLM_ofRealCLM, Bundle.Trivialization.chartComponent_apply, ofReal_re]
    intro y
    simp only [τ, chartLocalizationCLM, Bundle.Trivialization.chartLocalizationCLM_apply]
    by_cases hy : y ∈ C.chart.target
    · rw [testCoord_apply_of_mem _ _ _ _ _ _ _ hy]
      by_cases hz : ρ (C.chart.symm y) = 0
      · simp [C.trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy, hz]
      · rw [← mul_assoc, mul_comm (C.cutoff y), hh y hy hz]
        simp [C.trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy]
    · rw [testCoord_apply_of_notMem _ _ _ _ _ _ _ hy]
      simp [C.trivialization.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ hy]
  simp only [key, ← map_sum, TestFunction.sum_postcompCLM_toSpanSingleton_coord, hτ]

end Insertion

/-! ### Interior estimates -/

variable {ι κ : Type*} [I.Boundaryless]

/-- **Rebuilding a functional near a compact set.** Suppose that at each point of the compact set
`K` some cutoff `ψᵢ` does not vanish. There is a linear map `S` from tuples `(vᵢⱼ)` of tempered
distributions to functionals on bundle tests, whose values depend continuously on the `vᵢⱼ`, which
sends regular tuples to functionals locally regular everywhere, and with
`S (ψᵢ T_{bⱼ}) s = T s` for every functional `T` and every test `s` supported in `K`. -/
private theorem exists_reconstruction [Finite κ] {X : Type*} [TopologicalSpace X]
    (C : ι → BundleChartCutoff I F V) (b : Module.Basis κ ℝ F) {K : Set M} (hK : IsCompact K)
    (hKC : K ⊆ ⋃ i, (C i).nonvanishingSet) :
    ∃ S : (ι × κ → 𝓢'(E, ℂ)) →ₗ[ℝ] (BundleTest I F V →L_c[ℝ] ℝ),
      (∀ v : X → ι × κ → 𝓢'(E, ℂ), (∀ k, Continuous fun x ↦ v x k) →
        ∀ s, Continuous fun x ↦ S (v x) s) ∧
      (∀ R : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop, IsInvariantLocalRegularity R →
        ∀ v : ι × κ → 𝓢'(E, ℂ),
          (∀ k (Ω : Opens E) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω, R Ω (mapCLM (ofRealCLM ∘L reCLM)
            (TemperedDistribution.toDistribution Ω
              (TemperedDistribution.smulLeftCLM ℂ (χ : E → ℂ) (v k)))) y) →
          ∀ x, BundleTest.IsLocallyAt R (S v) x) ∧
      ∀ (T : BundleTest I F V →L_c[ℝ] ℝ) (s : BundleTest I F V), closure {x | s x ≠ 0} ⊆ K →
        S (fun k ↦ (C k.1).localization (b k.2) T) s = T s := by
  classical
  have := Fintype.ofFinite κ
  -- Near each `x ∈ K` some cutoff `ψᵢ`, read on `M`, has a multiple `h ψᵢ` equal to one.
  have hloc (x : K) : ∃ i, ∃ h : 𝓓(⟨(C i).chart.target, (C i).chart.open_target⟩, ℂ),
      ∃ U : Set M, IsOpen U ∧ (x : M) ∈ U ∧ U ⊆ (C i).chart.source ∧
        ∀ y ∈ (C i).chart.target, (C i).chart.symm y ∈ U → h y * (C i).cutoff y = 1 := by
    obtain ⟨i, hxs, hxi⟩ := mem_iUnion.1 (hKC x.property)
    obtain ⟨g, h, hg, hhg⟩ := TestFunction.exists_eventually_eq_one_and_mul_eq hxi
    obtain ⟨O, hO1, hO, hxO⟩ := eventually_nhds_iff.1 hg
    exact ⟨i, h, (C i).chart.source ∩ (C i).chart ⁻¹' O, (C i).chart.isOpen_inter_preimage hO,
      ⟨hxs, hxO⟩, inter_subset_left, fun y hy hyU ↦ by
        rw [hhg, hO1 y (by simpa [(C i).chart.right_inv hy] using hyU.2)]⟩
  choose i h U hU hxU hUs hhU using hloc
  obtain ⟨t, ρ, hρU, hρc, -, -, hρ1⟩ := hK.exists_finset_contMDiff_sum_eq_one I (n := ∞) le_rfl hU
    fun x hx ↦ ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  let S : (ι × κ → 𝓢'(E, ℂ)) →ₗ[ℝ] (BundleTest I F V →L_c[ℝ] ℝ) := ∑ x ∈ t, ∑ j,
    (C (i x)).insertion (ρ x) (hρc x) ((hρU x).trans (hUs x)) (h x)
      (b.coord j).toContinuousLinearMap ∘ₗ LinearMap.proj (i x, j)
  have hS (v s) : S v s = ∑ x ∈ t, ∑ j, (C (i x)).insertion (ρ x) (hρc x)
      ((hρU x).trans (hUs x)) (h x) (b.coord j).toContinuousLinearMap (v (i x, j)) s := by
    simp [S, LinearMap.sum_apply]
  refine ⟨S, fun v hv s ↦ ?_, fun R hR v hv x ↦ ?_, fun T s hs ↦ ?_⟩
  · simp only [hS, insertion_apply]
    exact continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_re.comp ((ContinuousEvalConst.continuous_eval_const _).comp (hv _))
  · simp only [S, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_induction _ (BundleTest.IsLocallyAt R · x) (fun _ _ ↦ .add hR)
      (BundleTest.isLocallyAt_zero _ hR.toIsLocalRegularity x) fun z _ ↦ ?_
    exact Finset.sum_induction _ (BundleTest.IsLocallyAt R · x) (fun _ _ ↦ .add hR)
      (BundleTest.isLocallyAt_zero _ hR.toIsLocalRegularity x) fun j _ ↦
        (C (i z)).isLocallyAt_insertion _ _ _ _ hR _ (hv _) x
  · rw [hS]
    have hpiece (x : K) := (C (i x)).sum_insertion_localization (ρ x) (hρc x)
      ((hρU x).trans (hUs x)) (h x) b (fun y hy hy0 ↦ hhU x y hy
        (hρU x (subset_tsupport _ hy0))) T s
    simp only [hpiece, ← map_sum]
    congr 1
    refine BundleTest.ext fun x ↦ ?_
    simp only [BundleTest.sum_apply, BundleTest.smulLeftCLM_apply, ← Finset.sum_smul]
    by_cases hx : s x = 0
    · simp [hx]
    · rw [hρ1 x (hs (subset_closure hx)), one_smul]

/-- **Interior estimates from local regularity.** Let `K ⊆ M` be compact and let `N` be a linear map
from functionals on bundle tests to tempered distributions such that every value `N T f` only
involves the values of `T` on two tests supported in `K`. Let `X` and `Y` be Banach spaces
continuously embedded in the tempered distributions and `R` an invariant notion of local regularity
such that the elements of `X` satisfy `R` everywhere, in the form that the real part of every
product `χ a`, `a ∈ X`, does, and such that `N T ∈ Y` for every functional `T` satisfying `R` near
every point.

Suppose that at each point of `K` one of the finitely many cutoffs `ψᵢ` does not vanish, and let
`(bⱼ)` be a basis of the model fibre. There is a constant `c` such that, for every functional `T`
whose localizations `ψᵢ T_{bⱼ}` are elements `aᵢⱼ` of `X`, the distribution `N T` is an element `y`
of `Y` with `‖y‖ ≤ c maxᵢⱼ ‖aᵢⱼ‖`. The functional `T` need not satisfy `R` near every point. -/
theorem exists_forall_norm_le_of_isLocallyAt [Fintype ι] [Fintype κ]
    (C : ι → BundleChartCutoff I F V) (b : Module.Basis κ ℝ F) {K : Set M} (hK : IsCompact K)
    (hKC : K ⊆ ⋃ i, (C i).nonvanishingSet)
    {N : (BundleTest I F V →L_c[ℝ] ℝ) →ₗ[ℝ] 𝓢'(E, ℂ)}
    (hN : ∀ f, ∃ g g' : BundleTest I F V, closure {x | g x ≠ 0} ⊆ K ∧
      closure {x | g' x ≠ 0} ⊆ K ∧ ∀ T, N T f = (T g : ℂ) + Complex.I * (T g' : ℂ))
    {R : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hR : IsInvariantLocalRegularity R)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (jX : X →L[ℝ] 𝓢'(E, ℂ)) {jY : Y →L[ℝ] 𝓢'(E, ℂ)} (hjY : Function.Injective jY)
    (hjX : ∀ a (Ω : Opens E) (χ : 𝓓(Ω, ℂ)), ∀ y ∈ Ω, R Ω (mapCLM (ofRealCLM ∘L reCLM)
      (TemperedDistribution.toDistribution Ω
        (TemperedDistribution.smulLeftCLM ℂ (χ : E → ℂ) (jX a)))) y)
    (hNY : ∀ T, (∀ x, BundleTest.IsLocallyAt R T x) → N T ∈ range jY) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (T : BundleTest I F V →L_c[ℝ] ℝ) (a : ι × κ → X),
      (∀ k, jX (a k) = (C k.1).localization (b k.2) T) →
        ∃ y, jY y = N T ∧ ‖y‖ ≤ c * ‖a‖ := by
  obtain ⟨S, hSc, hSR, hST⟩ := exists_reconstruction (X := ι × κ → X) C b hK hKC
  -- `N` only sees a functional near `K`, where the reconstruction reproduces it.
  have hNS (T) : N (S fun k ↦ (C k.1).localization (b k.2) T) = N T := by
    ext f
    obtain ⟨g, g', hg, hg', hf⟩ := hN f
    rw [hf, hf, hST T g hg, hST T g' hg']
  choose L hL using fun a : ι × κ → X ↦ hNY (S fun k ↦ jX (a k)) (hSR R hR _ fun k ↦ hjX (a k))
  let Λ : (ι × κ → X) →ₗ[ℝ] Y :=
    { toFun := L
      map_add' a a' := hjY <| by
        rw [map_add, hL, hL, hL, ← map_add, ← map_add]
        exact congrArg (N ∘ S) (funext fun k ↦ map_add jX _ _)
      map_smul' r a := hjY <| by
        rw [RingHom.id_apply, map_smul, hL, hL, ← map_smul, ← map_smul]
        exact congrArg (N ∘ S) (funext fun k ↦ map_smul jX _ _) }
  have hΛ : Continuous Λ := by
    refine Λ.continuous_of_injective_comp_eq (X := 𝓢'(E, ℂ)) (g := jY)
      (f := fun a ↦ N (S fun k ↦ jX (a k))) ?_ jY.continuous hjY hL
    refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun f ↦ ?_
    obtain ⟨g, g', -, -, hf⟩ := hN f
    have hv (k : ι × κ) : Continuous fun a : ι × κ → X ↦ jX (a k) :=
      jX.continuous.comp (continuous_apply k)
    simp only [hf]
    exact (continuous_ofReal.comp (hSc _ hv g)).add
      (continuous_const.mul (continuous_ofReal.comp (hSc _ hv g')))
  refine ⟨‖(⟨Λ, hΛ⟩ : (ι × κ → X) →L[ℝ] Y)‖, norm_nonneg _, fun T a ha ↦ ⟨Λ a, ?_,
    (⟨Λ, hΛ⟩ : (ι × κ → X) →L[ℝ] Y).le_opNorm a⟩⟩
  rw [← hNS T, ← funext ha]
  exact hL a

end BundleChartCutoff

/-! ### Square chart partitions -/

namespace SquareChartPartition

section Cutoffs

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] (A : SquareChartPartition ι I F V)

/-- The `i`-th chart, frame and cutoff of a square chart partition, as a bundle chart cutoff. -/
@[expose, simps toChartTestData cutoff]
def bundleChartCutoff (i : ι) : BundleChartCutoff I F V where
  toChartTestData := A.chartData i
  contMDiffOn_chart_symm := A.contMDiffOn_chart_symm i
  cutoff := A.chartCutoff i

/-- At every point some cutoff of a square chart partition does not vanish. -/
theorem iUnion_nonvanishingSet_bundleChartCutoff :
    ⋃ i, (A.bundleChartCutoff i).nonvanishingSet = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, A.cutoff i x ≠ 0 := by
    by_contra! h
    simpa [h] using A.sum_sq_cutoff x
  have hx := A.tsupport_cutoff_subset i (subset_tsupport _ hi)
  refine mem_iUnion.2 ⟨i, (BundleChartCutoff.mem_nonvanishingSet _).2 ⟨hx, ?_⟩⟩
  change A.chartCutoff i ((A.chartData i).chart x) ≠ 0
  rw [A.chartCutoff_apply_of_mem ((A.chartData i).chart.map_source hx),
    (A.chartData i).chart.left_inv hx]
  exact ofReal_ne_zero.2 hi

end Cutoffs

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] (A : SquareChartPartition ι I F V)

/-- The localizations of a functional by a square chart partition are those by its bundle chart
cutoffs, along the fixed basis of the model fibre. -/
theorem localization_bundleChartCutoff (i : ι) (j : Fin (Module.finrank ℝ F))
    (T : BundleTest I F V →L_c[ℝ] ℝ) :
    (A.bundleChartCutoff i).localization (Module.finBasis ℝ F j) T = A.localization i j T := by
  rw [BundleChartCutoff.localization_apply, localization_apply]
  rfl

end SquareChartPartition

end TauCeti
