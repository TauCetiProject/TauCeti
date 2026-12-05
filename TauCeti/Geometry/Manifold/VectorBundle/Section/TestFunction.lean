/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.ChartPreimage
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Native test functions in bundle charts

A smooth coordinate chart subordinate to a smooth bundle frame sends a native test function
on its target to a compactly supported smooth section. On the chart source the section is
obtained by applying the inverse frame to the test function's value in coordinates; elsewhere
it is zero. Its closed support is exactly the inverse chart image of the test function's closed
support. In particular this map is injective and sends support bounds `tsupport φ ⊆ K`
to support bounds in `c.symm '' K`. The same extension realizes a given chart germ near a
point by a section supported in a prescribed neighbourhood.

These are algebraic chart extension and coefficient maps for constructing locally convex
test-section spaces. No topology on compactly supported sections is installed here. Chart
extension only needs forward smoothness of the chart; reading sections back into test
functions (`Bundle.Trivialization.chartCoeff`, `Bundle.Trivialization.chartTestCoeff`) uses
`C^n` smoothness of the inverse chart, and requires neither finite-dimensional fibres nor a
countable atlas.

Conversely, a smooth function with compact support in the source of a chart with smooth inverse
is read in the chart as a test function on the chart target
(`OpenPartialHomeomorph.exists_testFunction_apply_eq`). Over the source of a chart `c'` of the
target of a smooth map `f`, it is read as a test function on the domain `f.chartPreimage c c'` of
the coordinate expression of `f` (`ContMDiffMap.exists_testFunction_eq_comp_symm`).

The exact nonzero-locus formula is adapted from Tau Ceti PR #22144
(commit `8cab1a135d7b2826fcb4508770e82aebf9713614`).
-/

public noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace Bundle.Trivialization

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞} [ContMDiffVectorBundle n F V I]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) n c c.source) (hce : c.source ⊆ e.baseSet)

private def testSection (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) (x : M) : V x := by
  classical
  exact if x ∈ c.source then e.symmL ℝ x (φ (c x)) else 0

omit [T2Space M] in
private theorem testSection_of_mem (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F))
    {x : M} (hx : x ∈ c.source) :
    testSection e c φ x = e.symmL ℝ x (φ (c x)) := by
  simp [testSection, hx]

omit [T2Space M] in
private theorem testSection_eq_zero (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F))
    {x : M} (hx : x ∉ c.symm '' tsupport φ) : testSection e c φ x = 0 := by
  by_cases hs : x ∈ c.source
  · have hφ : c x ∉ tsupport φ := fun h ↦ hx ⟨c x, h, c.left_inv hs⟩
    simp [testSection, hs, image_eq_zero_of_notMem_tsupport hφ]
  · simp [testSection, hs]

include hc hce in
private theorem contMDiff_testSection (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (testSection e c φ x)) := by
  intro x
  by_cases hx : x ∈ c.source
  · apply (e.contMDiffAt_section_iff (hce hx)).2
    refine (φ.contDiff.contMDiff.contMDiffAt.comp x
      (hc.contMDiffAt (c.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    rw [testSection_of_mem e c φ hy, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hce hy),
      e.continuousLinearMapAt_symmL (hce hy)]
    rfl
  · have hclosed := (c.isCompact_symm_image_tsupport φ).isClosed
    have hx' : x ∉ c.symm '' tsupport φ := by
      rintro ⟨y, hy, rfl⟩
      exact hx (c.map_target (φ.tsupport_subset hy))
    refine (Bundle.contMDiff_zeroSection ℝ V x).congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx'] with y hy
    rw [testSection_eq_zero e c φ hy]
    simp [Bundle.zeroSection]

private theorem tsupport_testSection_subset (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) :
    (⟨testSection e c φ, contMDiff_testSection e c hc hce φ⟩ : Cₛ^n⟮I; F, V⟯).tsupport ⊆
      c.symm '' tsupport φ := by
  apply (ContMDiffSection.tsupport_subset_iff (c.isCompact_symm_image_tsupport φ).isClosed).2
  exact fun x hx ↦ testSection_eq_zero e c φ hx

/-- Extend a native test function through a coordinate chart and a bundle frame, by zero
outside the chart source. The codomain is the existing compactly supported section submodule;
this map does not choose a topology on it. -/
def chartTestSection : 𝓓^{n}(⟨c.target, c.open_target⟩, F) →ₗ[ℝ]
    ContMDiffSection.compactlySupported I F n V where
  toFun φ := by
    let s : Cₛ^n⟮I; F, V⟯ := ⟨testSection e c φ, contMDiff_testSection e c hc hce φ⟩
    refine ⟨s, ContMDiffSection.mem_compactlySupported.2 ?_⟩
    exact (c.isCompact_symm_image_tsupport φ).of_isClosed_subset s.isClosed_tsupport
      (tsupport_testSection_subset e c hc hce φ)
  map_add' φ ψ := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ c.source <;> simp [testSection, hx]
  map_smul' a φ := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ c.source <;> simp [testSection, hx]

/-- On the chart source, extension is the inverse frame applied to the coefficient value. -/
theorem chartTestSection_apply_of_mem (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F))
    {x : M} (hx : x ∈ c.source) :
    (e.chartTestSection c hc hce φ).val x = e.symmL ℝ x (φ (c x)) :=
  testSection_of_mem e c φ hx

/-- The section vanishes outside the chart source. -/
@[simp]
theorem chartTestSection_apply_of_notMem (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F))
    {x : M} (hx : x ∉ c.source) : (e.chartTestSection c hc hce φ).val x = 0 := by
  simp [chartTestSection, testSection, hx]

/-- Reading the extended section in its defining frame recovers the native test function. -/
@[simp]
theorem continuousLinearMapAt_chartTestSection (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F))
    {x : M} (hx : x ∈ c.source) :
    e.continuousLinearMapAt ℝ x ((e.chartTestSection c hc hce φ).val x) = φ (c x) := by
  rw [chartTestSection_apply_of_mem e c hc hce φ hx, e.continuousLinearMapAt_symmL (hce hx)]

/-- Native test functions are determined by their extended bundle sections. -/
theorem chartTestSection_injective : Function.Injective (e.chartTestSection c hc hce) := by
  intro φ ψ h
  ext y
  by_cases hy : y ∈ c.target
  · have hval := congrArg (fun s : ContMDiffSection.compactlySupported I F n V ↦
      e.continuousLinearMapAt ℝ (c.symm y) (s.val (c.symm y))) h
    simpa [continuousLinearMapAt_chartTestSection e c hc hce _ (c.map_target hy),
      c.right_inv hy] using hval
  · exact (φ.zero_on_compl hy).trans (ψ.zero_on_compl hy).symm

/-- Extension preserves the exact nonzero locus, transported by the inverse chart. -/
theorem support_chartTestSection (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) :
    {x | (e.chartTestSection c hc hce φ).val x ≠ 0} = c.symm '' Function.support φ := by
  ext x
  by_cases hx : x ∈ c.source
  · rw [mem_ofPred_eq, chartTestSection_apply_of_mem e c hc hce φ hx]
    constructor
    · intro h
      refine ⟨c x, ?_, c.left_inv hx⟩
      intro hz
      exact h (by simp [hz])
    · rintro ⟨y, hy, hxy⟩ hz
      have hyt := φ.tsupport_subset (subset_tsupport φ hy)
      have heq : c x = y := by rw [← hxy, c.right_inv hyt]
      have := congrArg (e.continuousLinearMapAt ℝ x) hz
      exact hy (by simpa [e.continuousLinearMapAt_symmL (hce hx), heq] using this)
  · simp only [chartTestSection_apply_of_notMem e c hc hce φ hx,
      ne_self_iff_false, mem_ofPred_eq, false_iff, mem_image, not_exists, not_and]
    intro y hy hxy
    exact hx (hxy ▸ c.map_target (φ.tsupport_subset (subset_tsupport φ hy)))

/-- Extension preserves the exact closed support, transported by the inverse chart. -/
@[simp]
theorem tsupport_chartTestSection (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) :
    (e.chartTestSection c hc hce φ).val.tsupport = c.symm '' tsupport φ := by
  apply le_antisymm
  · exact tsupport_testSection_subset e c hc hce φ
  · rw [ContMDiffSection.tsupport_def, support_chartTestSection]
    exact (c.continuousOn_symm.mono φ.tsupport_subset).image_closure

/-- The closed support of an extended test lies entirely in the chart source. -/
theorem tsupport_chartTestSection_subset_source (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) :
    (e.chartTestSection c hc hce φ).val.tsupport ⊆ c.source := by
  rw [tsupport_chartTestSection]
  exact image_subset_iff.2 fun _ hy ↦ c.map_target (φ.tsupport_subset hy)

/-- A support bound in an arbitrary set `K` becomes a support bound in `c.symm '' K`. -/
theorem chartTestSection_mem_supportedIn (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F))
    {K : Set E} (hφ : tsupport φ ⊆ K) :
    (e.chartTestSection c hc hce φ).val ∈ ContMDiffSection.supportedIn I F n V (c.symm '' K) := by
  rw [ContMDiffSection.mem_supportedIn, tsupport_chartTestSection]
  exact image_mono hφ

/-- A test function supported in `L ⊆ c.target` extends to a section supported in `K` whenever
`c.symm '' L ⊆ K`. -/
theorem chartTestSection_ofSupportedIn_mem_supportedIn
    {L : Compacts E} (hL : (L : Set E) ⊆ c.target)
    {K : Set M} (hLK : c.symm '' (L : Set E) ⊆ K) (φ : 𝓓^{n}_{L}(E, F)) :
    (e.chartTestSection c hc hce (TestFunction.ofSupportedIn hL φ)).val ∈
      ContMDiffSection.supportedIn I F n V K :=
  ContMDiffSection.mem_supportedIn.2
    ((ContMDiffSection.mem_supportedIn.1 (e.chartTestSection_mem_supportedIn c hc hce
      (TestFunction.ofSupportedIn hL φ) (K := (L : Set E)) (by
        rw [TestFunction.coe_ofSupportedIn]
        exact φ.tsupport_subset))).trans hLK)

include hc in
/-- Realize a `C^n` chart germ near `c x` as the reading in `e` of a global `C^n`
section with compact support contained in a prescribed open neighbourhood `U` of `x`.
The chart must be `C^n` on its source. Its inverse only needs to be continuous. -/
theorem exists_contMDiffSection_chartReading_eventuallyEq [FiniteDimensional ℝ E]
    {x : M} (hxc : x ∈ c.source) (hxe : x ∈ e.baseSet)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    {g : E → F} (hg : ContDiff ℝ n g) :
    ∃ s : Cₛ^n⟮I; F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (fun z ↦ (e ⟨c.symm z, s (c.symm z)⟩).2) =ᶠ[𝓝 (c x)] g := by
  set b := c.restr e.baseSet with hbdef
  have hsymm (w : E) : b.symm w = c.symm w := by
    rw [hbdef, OpenPartialHomeomorph.restr_symm_apply]
  have hbsource : b.source = c.source ∩ e.baseSet := c.restr_source' _ e.open_baseSet
  have hbe : b.source ⊆ e.baseSet := hbsource ▸ inter_subset_right
  have hxb : x ∈ b.source := hbsource.symm ▸ ⟨hxc, hxe⟩
  have hb : ContMDiffOn I 𝓘(ℝ, E) n b b.source := by
    simpa only [hbdef, OpenPartialHomeomorph.restr_apply] using
      hc.mono (show b.source ⊆ c.source from hbsource ▸ inter_subset_left)
  have hcx : c x ∈ b.target := by
    simpa only [hbdef, OpenPartialHomeomorph.restr_apply] using b.map_source hxb
  let Ω := b.target ∩ b.symm ⁻¹' U
  have hΩ : IsOpen Ω := b.symm.isOpen_inter_preimage hU
  have hxΩ : c x ∈ Ω := ⟨hcx, by
    rwa [mem_preimage, hsymm, c.left_inv hxc]⟩
  obtain ⟨χ, -, hχone, hχΩ⟩ := TestFunction.exists_cutoff_tsupport_subset
    (Ω := ⟨b.target, b.open_target⟩) (n := n) isCompact_singleton hΩ
    (singleton_subset_iff.2 hxΩ) inter_subset_left
  have hχg : tsupport ((χ : E → ℝ) • g) ⊆ Ω :=
    (tsupport_smul_subset_left χ g).trans hχΩ
  let φ : 𝓓^{n}(⟨b.target, b.open_target⟩, F) :=
    ⟨(χ : E → ℝ) • g, χ.contDiff.smul hg, χ.hasCompactSupport.smul_right,
      hχg.trans inter_subset_left⟩
  let s := e.chartTestSection b hb hbe φ
  refine ⟨s.val, ContMDiffSection.mem_compactlySupported.1 s.property, ?_, ?_⟩
  · rw [e.tsupport_chartTestSection b hb hbe φ]
    rintro _ ⟨z, hz, rfl⟩
    exact (hχg hz).2
  · rw [nhdsSet_singleton] at hχone
    filter_upwards [b.open_target.mem_nhds hcx, hχone] with w hw hχw
    have hbw := b.map_target hw
    have h := e.continuousLinearMapAt_chartTestSection b hb hbe φ hbw
    rw [e.continuousLinearMapAt_apply_of_mem ℝ (hbe hbw), b.right_inv hw, hsymm] at h
    have hφ : (φ : E → F) = (χ : E → ℝ) • g := TestFunction.coe_mk
    rw [hφ, Pi.smul_apply', hχw, one_smul] at h
    exact h

/-- In a second bundle frame, the extended section has the actual vector-bundle transition
applied to its defining coefficients. -/
theorem continuousLinearMapAt_chartTestSection_eq_coordChangeL
    (e' : Trivialization F (π F V)) [e'.IsLinear ℝ]
    (φ : 𝓓^{n}(⟨c.target, c.open_target⟩, F)) {x : M}
    (hx : x ∈ c.source) (hx' : x ∈ e'.baseSet) :
    e'.continuousLinearMapAt ℝ x ((e.chartTestSection c hc hce φ).val x) =
      e.coordChangeL ℝ e' x (φ (c x)) := by
  rw [chartTestSection_apply_of_mem e c hc hce φ hx,
    e.symmL_apply (hce hx), e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hx',
    e.coordChangeL_apply e' ⟨hce hx, hx'⟩]

end Bundle.Trivialization

namespace Bundle.Trivialization

open ContMDiffSection

section ChartCoeff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞} [ContMDiffVectorBundle n F V I]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc_symm : ContMDiffOn 𝓘(ℝ, E) I n c.symm c.target) (hct : c.source ⊆ t.baseSet)

private def chartCoeffFun (s : Cₛ^n⟮I; F, V⟯) (y : E) : F := by
  classical
  exact if y ∈ c.target then t.continuousLinearMapAt ℝ (c.symm y) (s (c.symm y)) else 0

omit [ContMDiffVectorBundle n F V I] in
private theorem chartCoeffFun_of_mem (s : Cₛ^n⟮I; F, V⟯) {y : E} (hy : y ∈ c.target) :
    chartCoeffFun t c s y = t.continuousLinearMapAt ℝ (c.symm y) (s (c.symm y)) := by
  simp [chartCoeffFun, hy]

omit [ContMDiffVectorBundle n F V I] in
private theorem chartCoeffFun_of_notMem (s : Cₛ^n⟮I; F, V⟯) {y : E} (hy : y ∉ c.target) :
    chartCoeffFun t c s y = 0 := by
  simp [chartCoeffFun, hy]

omit [ContMDiffVectorBundle n F V I] in
private theorem chartCoeffFun_eq_zero {L₀ : Set E} (s : Cₛ^n⟮I; F, V⟯)
    (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) {y : E} (hy : y ∉ L₀) :
    chartCoeffFun t c s y = 0 := by
  by_cases hyt : y ∈ c.target
  · simp [chartCoeffFun, hyt, hs y hyt hy]
  · simp [chartCoeffFun, hyt]

include hc_symm in
/-- **Sections read in a chart and a frame are smooth.** The frame coefficients
`y ↦ t (s (c⁻¹ y))` of a `C^n` section `s`, read through the inverse of a chart `c` with `C^n`
inverse, are `C^n` at every point `y` of the chart target with `c⁻¹ y` in the base set of the
frame `t`. -/
theorem _root_.OpenPartialHomeomorph.contDiffAt_continuousLinearMapAt_symm_apply
    (s : Cₛ^n⟮I; F, V⟯) {y : E} (hy : y ∈ c.target) (hys : c.symm y ∈ t.baseSet) :
    ContDiffAt ℝ n (fun y ↦ t.continuousLinearMapAt ℝ (c.symm y) (s (c.symm y))) y := by
  have hsy := ((t.contMDiffAt_section_iff hys).1 (s.contMDiff _)).comp y
    (hc_symm.contMDiffAt (c.open_target.mem_nhds hy))
  refine (contMDiffAt_iff_contDiffAt.1 hsy).congr_of_eventuallyEq ?_
  filter_upwards [(c.continuousAt_symm hy).preimage_mem_nhds (t.open_baseSet.mem_nhds hys)]
    with z hz
  exact t.continuousLinearMapAt_apply_of_mem (R := ℝ) hz _

include hc_symm hct in
private theorem contDiff_chartCoeffFun {L₀ : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target)
    (s : Cₛ^n⟮I; F, V⟯) (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) :
    ContDiff ℝ n (chartCoeffFun t c s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ c.target
  · refine (c.contDiffAt_continuousLinearMapAt_symm_apply t hc_symm s hy
      (hct (c.map_target hy))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact chartCoeffFun_of_mem t c s hz
  · have hyL₀ : y ∉ (L₀ : Set E) := fun h ↦ hy (hL₀ h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [L₀.isCompact.isClosed.isOpen_compl.mem_nhds hyL₀] with z hz
    exact chartCoeffFun_eq_zero t c s hs hz

/-- Read a `C^n` section on a chart target in a bundle frame as a supported test function in `E`,
given a compact subset `L₀` of the chart target outside which the section vanishes on the chart
target. -/
def chartCoeff {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target) (hL₀L : (L₀ : Set E) ⊆ L)
    (s : Cₛ^n⟮I; F, V⟯) (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) :
    𝓓^{n}_{L}(E, F) :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_chartCoeffFun t c hc_symm hct hL₀ s hs) fun _ hy ↦ by
      by_contra hyL
      exact hy (chartCoeffFun_eq_zero t c s hs fun h ↦ hyL (hL₀L h))

/-- On the chart target, `chartCoeff` evaluates the bundle frame on the section at the
inverse-chart point. -/
theorem chartCoeff_apply_of_mem {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target)
    (hL₀L : (L₀ : Set E) ⊆ L) (s : Cₛ^n⟮I; F, V⟯)
    (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) {y : E} (hy : y ∈ c.target) :
    t.chartCoeff c hc_symm hct hL₀ hL₀L s hs y =
      t.continuousLinearMapAt ℝ (c.symm y) (s (c.symm y)) :=
  chartCoeffFun_of_mem t c s hy

/-- Outside the chart target, `chartCoeff` vanishes. -/
@[simp]
theorem chartCoeff_apply_of_notMem {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target)
    (hL₀L : (L₀ : Set E) ⊆ L) (s : Cₛ^n⟮I; F, V⟯)
    (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) {y : E} (hy : y ∉ c.target) :
    t.chartCoeff c hc_symm hct hL₀ hL₀L s hs y = 0 :=
  chartCoeffFun_of_notMem t c s hy

/-- Outside `L₀`, `chartCoeff` vanishes. -/
theorem chartCoeff_eq_zero {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target)
    (hL₀L : (L₀ : Set E) ⊆ L) (s : Cₛ^n⟮I; F, V⟯)
    (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) {y : E} (hy : y ∉ L₀) :
    t.chartCoeff c hc_symm hct hL₀ hL₀L s hs y = 0 :=
  chartCoeffFun_eq_zero t c s hs hy

omit [ContMDiffVectorBundle n F V I] in
private theorem chartCoeffFun_add (s₁ s₂ : Cₛ^n⟮I; F, V⟯) (y : E) :
    chartCoeffFun t c (s₁ + s₂) y = chartCoeffFun t c s₁ y + chartCoeffFun t c s₂ y := by
  by_cases hy : y ∈ c.target <;> simp [chartCoeffFun, hy]

omit [ContMDiffVectorBundle n F V I] in
private theorem chartCoeffFun_smul (a : ℝ) (s : Cₛ^n⟮I; F, V⟯) (y : E) :
    chartCoeffFun t c (a • s) y = a • chartCoeffFun t c s y := by
  by_cases hy : y ∈ c.target <;> simp [chartCoeffFun, hy]

/-- The unweighted chart coefficient map as an `ℝ`-linear map on sections vanishing outside `L₀`
on the chart target. -/
def chartCoeffLinearMap {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target)
    (hL₀L : (L₀ : Set E) ⊆ L) :
    zeroOffInChart I F n V c L₀ →ₗ[ℝ] 𝓓^{n}_{L}(E, F) where
  toFun s := t.chartCoeff c hc_symm hct hL₀ hL₀L s.val (mem_zeroOffInChart.1 s.property)
  map_add' s₁ s₂ := by
    ext y
    exact chartCoeffFun_add t c s₁.val s₂.val y
  map_smul' a s := by
    ext y
    exact chartCoeffFun_smul t c a s.val y

/-- Evaluation of `chartCoeffLinearMap` agrees with `chartCoeff`. -/
@[simp]
theorem chartCoeffLinearMap_apply {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target)
    (hL₀L : (L₀ : Set E) ⊆ L) (s : zeroOffInChart I F n V c L₀) :
    t.chartCoeffLinearMap c hc_symm hct hL₀ hL₀L s =
      t.chartCoeff c hc_symm hct hL₀ hL₀L s.val (mem_zeroOffInChart.1 s.property) :=
  (rfl)

/-- Extending the unweighted chart coefficients of a section that vanishes outside the chart source
recovers the original section. -/
theorem chartTestSection_ofSupportedIn_chartCoeff [T2Space M]
    (hc : ContMDiffOn I 𝓘(ℝ, E) n c c.source)
    {L₀ L : Compacts E} (hL₀ : (L₀ : Set E) ⊆ c.target) (hL₀L : (L₀ : Set E) ⊆ L)
    (hL : (L : Set E) ⊆ c.target) (s : Cₛ^n⟮I; F, V⟯)
    (hs : ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0) (hs_compl : ∀ x ∉ c.source, s x = 0) :
    (t.chartTestSection c hc hct
      (TestFunction.ofSupportedIn hL (t.chartCoeff c hc_symm hct hL₀ hL₀L s hs))).val = s := by
  ext x
  by_cases hx : x ∈ c.source
  · rw [chartTestSection_apply_of_mem t c hc hct _ hx, TestFunction.coe_ofSupportedIn,
      chartCoeff_apply_of_mem t c hc_symm hct hL₀ hL₀L s hs (c.map_source hx), c.left_inv hx,
      t.symmL_continuousLinearMapAt (hct hx)]
  · rw [chartTestSection_apply_of_notMem t c hc hct _ hx]
    exact (hs_compl x hx).symm

/-- Read a `C^n` section supported in a compact subset `K` of a chart source as a supported test
function in `E`, via the inverse chart and the bundle frame. -/
def chartTestCoeff {K : Compacts M} (hK : (K : Set M) ⊆ c.source)
    {L : Compacts E} (hKL : c '' (K : Set M) ⊆ L) :
    supportedIn I F n V K →ₗ[ℝ] 𝓓^{n}_{L}(E, F) :=
  (t.chartCoeffLinearMap c hc_symm hct (c.imageCompact_subset_target hK)
    (c.coe_imageCompact hK ▸ hKL)).comp
    (Submodule.inclusion (supportedIn_le_zeroOffInChart c hK))

/-- `chartTestCoeff` factors through `chartCoeffLinearMap` via the support inclusion into
`zeroOffInChart`. -/
theorem chartTestCoeff_eq_comp {K : Compacts M} (hK : (K : Set M) ⊆ c.source)
    {L : Compacts E} (hKL : c '' (K : Set M) ⊆ L) :
    t.chartTestCoeff c hc_symm hct hK hKL =
      (t.chartCoeffLinearMap c hc_symm hct (c.imageCompact_subset_target hK)
        (c.coe_imageCompact hK ▸ hKL)).comp
        (Submodule.inclusion (supportedIn_le_zeroOffInChart c hK)) :=
  (rfl)

/-- On the chart target, `chartTestCoeff` evaluates the bundle frame on the section at the
inverse-chart point. -/
theorem chartTestCoeff_apply_of_mem {K : Compacts M} (hK : (K : Set M) ⊆ c.source)
    {L : Compacts E} (hKL : c '' (K : Set M) ⊆ L)
    (s : supportedIn I F n V K) {y : E} (hy : y ∈ c.target) :
    t.chartTestCoeff c hc_symm hct hK hKL s y =
      t.continuousLinearMapAt ℝ (c.symm y) (s.val (c.symm y)) :=
  chartCoeff_apply_of_mem t c hc_symm hct (c.imageCompact_subset_target hK)
    (c.coe_imageCompact hK ▸ hKL) s.val
    (mem_zeroOffInChart.1 (supportedIn_le_zeroOffInChart c hK s.property)) hy

/-- Outside the chart target, `chartTestCoeff` vanishes. -/
@[simp]
theorem chartTestCoeff_apply_of_notMem {K : Compacts M} (hK : (K : Set M) ⊆ c.source)
    {L : Compacts E} (hKL : c '' (K : Set M) ⊆ L)
    (s : supportedIn I F n V K) {y : E} (hy : y ∉ c.target) :
    t.chartTestCoeff c hc_symm hct hK hKL s y = 0 :=
  chartCoeff_apply_of_notMem t c hc_symm hct (c.imageCompact_subset_target hK)
    (c.coe_imageCompact hK ▸ hKL) s.val
    (mem_zeroOffInChart.1 (supportedIn_le_zeroOffInChart c hK s.property)) hy

/-- Extending the chart coefficients of a section supported inside the chart source recovers the
original section. -/
theorem chartTestSection_ofSupportedIn_chartTestCoeff [T2Space M]
    (hc : ContMDiffOn I 𝓘(ℝ, E) n c c.source)
    {K : Compacts M} (hK : (K : Set M) ⊆ c.source)
    {L : Compacts E} (hKL : c '' (K : Set M) ⊆ L) (hL : (L : Set E) ⊆ c.target)
    (s : supportedIn I F n V K) :
    t.chartTestSection c hc hct
      (TestFunction.ofSupportedIn hL (t.chartTestCoeff c hc_symm hct hK hKL s)) =
      ofSupportedIn K s := by
  refine Subtype.ext ?_
  rw [ofSupportedIn_apply]
  exact t.chartTestSection_ofSupportedIn_chartCoeff c hc_symm hct hc
    (c.imageCompact_subset_target hK) (c.coe_imageCompact hK ▸ hKL) hL s.val
    (mem_zeroOffInChart.1 (supportedIn_le_zeroOffInChart c hK s.property))
    fun _ hx ↦ s.val.eq_zero_of_notMem_tsupport fun h ↦ hx (hK (mem_supportedIn.1 s.property h))

/-- Reading back an extended supported test function recovers it identically. -/
theorem chartTestCoeff_chartTestSection_ofSupportedIn [T2Space M]
    (hc : ContMDiffOn I 𝓘(ℝ, E) n c c.source)
    {L : Compacts E} (hL : (L : Set E) ⊆ c.target)
    {K : Compacts M} (hK : (K : Set M) ⊆ c.source) (hKL : c '' (K : Set M) ⊆ L)
    (hLK : c.symm '' (L : Set E) ⊆ K) (φ : 𝓓^{n}_{L}(E, F)) :
    t.chartTestCoeff c hc_symm hct hK hKL
      ⟨(t.chartTestSection c hc hct (TestFunction.ofSupportedIn hL φ)).val,
        t.chartTestSection_ofSupportedIn_mem_supportedIn c hc hct hL hLK φ⟩ = φ := by
  ext y
  by_cases hy : y ∈ c.target
  · rw [chartTestCoeff_apply_of_mem t c hc_symm hct hK hKL _ hy,
      continuousLinearMapAt_chartTestSection t c hc hct _ (c.map_target hy),
      c.right_inv hy, TestFunction.coe_ofSupportedIn]
  · rw [chartTestCoeff_apply_of_notMem t c hc_symm hct hK hKL _ hy]
    exact (φ.zero_on_compl fun h ↦ hy (hL h)).symm

end ChartCoeff

end Bundle.Trivialization

namespace OpenPartialHomeomorph

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- **Reading a function supported in a chart.** A smooth function `ψ` with compact support in the
source of a chart `c` with smooth inverse is read in the chart as a test function on the chart
target, supported in the image of the support of `ψ`. -/
theorem exists_testFunction_apply_eq {c : OpenPartialHomeomorph X E}
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) {ψ : C^∞⟮I, X; ℝ⟯}
    (hψc : HasCompactSupport ψ) (hψ : tsupport ψ ⊆ c.source) :
    ∃ ψ' : 𝓓(⟨c.target, c.open_target⟩, ℝ), tsupport ψ' ⊆ c '' tsupport ψ ∧
      ∀ x ∈ c.source, ψ' (c x) = ψ x := by
  -- A cutoff `θ` equal to `1` near the compact set `c (supp ψ)`, and `ψ' = (ψ ∘ c⁻¹) · θ`.
  have hC : IsCompact (c '' tsupport ψ) :=
    hψc.isCompact.image_of_continuousOn (c.continuousOn.mono hψ)
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨c.target, c.open_target⟩) (n := ⊤) hC
    (image_subset_iff.2 fun p hp ↦ c.map_source (hψ hp))
  have hg : ContDiffOn ℝ ∞ (ψ ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiff.comp_contMDiffOn hcs)
  refine ⟨TestFunction.smulLeftCLMOfContDiffOn hg θ, ?_, fun x hx ↦ ?_⟩
  · refine closure_minimal (fun z hz ↦ ?_) hC.isClosed
    rw [Function.mem_support, TestFunction.smulLeftCLMOfContDiffOn_apply, smul_eq_mul] at hz
    have hzt : z ∈ c.target := θ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hz))
    exact ⟨c.symm z, subset_tsupport _ (left_ne_zero_of_mul hz), c.right_inv hzt⟩
  · rw [TestFunction.smulLeftCLMOfContDiffOn_apply, Function.comp_apply, c.left_inv hx,
      smul_eq_mul, mul_comm]
    exact TauCeti.mul_eq_right_of_ne_zero_imp_eq_one fun hψx ↦
      hθ.self_of_nhdsSet _ (mem_image_of_mem c (subset_tsupport _ hψx))

end OpenPartialHomeomorph

namespace ContMDiffMap

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]

/-- The reading `z ↦ χ (c⁻¹ z)` of a cutoff `χ` supported in the source of `c` and over the source
of `c'` is a test function on `f.chartPreimage c c'`, supported in `c (supp χ)`. -/
theorem exists_testFunction_eq_comp_symm (f : C^∞⟮I, X; J, Y⟯) {c : OpenPartialHomeomorph X E}
    {c' : OpenPartialHomeomorph Y E'} (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) (hχc : tsupport χ ⊆ c.source ∩ f ⁻¹' c'.source) :
    ∃ χ' : 𝓓(f.chartPreimage c c', ℝ), (∀ z ∈ f.chartPreimage c c', χ' z = χ (c.symm z)) ∧
      tsupport χ' ⊆ c '' tsupport χ := by
  set L := c '' tsupport χ
  have hL : IsCompact L := hχ.image_of_continuousOn (c.continuousOn.mono fun x hx ↦ (hχc hx).1)
  have hLΩ : L ⊆ f.chartPreimage c c' := by
    rintro _ ⟨x, hx, rfl⟩
    exact f.map_mem_chartPreimage (hχc hx).1 (hχc hx).2
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hL hLΩ
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (χ ∘ c.symm) (f.chartPreimage c c') := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hcs' : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm (f.chartPreimage c c') :=
      hcs.mono fun _ hz ↦ (f.mem_chartPreimage.1 hz).1
    exact (χ.contMDiff.comp_contMDiffOn hcs').of_le (by simp)
  obtain ⟨χ', hχ'⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hg θ
  -- Off `L`, the reading of `χ` vanishes on the chart target.
  have hzero {z : E} (hz : z ∈ c.target) (hzL : z ∉ L) : χ (c.symm z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hzL ⟨_, h, c.right_inv hz⟩
  refine ⟨χ', fun z hz ↦ ?_, closure_minimal (fun z hz ↦ ?_) hL.isClosed⟩
  · rw [hχ']
    by_cases hzL : z ∈ L
    · simp [hθ.self_of_nhdsSet z hzL]
    · simp [hzero (f.mem_chartPreimage.1 hz).1 hzL]
  · by_contra hzL
    have hzΩ : z ∈ f.chartPreimage c c' := by
      by_contra h
      exact hz (by
        rw [hχ']
        simp [image_eq_zero_of_notMem_tsupport fun h' ↦ h (θ.tsupport_subset h')])
    exact hz (by rw [hχ']; simp [hzero (f.mem_chartPreimage.1 hzΩ).1 hzL])

end ContMDiffMap
