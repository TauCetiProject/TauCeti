/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Topology.Compactness.Normed
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Parametric integrals with a fixed compact support

Let `X` be a topological space with a Borel measure finite on compact sets, and let `D t x`
take values in a normed space over `𝕜 = ℝ` or `ℂ`. Suppose `D t` is continuous and vanishes
outside a fixed compact set for parameters in a normed space near `t₀`. A jointly continuous
parameter derivative can then be integrated to compute the derivative of the integral.

On an open parameter domain, the integral is `C¹` when the first parameter derivative is
jointly continuous, and `C²` when both the first and second are jointly continuous. The
second derivative is also computed by integration. A general successor step reduces higher
regularity to the regularity of the integral of the first parameter derivative.

For a compactly supported `C¹` function `Φ` on a product `H × Y` of normed spaces, the derivative
of `t ↦ ∫ y, Φ (t, y)` is the integral of the derivative of `t ↦ Φ (t, y)`
(`hasFDerivAt_integral_of_contDiff_of_hasCompactSupport`,
`fderiv_integral_apply_of_contDiff_of_hasCompactSupport`), and these slice derivatives are
integrable (`integrable_fderiv_of_contDiff_of_hasCompactSupport`). For a real inner product
space, the same holds for the pairing `t ↦ ∫ y, ⟪κ y, Φ (t, y)⟫` with a continuous field `κ`
(`fderiv_integral_inner_apply_of_contDiff_of_hasCompactSupport`), whose integrand is integrable
(`integrable_inner_fderiv_apply_of_contDiff_of_hasCompactSupport`). For a real time parameter the
field `κ` need only be locally integrable
(`hasDerivAt_integral_inner_of_locallyIntegrable`): the pairing of a locally integrable field with
the time slices of a moving test function is differentiable in time.

The lemmas `integrable_of_hasFDerivAt_of_compact_support` and
`integrable_of_hasFDerivAt_of_hasFDerivAt_of_compact_support` give integrability of the first
and second parameter derivatives, including when the support hypothesis holds only on a
neighbourhood of the parameter. Parallel `HasDerivAt`/`deriv` lemmas provide integrability,
differentiation, and `C¹`/`C²`/successor regularity for scalar parameters in `𝕜`; in particular,
`integrable_of_hasDerivAt_of_compact_support` and
`integrable_of_hasDerivAt_of_hasDerivAt_of_compact_support` give scalar derivative integrability.
Directional evaluation of the first derivative integral uses `ContinuousLinearMap.integral_apply`;
the corresponding two-direction formula uses `ContinuousLinearMap.integral_apply_apply`.
-/

public section

open MeasureTheory Set Function Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace TauCeti

private theorem fderiv_eq_zero_of_support {𝕜 H E X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set H} {K : Set X}
    {D : H → X → E} {t₀ : H} {x : X} {f' : H →L[𝕜] E} (hU : U ∈ 𝓝 t₀)
    (hderiv : HasFDerivAt (D · x) f' t₀)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) (hx : x ∉ K) : f' = 0 :=
  hderiv.eq_zero_of_eventually_const (Filter.Eventually.mono hU fun t ht ↦ hsupp t ht x hx)

section Integrability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {𝕜 E : Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {U : Set H} {K : Set X} {D : H → X → E} {D₁ : X → H →L[𝕜] E}

/-- A continuous parameter derivative of a family supported in a fixed compact set near the
parameter is integrable, without a completeness assumption on the codomain. -/
theorem integrable_of_hasFDerivAt_of_compact_support {t₀ : H} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD₁ : Continuous D₁)
    (hderiv : ∀ x, HasFDerivAt (D · x) (D₁ x) t₀)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) : Integrable D₁ μ := by
  apply hD₁.integrable_of_support_subset_isCompact hK
  exact support_subset_iff'.2 fun x hx ↦
    fderiv_eq_zero_of_support hU (hderiv x) hsupp hx

/-- A continuous second parameter derivative of a family supported in a fixed compact set
near the parameter is integrable, without a completeness assumption on the codomain. -/
theorem integrable_of_hasFDerivAt_of_hasFDerivAt_of_compact_support
    {D₁ : H → X → H →L[𝕜] E} {D₂ : X → H →L[𝕜] H →L[𝕜] E}
    {t₀ : H} (hU : U ∈ 𝓝 t₀) (hK : IsCompact K) (hD₂ : Continuous D₂)
    (hderiv₁ : ∀ t ∈ U, ∀ x, HasFDerivAt (D · x) (D₁ t x) t)
    (hderiv₂ : ∀ x, HasFDerivAt (D₁ · x) (D₂ x) t₀)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) : Integrable D₂ μ := by
  apply integrable_of_hasFDerivAt_of_compact_support
    (interior_mem_nhds.2 hU) hK hD₂ hderiv₂
  exact fun t ht x hx ↦ fderiv_eq_zero_of_support (mem_interior_iff_mem_nhds.1 ht)
    (hderiv₁ t (interior_subset ht) x) hsupp hx

/-- A continuous scalar parameter derivative of a family supported in a fixed compact set
near the parameter is integrable, without a completeness assumption on the codomain. -/
theorem integrable_of_hasDerivAt_of_compact_support
    {U : Set 𝕜} {D : 𝕜 → X → E} {D₁ : X → E} {t₀ : 𝕜} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD₁ : Continuous D₁)
    (hderiv : ∀ x, HasDerivAt (D · x) (D₁ x) t₀)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) : Integrable D₁ μ := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  exact e.integrable_comp_iff.1 (integrable_of_hasFDerivAt_of_compact_support
    (D₁ := fun x ↦ e (D₁ x)) hU hK (e.continuous.comp hD₁)
    (fun x ↦ (hderiv x).hasFDerivAt) hsupp)

/-- A continuous second scalar parameter derivative of a family supported in a fixed compact
set near the parameter is integrable, without a completeness assumption on the codomain. -/
theorem integrable_of_hasDerivAt_of_hasDerivAt_of_compact_support
    {U : Set 𝕜} {D D₁ : 𝕜 → X → E} {D₂ : X → E} {t₀ : 𝕜} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD₂ : Continuous D₂)
    (hderiv₁ : ∀ t ∈ U, ∀ x, HasDerivAt (D · x) (D₁ t x) t)
    (hderiv₂ : ∀ x, HasDerivAt (D₁ · x) (D₂ x) t₀)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) : Integrable D₂ μ := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  let e₁ := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜 →L[𝕜] E)
  have h := integrable_of_hasFDerivAt_of_hasFDerivAt_of_compact_support (μ := μ)
    (D₁ := fun t x ↦ e (D₁ t x)) (D₂ := fun x ↦ e₁ (e (D₂ x))) hU hK
    (e₁.continuous.comp (e.continuous.comp hD₂))
    (fun t ht x ↦ (hderiv₁ t ht x).hasFDerivAt)
    (fun x ↦ (e.hasFDerivAt.comp_hasDerivAt t₀ (hderiv₂ x)).hasFDerivAt) hsupp
  apply e.integrable_comp_iff.1
  simpa [e₁] using h.apply_continuousLinearMap (1 : 𝕜)

end Integrability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {U : Set H} {K : Set X} {D : H → X → E} {D₁ : H → X → H →L[𝕜] E}
  {D₂ : H → X → H →L[𝕜] H →L[𝕜] E}

/-- **Differentiation under the integral sign with a fixed compact support.** Suppose `D t`
is continuous and vanishes outside a fixed compact set for parameters in a neighbourhood of
`t₀`. If its parameter derivative `D₁` is jointly continuous there, then the integral has
derivative equal to the integral of `D₁ t₀`. -/
theorem hasFDerivAt_integral_of_compact_support {t₀ : H} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ))
    (hderiv : ∀ t ∈ U, ∀ x, HasFDerivAt (D · x) (D₁ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    HasFDerivAt (fun t ↦ ∫ x, D t x ∂μ) (∫ x, D₁ t₀ x ∂μ) t₀ := by
  classical
  have ht₀ := mem_of_mem_nhds hU
  have ht₀i : t₀ ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hUi : IsOpen (interior U ×ˢ (univ : Set X)) := isOpen_interior.prod isOpen_univ
  have hD₁i := hD₁.mono (prod_mono interior_subset (Subset.refl univ))
  obtain ⟨C, hC⟩ := hK.exists_eventually_norm_le hUi
    (fun x _ ↦ hD₁i.continuousAt (hUi.mem_nhds ⟨ht₀i, mem_univ x⟩))
    (fun x _ ↦ ⟨ht₀i, mem_univ x⟩)
  have hS : {t | t ∈ interior U ∧ ∀ x ∈ K, ‖D₁ t x‖ ≤ C} ∈ 𝓝 t₀ := by
    filter_upwards [interior_mem_nhds.2 hU, hC] with t ht hCt
    exact ⟨ht, fun x hx ↦ (hCt x hx).2⟩
  have hzero (t : H) (ht : t ∈ interior U) (x : X) (hx : x ∉ K) : D₁ t x = 0 :=
    fderiv_eq_zero_of_support (mem_interior_iff_mem_nhds.1 ht)
      (hderiv t (interior_subset ht) x) hsupp hx
  have hmeas : ∀ t ∈ U, StronglyMeasurable (D t) := fun t ht ↦
    (hD t ht).stronglyMeasurable_of_support_subset_isCompact hK
      (support_subset_iff'.2 (hsupp t ht))
  have hD₁t : Continuous (D₁ t₀) := continuousOn_univ.1 (hD₁.uncurry_left t₀ ht₀)
  have hbound : Integrable ((toMeasurable μ K).indicator fun _ ↦ max C 0) μ := by
    refine (integrableOn_const ?_).integrable_indicator (measurableSet_toMeasurable μ K)
    simpa only [measure_toMeasurable] using hK.measure_ne_top
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hS
    ?_ ?_ (integrable_of_hasFDerivAt_of_compact_support hU hK hD₁t
      (hderiv t₀ ht₀) hsupp).aestronglyMeasurable
    (ae_of_all _ fun x t ht ↦ ?_) hbound
    (ae_of_all _ fun x t ht ↦ hderiv t (interior_subset ht.1) x)
  · filter_upwards [hU] with t ht using (hmeas t ht).aestronglyMeasurable
  · exact (hD t₀ ht₀).integrable_of_support_subset_isCompact hK
      (support_subset_iff'.2 (hsupp t₀ ht₀))
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem (subset_toMeasurable μ K hx)]
      exact (ht.2 x hx).trans (le_max_left _ _)
    · rw [hzero t ht.1 x hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) _

/-- If the integral of the parameter derivative is `C^n`, then a family of continuous
functions with fixed compact support and jointly continuous parameter derivative has a
`C^(n+1)` integral. -/
theorem contDiffOn_succ_integral_of_compact_support {n : ℕ∞} (hU : IsOpen U)
    (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ))
    (hderiv : ∀ t ∈ U, ∀ x, HasFDerivAt (D · x) (D₁ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0)
    (hI₁ : ContDiffOn 𝕜 n (fun t ↦ ∫ x, D₁ t x ∂μ) U) :
    ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) (fun t ↦ ∫ x, D t x ∂μ) U := by
  have h₁ := fun (t : H) (ht : t ∈ U) ↦
    hasFDerivAt_integral_of_compact_support (μ := μ) (hU.mem_nhds ht) hK hD hD₁ hderiv hsupp
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
    ⟨fun t ht ↦ (h₁ t ht).differentiableAt.differentiableWithinAt, by simp,
      hI₁.congr fun t ht ↦ (h₁ t ht).fderiv⟩

/-- A family of continuous functions with fixed compact support and jointly continuous
parameter derivative has a `C¹` integral on its open parameter domain. -/
theorem contDiffOn_one_integral_of_compact_support (hU : IsOpen U) (hK : IsCompact K)
    (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ))
    (hderiv : ∀ t ∈ U, ∀ x, HasFDerivAt (D · x) (D₁ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    ContDiffOn 𝕜 1 (fun t ↦ ∫ x, D t x ∂μ) U := by
  apply contDiffOn_succ_integral_of_compact_support (n := 0) hU hK hD hD₁ hderiv hsupp
  refine contDiffOn_zero.2 (continuousOn_integral_of_compact_support hK hD₁ ?_)
  exact fun t x ht hx ↦ fderiv_eq_zero_of_support (hU.mem_nhds ht) (hderiv t ht x) hsupp hx

/-- **Second differentiation under the integral sign with a fixed compact support.**
For continuous `D t` with fixed compact support near `t₀`, jointly continuous first and second
parameter derivatives can both be integrated to compute the derivative of the Fréchet
derivative of the integral. -/
theorem hasFDerivAt_fderiv_integral_of_compact_support {t₀ : H} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ)) (hD₂ : ContinuousOn (uncurry D₂) (U ×ˢ univ))
    (hderiv₁ : ∀ t ∈ U, ∀ x, HasFDerivAt (D · x) (D₁ t x) t)
    (hderiv₂ : ∀ t ∈ U, ∀ x, HasFDerivAt (D₁ · x) (D₂ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    HasFDerivAt (fderiv 𝕜 fun t ↦ ∫ x, D t x ∂μ) (∫ x, D₂ t₀ x ∂μ) t₀ := by
  have hUi : interior U ∈ 𝓝 t₀ := interior_mem_nhds.2 hU
  have hsupp₁ : ∀ t ∈ interior U, ∀ x ∉ K, D₁ t x = 0 := fun t ht x hx ↦
    fderiv_eq_zero_of_support (mem_interior_iff_mem_nhds.1 ht)
      (hderiv₁ t (interior_subset ht) x) hsupp hx
  have h₂ := hasFDerivAt_integral_of_compact_support (μ := μ) hUi hK
    (fun t ht ↦ continuousOn_univ.1 (hD₁.uncurry_left t (interior_subset ht)))
    (hD₂.mono (prod_mono interior_subset (Subset.refl univ)))
    (fun t ht ↦ hderiv₂ t (interior_subset ht)) hsupp₁
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [hUi] with t ht
  exact (hasFDerivAt_integral_of_compact_support
    (mem_interior_iff_mem_nhds.1 ht) hK hD hD₁ hderiv₁ hsupp).fderiv

/-- **`C²` parametric integrals with a fixed compact support.** A family of continuous
functions with fixed compact support and jointly continuous first and second parameter
derivatives has a `C²` integral on its open parameter domain. -/
theorem contDiffOn_two_integral_of_compact_support (hU : IsOpen U) (hK : IsCompact K)
    (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ)) (hD₂ : ContinuousOn (uncurry D₂) (U ×ˢ univ))
    (hderiv₁ : ∀ t ∈ U, ∀ x, HasFDerivAt (D · x) (D₁ t x) t)
    (hderiv₂ : ∀ t ∈ U, ∀ x, HasFDerivAt (D₁ · x) (D₂ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    ContDiffOn 𝕜 2 (fun t ↦ ∫ x, D t x ∂μ) U := by
  have hsupp₁ : ∀ t ∈ U, ∀ x ∉ K, D₁ t x = 0 := fun t ht x hx ↦
    fderiv_eq_zero_of_support (hU.mem_nhds ht) (hderiv₁ t ht x) hsupp hx
  exact contDiffOn_succ_integral_of_compact_support (n := 1) hU hK hD hD₁ hderiv₁ hsupp
    (contDiffOn_one_integral_of_compact_support hU hK
      (fun t ht ↦ continuousOn_univ.1 (hD₁.uncurry_left t ht)) hD₂ hderiv₂ hsupp₁)

section Product

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {Φ : H × Y → E}

omit [NormedSpace ℝ E] in
/-- The slices `t ↦ Φ (t, y)` vanish for `y` off the projection of the support of `Φ`. -/
private theorem slice_eq_zero_of_notMem (t : H) {y : Y} (hy : y ∉ Prod.snd '' tsupport Φ) :
    Φ (t, y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y), h, rfl⟩

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]

omit [NormedSpace ℝ E] in
/-- The derivatives of the slices `t ↦ Φ (t, y)` of a compactly supported `C¹` function `Φ` on a
product are integrable. -/
theorem integrable_fderiv_of_contDiff_of_hasCompactSupport (hΦ : ContDiff 𝕜 1 Φ)
    (hΦc : HasCompactSupport Φ) (t₀ : H) :
    Integrable (fun y ↦ fderiv 𝕜 (fun t ↦ Φ (t, y)) t₀) ν := by
  have hΦd := hΦ.differentiable one_ne_zero
  rw [funext fun y ↦ (hΦd (t₀, y)).hasFDerivAt_slice_fst.fderiv]
  exact integrable_of_hasFDerivAt_of_compact_support (D := fun t y ↦ Φ (t, y)) univ_mem
    (hΦc.isCompact.image continuous_snd)
    (((hΦ.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right t₀)).clm_comp
      continuous_const)
    (fun y ↦ (hΦd (t₀, y)).hasFDerivAt_slice_fst) fun t _ _ hy ↦ slice_eq_zero_of_notMem t hy

/-- **Differentiation under the integral sign for a compactly supported `C¹` function of two
variables.** If `Φ : H × Y → E` is `C¹` with compact support, the integral
`t ↦ ∫ y, Φ (t, y) ∂ν` has, at every `t₀`, the derivative obtained by integrating the derivative
of `t ↦ Φ (t, y)` at `t₀`. -/
theorem hasFDerivAt_integral_of_contDiff_of_hasCompactSupport (hΦ : ContDiff 𝕜 1 Φ)
    (hΦc : HasCompactSupport Φ) (t₀ : H) :
    HasFDerivAt (fun t ↦ ∫ y, Φ (t, y) ∂ν) (∫ y, fderiv 𝕜 (fun t ↦ Φ (t, y)) t₀ ∂ν) t₀ := by
  have hΦd := hΦ.differentiable one_ne_zero
  rw [funext fun y ↦ (hΦd (t₀, y)).hasFDerivAt_slice_fst.fderiv]
  exact hasFDerivAt_integral_of_compact_support (D := fun t y ↦ Φ (t, y))
    (D₁ := fun t y ↦ (fderiv 𝕜 Φ (t, y)).comp (ContinuousLinearMap.inl 𝕜 H Y)) univ_mem
    (hΦc.isCompact.image continuous_snd)
    (fun t _ ↦ hΦ.continuous.comp (Continuous.prodMk_right t))
    ((hΦ.continuous_fderiv one_ne_zero).clm_comp continuous_const).continuousOn
    (fun t _ y ↦ (hΦd (t, y)).hasFDerivAt_slice_fst) fun t _ _ hy ↦ slice_eq_zero_of_notMem t hy

/-- **Differentiation under the integral sign for a compactly supported `C¹` function of two
variables, in a direction.** If `Φ : H × Y → E` is `C¹` with compact support, the derivative of
`t ↦ ∫ y, Φ (t, y) ∂ν` at `t₀` along `v` is the integral of the derivatives of `t ↦ Φ (t, y)` at
`t₀` along `v`. -/
theorem fderiv_integral_apply_of_contDiff_of_hasCompactSupport (hΦ : ContDiff 𝕜 1 Φ)
    (hΦc : HasCompactSupport Φ) (t₀ v : H) :
    fderiv 𝕜 (fun t ↦ ∫ y, Φ (t, y) ∂ν) t₀ v = ∫ y, fderiv 𝕜 (fun t ↦ Φ (t, y)) t₀ v ∂ν := by
  rw [(hasFDerivAt_integral_of_contDiff_of_hasCompactSupport hΦ hΦc t₀).fderiv,
    ContinuousLinearMap.integral_apply
      (integrable_fderiv_of_contDiff_of_hasCompactSupport hΦ hΦc t₀)]

end Product

section ProductInner

open scoped RealInnerProductSpace

variable {P Y F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y}
  [IsFiniteMeasureOnCompacts ν] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Φ : P × Y → F} {κ : Y → F}

/-- The pairing of a continuous field `κ` with the derivatives of the slices `t ↦ Φ (t, y)` of a
compactly supported `C¹` function `Φ` on a product is integrable. -/
theorem integrable_inner_fderiv_apply_of_contDiff_of_hasCompactSupport (hΦ : ContDiff ℝ 1 Φ)
    (hΦc : HasCompactSupport Φ) (hκ : Continuous κ) (t₀ v : P) :
    Integrable (fun y ↦ ⟪κ y, fderiv ℝ (fun t ↦ Φ (t, y)) t₀ v⟫) ν := by
  have hcont : Continuous fun y ↦ fderiv ℝ (fun t ↦ Φ (t, y)) t₀ v := by
    simp only [fun y ↦ ((hΦ.differentiable one_ne_zero) (t₀, y)).hasFDerivAt_slice_fst.fderiv]
    exact ((hΦ.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right t₀)).clm_apply
      continuous_const
  refine (hκ.inner hcont).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (hΦc.isCompact.image continuous_snd) fun y hy ↦ ?_)
  rw [funext fun t ↦ slice_eq_zero_of_notMem t hy]
  simp

/-- **Differentiation under the integral sign of a pairing.** For a continuous field `κ` and a
compactly supported `C¹` function `Φ` on a product, the derivative of
`t ↦ ∫ y, ⟪κ y, Φ (t, y)⟫ ∂ν` at `t₀` along `v` is the integral of the pairings of `κ` with the
derivatives of the slices `t ↦ Φ (t, y)` at `t₀` along `v`. -/
theorem fderiv_integral_inner_apply_of_contDiff_of_hasCompactSupport (hΦ : ContDiff ℝ 1 Φ)
    (hΦc : HasCompactSupport Φ) (hκ : Continuous κ) (t₀ v : P) :
    fderiv ℝ (fun t ↦ ∫ y, ⟪κ y, Φ (t, y)⟫ ∂ν) t₀ v =
      ∫ y, ⟪κ y, fderiv ℝ (fun t ↦ Φ (t, y)) t₀ v⟫ ∂ν := by
  have hΦd := hΦ.differentiable one_ne_zero
  set D₁ : P → Y → P →L[ℝ] ℝ := fun t y ↦
    (innerSL ℝ (κ y)).comp ((fderiv ℝ Φ (t, y)).comp (ContinuousLinearMap.inl ℝ P Y)) with hD₁def
  have hD₁ : Continuous (uncurry D₁) :=
    ((innerSL ℝ).continuous.comp (hκ.comp continuous_snd)).clm_comp
      ((hΦ.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  have hderiv (t : P) (y : Y) : HasFDerivAt (fun t ↦ ⟪κ y, Φ (t, y)⟫) (D₁ t y) t :=
    (innerSL ℝ (κ y)).hasFDerivAt.comp t (hΦd (t, y)).hasFDerivAt_slice_fst
  have hK := hΦc.isCompact.image continuous_snd
  have hsupp : ∀ t ∈ (univ : Set P), ∀ y ∉ Prod.snd '' tsupport Φ, ⟪κ y, Φ (t, y)⟫ = 0 :=
    fun t _ y hy ↦ by rw [slice_eq_zero_of_notMem t hy, inner_zero_right]
  rw [(hasFDerivAt_integral_of_compact_support (μ := ν) univ_mem hK
      (fun t _ ↦ hκ.inner (hΦ.continuous.comp (Continuous.prodMk_right t)))
      hD₁.continuousOn (fun t _ y ↦ hderiv t y) hsupp).fderiv,
    ContinuousLinearMap.integral_apply (integrable_of_hasFDerivAt_of_compact_support
      (D₁ := D₁ t₀) univ_mem hK (hD₁.comp (Continuous.prodMk_right t₀)) (hderiv t₀) hsupp)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [hD₁def, (hΦd (t₀, y)).hasFDerivAt_slice_fst.fderiv]

omit [IsFiniteMeasureOnCompacts ν] in
/-- **Differentiation under the integral sign of a pairing with a locally integrable field.** For a
locally integrable field `κ` and a compactly supported `C¹` function `Φ` on `ℝ × Y`, the function
`t ↦ ∫ y, ⟪κ y, Φ (t, y)⟫ ∂ν` has derivative `∫ y, ⟪κ y, ∂ₜΦ (t₀, y)⟫ ∂ν` at `t₀`, where
`∂ₜΦ (t, y) = DΦ (t, y) (1, 0)`. -/
theorem hasDerivAt_integral_inner_of_locallyIntegrable {Φ : ℝ × Y → F} (hΦ : ContDiff ℝ 1 Φ)
    (hΦc : HasCompactSupport Φ) (hκ : LocallyIntegrable κ ν) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y, ⟪κ y, Φ (t, y)⟫ ∂ν) (∫ y, ⟪κ y, fderiv ℝ Φ (t₀, y) (1, 0)⟫ ∂ν)
      t₀ := by
  set Φ' : ℝ × Y → F := fun p ↦ fderiv ℝ Φ p (1, 0)
  have hΦ' : Continuous Φ' := (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hΦc' : HasCompactSupport Φ' := (hΦc.fderiv ℝ).comp_left
    (g := fun A : ℝ × Y →L[ℝ] F ↦ A (1, 0)) (by simp)
  -- Pairing `κ` with the slices of a continuous compactly supported function is integrable.
  have hint {g : ℝ × Y → F} (hg : Continuous g) (hgc : HasCompactSupport g) (t : ℝ) :
      Integrable (fun y ↦ ⟪κ y, g (t, y)⟫) ν := by
    have hK : IsCompact (Prod.snd '' tsupport g) := hgc.isCompact.image continuous_snd
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Prod.snd '' tsupport g) ?_
      fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport (x := (t, y)) fun h ↦ hy ⟨_, h, rfl⟩, inner_zero_right]
    simpa only [Function.comp_apply, innerSL_apply_apply] using
      IntegrableOn.clm_apply_continuousOn ((innerSL ℝ).integrable_comp
        (hκ.integrableOn_isCompact hK)) (hg.comp (Continuous.prodMk_right t)).continuousOn hK
  obtain ⟨C, hC⟩ := hΦ'.bounded_above_of_compact_support hΦc'
  set K := Prod.snd '' tsupport Φ'
  have hK : IsCompact K := hΦc'.isCompact.image continuous_snd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F' := fun t y ↦ ⟪κ y, Φ' (t, y)⟫) (bound := K.indicator fun y ↦ ‖κ y‖ * C) univ_mem
    (Eventually.of_forall fun t ↦ (hint hΦ.continuous hΦc t).aestronglyMeasurable)
    (hint hΦ.continuous hΦc t₀) (hint hΦ' hΦc' t₀).aestronglyMeasurable
    (ae_of_all _ fun y t _ ↦ ?_)
    (IntegrableOn.integrable_indicator ((hκ.integrableOn_isCompact hK).norm.mul_const C)
      hK.measurableSet)
    (ae_of_all _ fun y t _ ↦ ((innerSL ℝ (κ y)).hasFDerivAt.comp_hasDerivAt t
      ((hΦ.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))))).2
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport (x := (t, y))
      fun h ↦ hy ⟨_, h, rfl⟩, inner_zero_right, norm_zero]

end ProductInner

section Scalar

variable {U : Set 𝕜} {D D₁ D₂ : 𝕜 → X → E}

/-- A scalar parameter derivative of a continuous family with fixed compact support and a
jointly continuous parameter derivative can be integrated to differentiate the integral. -/
theorem hasDerivAt_integral_of_compact_support {t₀ : 𝕜} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ))
    (hderiv : ∀ t ∈ U, ∀ x, HasDerivAt (D · x) (D₁ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    HasDerivAt (fun t ↦ ∫ x, D t x ∂μ) (∫ x, D₁ t₀ x ∂μ) t₀ := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  have h := hasFDerivAt_integral_of_compact_support (μ := μ)
    (D₁ := fun t x ↦ e (D₁ t x)) hU hK hD
    (e.continuous.comp_continuousOn hD₁) (fun t ht x ↦ (hderiv t ht x).hasFDerivAt) hsupp
  rw [e.integral_comp_comm (D₁ t₀)] at h
  exact hasDerivAt_iff_hasFDerivAt.2 h

/-- If the integral of the scalar parameter derivative is `C^n`, then a continuous family
with fixed compact support and jointly continuous derivative has a `C^(n+1)` integral. -/
theorem contDiffOn_succ_integral_of_hasDerivAt_of_compact_support {n : ℕ∞}
    (hU : IsOpen U) (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ))
    (hderiv : ∀ t ∈ U, ∀ x, HasDerivAt (D · x) (D₁ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0)
    (hI₁ : ContDiffOn 𝕜 n (fun t ↦ ∫ x, D₁ t x ∂μ) U) :
    ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) (fun t ↦ ∫ x, D t x ∂μ) U := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  apply contDiffOn_succ_integral_of_compact_support (D₁ := fun t x ↦ e (D₁ t x))
    hU hK hD (e.continuous.comp_continuousOn hD₁)
    (fun t ht x ↦ (hderiv t ht x).hasFDerivAt) hsupp
  simp_rw [e.integral_comp_comm]
  exact e.contDiff.comp_contDiffOn hI₁

/-- A continuous family with fixed compact support and jointly continuous scalar parameter
derivative has a `C¹` integral on its open parameter domain. -/
theorem contDiffOn_one_integral_of_hasDerivAt_of_compact_support
    (hU : IsOpen U) (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ))
    (hderiv : ∀ t ∈ U, ∀ x, HasDerivAt (D · x) (D₁ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    ContDiffOn 𝕜 1 (fun t ↦ ∫ x, D t x ∂μ) U := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  exact contDiffOn_one_integral_of_compact_support (D₁ := fun t x ↦ e (D₁ t x))
    hU hK hD (e.continuous.comp_continuousOn hD₁)
    (fun t ht x ↦ (hderiv t ht x).hasFDerivAt) hsupp

/-- A continuous family with fixed compact support and jointly continuous first and second
scalar parameter derivatives has a `C²` integral on its open parameter domain. -/
theorem contDiffOn_two_integral_of_hasDerivAt_of_compact_support
    (hU : IsOpen U) (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ)) (hD₂ : ContinuousOn (uncurry D₂) (U ×ˢ univ))
    (hderiv₁ : ∀ t ∈ U, ∀ x, HasDerivAt (D · x) (D₁ t x) t)
    (hderiv₂ : ∀ t ∈ U, ∀ x, HasDerivAt (D₁ · x) (D₂ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    ContDiffOn 𝕜 2 (fun t ↦ ∫ x, D t x ∂μ) U := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  let e₁ := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜 →L[𝕜] E)
  exact contDiffOn_two_integral_of_compact_support
    (D₁ := fun t x ↦ e (D₁ t x)) (D₂ := fun t x ↦ e₁ (e (D₂ t x))) hU hK hD
    (e.continuous.comp_continuousOn hD₁)
    (e₁.continuous.comp_continuousOn (e.continuous.comp_continuousOn hD₂))
    (fun t ht x ↦ (hderiv₁ t ht x).hasFDerivAt)
    (fun t ht x ↦ (e.hasFDerivAt.comp_hasDerivAt t (hderiv₂ t ht x)).hasFDerivAt) hsupp

/-- With a scalar parameter, jointly continuous first and second derivatives of a continuous
family with fixed compact support near `t₀` can both be integrated to compute the derivative
of the derivative of the integral. -/
theorem hasDerivAt_deriv_integral_of_compact_support {t₀ : 𝕜} (hU : U ∈ 𝓝 t₀)
    (hK : IsCompact K) (hD : ∀ t ∈ U, Continuous (D t))
    (hD₁ : ContinuousOn (uncurry D₁) (U ×ˢ univ)) (hD₂ : ContinuousOn (uncurry D₂) (U ×ˢ univ))
    (hderiv₁ : ∀ t ∈ U, ∀ x, HasDerivAt (D · x) (D₁ t x) t)
    (hderiv₂ : ∀ t ∈ U, ∀ x, HasDerivAt (D₁ · x) (D₂ t x) t)
    (hsupp : ∀ t ∈ U, ∀ x ∉ K, D t x = 0) :
    HasDerivAt (deriv fun t ↦ ∫ x, D t x ∂μ) (∫ x, D₂ t₀ x ∂μ) t₀ := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E)
  let e₁ := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜 →L[𝕜] E)
  have h := hasFDerivAt_fderiv_integral_of_compact_support (μ := μ)
    (D₁ := fun t x ↦ e (D₁ t x)) (D₂ := fun t x ↦ e₁ (e (D₂ t x))) hU hK hD
    (e.continuous.comp_continuousOn hD₁)
    (e₁.continuous.comp_continuousOn (e.continuous.comp_continuousOn hD₂))
    (fun t ht x ↦ (hderiv₁ t ht x).hasFDerivAt)
    (fun t ht x ↦ (e.hasFDerivAt.comp_hasDerivAt t (hderiv₂ t ht x)).hasFDerivAt) hsupp
  rw [ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (E := 𝕜 →L[𝕜] E)
    (F := 𝕜 →L[𝕜] 𝕜 →L[𝕜] E) e₁, e.integral_comp_comm] at h
  have h' := (e.symm.hasFDerivAt.comp t₀ h).hasDerivAt
  simpa [e, e₁, comp_def, fderiv_apply_one_eq_deriv] using h'

end Scalar

end TauCeti
