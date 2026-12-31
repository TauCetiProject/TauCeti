/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.SetToL1.ChangeMeasure
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Topology.EMetricSpace.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Naturality, homogeneity, bounds and uniform approximation of vector-measure integrals

The integral `∫ᵛ x, f x ∂[B; μ]` of Mathlib is natural in the measure: a continuous linear map `φ`
applied to the values of `μ` corresponds to a continuous linear map applied to the integral,
whenever the pairings are compatible (`map_integral_comp_eq_integral_mapRangeL`). As consequences,
the integral is homogeneous for scalars acting on the integrand or on the measure, whenever the
pairing is linear over those scalars.

Convergence in L¹ of the variation measure gives convergence of set integrals uniformly
over all sets (`tendstoUniformly_setIntegral_of_L1`). In particular this controls an entire
indefinite integral, including all its observation times, with one error estimate.
Likewise, the integral of a family of functions is Lipschitz in the parameter when the family is
Lipschitz in L¹ of the variation measure (`lipschitzWith_integral_of_lintegral_edist_le`).
The integral of a bounded function is also continuous in the measure, for the convergence in
variation, as long as the function is integrable against the limit measure and eventually against
the measures of the family (`tendstoUniformlyOn_setIntegral_of_tendsto_variation_sub`).

The measure can also vary: if the variation of `ν i - μ` on a set tends to `0`, and `f` is bounded
on this set and integrable there against `μ` and eventually against `ν i`, then its integrals over
this set against `ν i` converge to its integral against `μ`
(`tendsto_setIntegral_of_tendsto_variation_sub`).

The Cauchy–Schwarz inequality bounds the square of a set integral by the variation of the set and
the integral of `‖f‖²` against the variation measure (`eNorm_setIntegral_sq_le`).

## Main declarations

* `MeasureTheory.VectorMeasure.map_integral_comp_eq_integral_mapRangeL`: naturality of the
  vector-measure integral under continuous linear maps of the values.
* `MeasureTheory.VectorMeasure.integral_fun_smul_of_smul_left` and
  `MeasureTheory.VectorMeasure.integral_smul_vectorMeasure_of_smul_right`: homogeneity in the
  integrand and in the measure.
* `MeasureTheory.VectorMeasure.integral_smul_cbm`: homogeneity in the pairing.
* `MeasureTheory.VectorMeasure.dominatedFinMeasAdditive_transpose_of_variation_le`: if
  `|μ| ≤ C ν`, the set function `s ↦ B (·) (μ s)` is dominated by `C ‖B‖ ν`.
* `MeasureTheory.VectorMeasure.transpose_lsmul_apply`: the set function `s ↦ (c ↦ c • μ s)`
  underlying integration of scalar functions.
* `MeasureTheory.VectorMeasure.integral_simpleFunc_eq_sum_of_subset`: the integral of an integrable
  simple function as a finite sum.
* `MeasureTheory.VectorMeasure.tendstoUniformly_setIntegral_of_L1`: uniform convergence of
  set integrals under L¹ convergence for the variation measure.
* `MeasureTheory.VectorMeasure.norm_setIntegral_sub_setIntegral_le` and
  `MeasureTheory.VectorMeasure.tendstoUniformlyOn_setIntegral_of_tendsto_variation_sub`: comparison
  of the integrals of a bounded function against two vector measures for which it is integrable and
  whose difference has finite variation, and uniform convergence of set integrals under convergence
  in variation of the measures, for a bounded function integrable against the limit and eventually
  against the measures.
* `MeasureTheory.VectorMeasure.tendsto_setIntegral_of_tendsto_variation_sub`: convergence of the
  integrals of a bounded function, integrable against the limit and eventually against the
  approximating measures, when the vector measures converge in variation.
* `MeasureTheory.VectorMeasure.lipschitzWith_integral_of_lintegral_edist_le`: Lipschitz dependence
  of the integral on a parameter, from a Lipschitz bound in L¹ for the variation measure.
* `MeasureTheory.VectorMeasure.eNorm_setIntegral_sq_le`: the Cauchy–Schwarz inequality for set
  integrals.

## Provenance

`MeasureTheory.VectorMeasure.tendsto_setIntegral_of_tendsto_variation_sub` generalises
`tendsto_stieltjesIntegral_of_tendsto_eVariationOn` of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/SecondOrder.lean`.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace MeasureTheory.VectorMeasure

variable {X E₀ E F F' G G' 𝕜 : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- **Naturality of the vector-measure integral.** Let `ψ`, `φ` and `L` be continuous linear maps
on the integrand, on the values of the measure and on the values of the integral, compatible with
the pairings `B` and `B'` in the sense that `L (B (ψ x) y) = B' x (φ y)`. Then for `f` integrable
against `μ`, applying `L` to the integral of `ψ ∘ f` against `μ` gives the integral of `f` against
the measure `φ ∘ μ`. -/
theorem map_integral_comp_eq_integral_mapRangeL [CompleteSpace G] [CompleteSpace G']
    (μ : VectorMeasure X F) {f : X → E₀} (hf : μ.Integrable f) (ψ : E₀ →L[ℝ] E)
    (φ : F →L[ℝ] F') (L : G →L[ℝ] G') {B : E →L[ℝ] F →L[ℝ] G} {B' : E₀ →L[ℝ] F' →L[ℝ] G'}
    (h : ∀ x y, L (B (ψ x) y) = B' x (φ y)) :
    L (∫ᵛ x, ψ (f x) ∂[B; μ]) = ∫ᵛ x, f x ∂[B'; mapRangeL φ μ] := by
  have hvar := variation_mapRangeL_le φ μ
  rw [ENNReal.smul_def] at hvar
  -- Both sides are `setToFun` of the same set function, against comparable reference measures.
  have hT : μ.transpose (compL ℝ F G G' L ∘L (B ∘L ψ)) = (mapRangeL φ μ).transpose B' := by
    ext s _
    simp [transpose_eq_cbmApplyMeasure, h]
  rw [integral_continuousLinearMap_comp hf, continuousLinearMap_apply_integral hf,
    integral_eq_setToFun, integral_eq_setToFun,
    setToFun_congr_measure_of_integrable _ ENNReal.coe_ne_top hvar _
      (hT ▸ dominatedFinMeasAdditive_cbmApplyMeasure (mapRangeL φ μ) B') f hf]
  exact setToFun_congr_left _ _ (congrArg _ hT) f

/-- The vector-measure integral is homogeneous for scalars of a normed division ring `𝕜` acting
on the integrand, when the pairing is `𝕜`-linear in its first argument. -/
theorem integral_fun_smul_of_smul_left [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Module 𝕜 G] [NormSMulClass 𝕜 G] {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G}
    (hB : ∀ (c : 𝕜) x y, B (c • x) y = c • B x y) (c : 𝕜) (f : X → E) :
    ∫ᵛ x, c • f x ∂[B; μ] = c • ∫ᵛ x, f x ∂[B; μ] := by
  simp only [integral_eq_setToFun]
  exact setToFun_smul _ (fun c s x => by simp [transpose_eq_cbmApplyMeasure, hB]) c f

/-- The vector-measure integral is homogeneous for scalars of a normed field `𝕜` acting on the
measure, when the pairing is `𝕜`-linear in its second argument.

This generalizes Mathlib's `MeasureTheory.VectorMeasure.integral_smul_vectorMeasure` (real
scalars). -/
theorem integral_smul_vectorMeasure_of_smul_right [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]
    {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G}
    (hB : ∀ (c : 𝕜) x y, B x (c • y) = c • B x y) (c : 𝕜) (f : X → E) :
    ∫ᵛ x, f x ∂[B; c • μ] = c • ∫ᵛ x, f x ∂[B; μ] := by
  -- The case split on completeness of `G` and the comparison of variations through
  -- `variation_smul` in the non-integrable branch are adapted from the proof of Mathlib's
  -- `MeasureTheory.VectorMeasure.integral_smul_vectorMeasure`; the integrable branch uses
  -- `map_integral_comp_eq_integral_mapRangeL` instead.
  by_cases hG : CompleteSpace G; swap
  · simp [integral_of_not_completeSpace hG]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : μ.Integrable f
  · have hμ : c • μ = mapRangeL (lsmul ℝ 𝕜 c) μ := by
      ext s
      simp
    have := map_integral_comp_eq_integral_mapRangeL μ hf (ContinuousLinearMap.id ℝ E)
      (lsmul ℝ 𝕜 c) (lsmul ℝ 𝕜 c) (B := B) (B' := B) (fun x y => by simp [hB])
    simpa [← hμ] using this.symm
  · have hf' : ¬(c • μ).Integrable f := by
      rwa [VectorMeasure.Integrable, variation_smul, ENNReal.smul_def,
        integrable_smul_measure (by simpa using hc) ENNReal.coe_ne_top]
    rw [integral_undef hf, integral_undef hf', smul_zero]

/-- The vector-measure integral commutes with real scalar multiplication of the pairing. -/
theorem integral_smul_cbm {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G} (c : ℝ) (f : X → E) :
    ∫ᵛ x, f x ∂[c • B; μ] = c • ∫ᵛ x, f x ∂[B; μ] := by
  simp only [integral_eq_setToFun]
  exact setToFun_smul_left' _ _ c (fun s _ _ ↦ by ext; simp [transpose_eq_cbmApplyMeasure]) f

/-- The integral of an integrable simple function against a vector measure, as a sum over any finite
set containing its nonzero values. -/
theorem integral_simpleFunc_eq_sum_of_subset [CompleteSpace G] {μ : VectorMeasure X F}
    {B : E →L[ℝ] F →L[ℝ] G} [DecidablePred fun y : E => y ≠ 0] {f : SimpleFunc X E}
    (hf : μ.Integrable f) {t : Finset E} (ht : {y ∈ f.range | y ≠ 0} ⊆ t) :
    ∫ᵛ x, f x ∂[B; μ] = ∑ y ∈ t, B y (μ (f ⁻¹' {y})) := by
  have hT := dominatedFinMeasAdditive_cbmApplyMeasure μ B
  rw [integral_eq_setToFun, setToFun_simpleFunc_eq_setToSimpleFunc _ f hf,
    SimpleFunc.setToSimpleFunc_eq_sum_of_subset _ hT.1.map_empty_eq_zero ht]
  simp only [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply]

/-- If `|μ| ≤ C ν`, the set function `s ↦ B (·) (μ s)` is dominated by `C ‖B‖ ν`. -/
theorem dominatedFinMeasAdditive_transpose_of_variation_le (μ : VectorMeasure X F)
    (B : E →L[ℝ] F →L[ℝ] G) {ν : Measure X} {C : ℝ≥0} (hμ : μ.variation ≤ C • ν) :
    DominatedFinMeasAdditive ν (μ.transpose B) (C * ‖B‖) := by
  simpa using (dominatedFinMeasAdditive_cbmApplyMeasure μ B).of_measure_le_smul
    ENNReal.coe_ne_top (by simpa only [ENNReal.smul_def] using hμ) (by positivity)

/-- **Cauchy–Schwarz inequality for the vector-measure integral.** The square of the norm of the
integral of `f` over `s` is at most `‖B‖² |μ|(s) ∫_s ‖f‖² d|μ|`. The set `s` and the function `f`
are arbitrary. -/
theorem eNorm_setIntegral_sq_le (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) (f : X → E)
    (s : Set X) :
    ‖∫ᵛ x in s, f x ∂[B; μ]‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * μ.variation s * ∫⁻ x in s, ‖f x‖ₑ ^ 2 ∂μ.variation := by
  grw [eNorm_setIntegral_le_lintegral_eNorm, mul_pow, mul_assoc,
    sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset (N := Set.univ)
      (ae_of_all _ fun _ _ ↦ Set.mem_univ _) (Measure.restrict_apply_univ s).le]

/-- If the functions `f y` are integrable against `μ` and `y ↦ f y` is `C`-Lipschitz in `L¹(|μ|)`,
then `y ↦ ∫ᵛ x, f y x ∂[B; μ]` is `‖B‖ * C`-Lipschitz. -/
theorem lipschitzWith_integral_of_lintegral_edist_le {Y : Type*} [PseudoEMetricSpace Y]
    {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G} {f : Y → X → E} {C : ℝ≥0}
    (hf : ∀ y, μ.Integrable (f y))
    (hC : ∀ y₁ y₂, ∫⁻ x, edist (f y₁ x) (f y₂ x) ∂μ.variation ≤ C * edist y₁ y₂) :
    LipschitzWith (‖B‖₊ * C) fun y => ∫ᵛ x, f y x ∂[B; μ] := fun y₁ y₂ => by
  rw [ENNReal.coe_mul, mul_assoc, ← eNorm_eq_nnNorm]
  exact (edist_integral_le_lintegral_edist (hf y₁) (hf y₂)).trans (by gcongr; exact hC y₁ y₂)

section lsmul

variable [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] (μ : VectorMeasure X F)

/-- Transposing `μ` against the scalar multiplication `lsmul` gives the set function
`s ↦ (c ↦ c • μ s)`. -/
@[simp]
theorem transpose_lsmul_apply (s : Set X) (c : 𝕜) : μ.transpose (lsmul ℝ 𝕜) s c = c • μ s := by
  rw [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply, lsmul_apply]

end lsmul

end MeasureTheory.VectorMeasure

namespace MeasureTheory.VectorMeasure

open Filter Topology

/-- L¹ convergence for the variation measure gives convergence of vector-measure set
integrals uniformly over all sets. No finiteness of the variation measure is needed.
Nonmeasurable sets are allowed, with the native zero convention for their integrals. -/
theorem tendstoUniformly_setIntegral_of_L1
    {X E F G ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G}
    {f : X → E} (hf : AEStronglyMeasurable f μ.variation) {u : ι → X → E} {l : Filter ι}
    (hu : ∀ᶠ i in l, μ.Integrable (u i))
    (hlim : Tendsto (fun i ↦ ∫⁻ x, ‖u i x - f x‖ₑ ∂μ.variation) l (𝓝 0)) :
    TendstoUniformly (fun i s ↦ ∫ᵛ x in s, u i x ∂[B; μ])
      (fun s ↦ ∫ᵛ x in s, f x ∂[B; μ]) l := by
  rcases eq_or_neBot l with rfl | hl
  · simp [EMetric.tendstoUniformly_iff]
  -- Recover integrability as in MeasureTheory.tendsto_setToFun_of_L1.
  have hf : μ.Integrable f := by
    obtain ⟨i, hsmall, hi⟩ : ∃ i, ∫⁻ x, ‖u i x - f x‖ₑ ∂μ.variation < 1 ∧
        μ.Integrable (u i) :=
      (((tendsto_order.1 hlim).2 _ zero_lt_one).and hu).exists
    have hsub : μ.Integrable (u i - f) :=
      ⟨hi.aestronglyMeasurable.sub hf, hsmall.trans ENNReal.one_lt_top⟩
    convert hi.sub hsub using 1
    abel
  have hbound := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) hlim (by simp)
  rw [mul_zero] at hbound
  apply EMetric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hu, hbound.eventually (gt_mem_nhds hε)] with i hi hsmall s
  rw [edist_comm]
  apply lt_of_le_of_lt (edist_integral_le_lintegral_edist hi.restrict hf.restrict) ?_
  refine lt_of_le_of_lt ?_ hsmall
  simp_rw [eDist_eq_eNorm_sub]
  gcongr
  exact variation_restrict_le.trans Measure.restrict_le_self

/-- Let `f` be bounded on `s` and integrable there against two vector measures whose difference has
finite variation on `s`. The integrals of `f` over `s` against the two measures differ by at most
the bound of `f`, times the norm of the pairing and the variation on `s` of the difference of the
measures. -/
theorem norm_setIntegral_sub_setIntegral_le
    {X E F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ ν : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G} {f : X → E} {s : Set X} {C : ℝ}
    (hμ : μ.IntegrableOn f s) (hν : ν.IntegrableOn f s) (hμν : (μ - ν).variation s ≠ ∞)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖∫ᵛ x in s, f x ∂[B; μ] - ∫ᵛ x in s, f x ∂[B; ν]‖ ≤
      C * ‖B‖ * (μ - ν).variation.real s := by
  have : IsFiniteMeasure ((μ - ν).variation.restrict s) := isFiniteMeasure_restrict.2 hμν
  rw [← integral_sub_vectorMeasure hμ hν, ← restrict_sub]
  exact norm_setIntegral_le_of_norm_le_const hC

/-- **Continuity of the integral in the vector measure.** Let `f` be bounded on the measurable set
`s`, and integrable there against `ν` and, eventually, against `μ i`. If the variation of `μ i - ν`
on `s` tends to `0`, then the integrals of `f` against `μ i` converge to its integral against `ν`,
uniformly over the subsets of `s`. -/
theorem tendstoUniformlyOn_setIntegral_of_tendsto_variation_sub
    {X E F G ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : ι → VectorMeasure X F} {ν : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G}
    {f : X → E} {s : Set X} {l : Filter ι} (hs : MeasurableSet s)
    (hμ : ∀ᶠ i in l, (μ i).IntegrableOn f s) (hν : ν.IntegrableOn f s)
    (hf : Bornology.IsBounded (f '' s))
    (hlim : Tendsto (fun i ↦ (μ i - ν).variation s) l (𝓝 0)) :
    TendstoUniformlyOn (fun i t ↦ ∫ᵛ x in t, f x ∂[B; μ i])
      (fun t ↦ ∫ᵛ x in t, f x ∂[B; ν]) l (𝒫 s) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos_norm_le
  have hbound : Tendsto (fun i ↦ C * ‖B‖ * (μ i - ν).variation.real s) l (𝓝 0) := by
    simpa [Measure.real] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul (C * ‖B‖)
  refine TauCeti.tendstoUniformlyOn_of_dist_le hbound ?_
  filter_upwards [hμ, hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hfin t hts
  rw [dist_eq_norm]
  have hCt (x : X) (hx : x ∈ t) : ‖f x‖ ≤ C := hC _ (Set.mem_image_of_mem f (hts hx))
  calc
    _ ≤ C * ‖B‖ * (μ i - ν).variation.real t := norm_setIntegral_sub_setIntegral_le
      (hi.mono hs hts) (hν.mono hs hts) (measure_ne_top_of_subset hts hfin.ne) hCt
    _ ≤ C * ‖B‖ * (μ i - ν).variation.real s :=
      mul_le_mul_of_nonneg_left (measureReal_mono hts hfin.ne) (by positivity)

/-- **Convergence of integrals against measures converging in variation.** If the variation of
`ν i - μ` on `s` tends to `0`, and `f` is bounded on `s` and integrable on `s` against `μ` and
eventually against `ν i`, then the integrals of `f` on `s` against `ν i` converge to its integral
against `μ`. -/
theorem tendsto_setIntegral_of_tendsto_variation_sub
    {X E F G ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : VectorMeasure X F} {ν : ι → VectorMeasure X F} (B : E →L[ℝ] F →L[ℝ] G)
    {f : X → E} {s : Set X} {C : ℝ} {l : Filter ι} (hC : ∀ x ∈ s, ‖f x‖ ≤ C)
    (hμ : μ.IntegrableOn f s) (hν : ∀ᶠ i in l, (ν i).IntegrableOn f s)
    (hlim : Tendsto (fun i ↦ (ν i - μ).variation s) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ᵛ x in s, f x ∂[B; ν i]) l (𝓝 (∫ᵛ x in s, f x ∂[B; μ])) := by
  rw [tendsto_iff_edist_tendsto_0]
  have hbound := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C * ‖B‖ₑ) hlim
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)))
  rw [mul_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hν] with i hi
  rw [eDist_eq_eNorm_sub, ← integral_sub_vectorMeasure hi hμ, ← restrict_sub]
  refine eNorm_setIntegral_le_of_eNorm_le_const fun x hx ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x hx)

end MeasureTheory.VectorMeasure
