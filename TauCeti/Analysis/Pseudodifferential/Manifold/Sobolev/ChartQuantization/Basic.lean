/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
public import TauCeti.Geometry.Manifold.Sobolev.Completion
public import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Chart quantizations on the Sobolev spaces of a manifold

Let `M` be a manifold modelled on `ℝⁿ`, read through finitely many charts `eᵢ` of its maximal
atlas and cutoffs `φᵢ` whose readings on `M` add up to `1`, with Sobolev spaces `H^r(M)`
(`TauCeti.chartSobolevSpace`). For symbols `Tᵢ` of order `m` with compact spatial support and
cutoffs `ψᵢ`, `θᵢ` in the charts `eᵢ`, the operator
`u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ` extends to a continuous linear map
`H^r(M) → H^{r - m}(M)` for every real `r` (`TauCeti.chartSobolevQuantization`), built from the
readings in and pullbacks from the charts. Its norm is controlled by those of the operators
`Op(Tᵢ) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)`, so it is bounded uniformly for symbols with uniformly bounded
seminorms (`TauCeti.exists_forall_norm_chartSobolevQuantization_le`), and it depends continuously
on parameter-dependent symbols, viewed as symbols of any larger order
(`TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol`). An
integral formula `Op(Tᵢ) = c ∫ g(t) Op(Tᵢ(t)) dμ(t)` holding in every chart holds for the chart
quantizations, composed with fixed operators on both sides
(`TauCeti.comp_chartSobolevQuantization_comp_eq_smul_integral`). On smooth functions, the same
operator makes sense for symbols without compact spatial support
(`TauCeti.patchedSymbolQuantization`), and it is linear in the symbols.

## Main definitions

* `TauCeti.chartSobolevQuantization`: the chart quantization `H^r(M) → H^{r - m}(M)` of symbols
  localized in the charts of a chart partition.
* `TauCeti.patchedSymbolQuantization`: the operator `u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ`
  on smooth functions, for arbitrary symbols `Tᵢ`.

## Main results

* `TauCeti.chartSobolevQuantization_def`: it is `∑ᵢ (pullback through θᵢ) ∘ Op(Tᵢ) ∘ (reading
  through ψᵢ)`.
* `TauCeti.chartSobolevQuantization_toChartSobolevSpace`: on smooth functions it is the patched
  quantization `u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ`.
* `TauCeti.chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization`: for classical
  symbols, this is the sum of the chart quantizations `OpenPartialHomeomorph.chartQuantization`.
* `TauCeti.chartSobolevInclusion_comp_chartSobolevQuantization`: raising the order of the symbols
  is following the quantization by an inclusion of Sobolev spaces.
* `TauCeti.chartSobolevQuantization_comp_chartSobolevInclusion`: the chart quantization commutes
  with the inclusions of Sobolev spaces.
* `TauCeti.chartSobolevQuantization_eq_chartSobolevInclusion`: the chart quantization of the
  symbols `χᵢ(x)`, with `χᵢ` and `θᵢ` equal to `1` on the support of `φᵢ`, is the inclusion
  `H^r(M) ⊆ H^{r - m}(M)`.
* `TauCeti.chartSobolevQuantization_sub`: the chart quantization is additive in the symbols.
* `TauCeti.exists_forall_norm_chartSobolevQuantization_le`,
  `TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol`: uniform
  bounds and continuity in the symbols.
* `TauCeti.comp_chartSobolevQuantization_comp_eq_smul_integral`: integral formulas in the charts
  pass to the chart quantization.
* `TauCeti.patchedSymbolQuantization_add`, `TauCeti.patchedSymbolQuantization_smul`,
  `TauCeti.patchedSymbolQuantization_zero`: the patched quantization is linear in the symbols.
* `TauCeti.patchedSymbolQuantization_congr`: it only depends on the coefficients of the symbols.
-/

public section

noncomputable section

open Finset Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-! ### Patched quantization on smooth functions -/

section PatchedSymbolQuantization

/-- **Patched quantization of symbols.** For finitely many charts `eᵢ` with cutoffs `φᵢ` and `θᵢ`
in their targets and symbols `Tᵢ` of order `m`, the complex-linear operator on smooth functions
sending `u` to the sum over `i` of the pullbacks through `θᵢ` of `Op(Tᵢ) (φᵢ · (u ∘ eᵢ⁻¹))`. On
smooth functions it is the chart quantization `TauCeti.chartSobolevQuantization` of symbols with
compact spatial support
(`TauCeti.chartSobolevQuantization_toChartSobolevSpace`); it needs no
support condition. The patched weakly parametric resolvent parametrices of elliptic operators are
of this form. -/
def patchedSymbolQuantization {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m : ℝ} (T : ι → Symbol n ℂ ℂ m) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun u := ∑ i, (e i).complexCutoffPullback (he i) (θ i) (ContMDiffMap.ofContDiff
    (quantizeSchwartzValue (T i).coefficient ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
    (Symbol.contDiff_quantizeSchwartzValue _ _))
  map_add' u u' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_add]
    congr 1
    ext x
    rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_ofContDiff,
      ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff, map_add]
    apply quantizeSchwartzValue_add_right
      (Symbol.continuous_coefficient_slice _ x).aestronglyMeasurable
    exact (Symbol.exists_bound_coefficient_slice _ x).choose_spec.2
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul]
    congr 1
    ext x
    rw [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
      ← smul_eq_mul, ← quantizeSchwartzValue_smul_right, map_smul]

/-- The patched quantization sends `u` to the sum over the charts of the pullbacks through `θᵢ` of
`Op(Tᵢ) (φᵢ · (u ∘ eᵢ⁻¹))`. -/
@[simp]
theorem patchedSymbolQuantization_apply {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m : ℝ} (T : ι → Symbol n ℂ ℂ m)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    patchedSymbolQuantization he φ θ T u =
      ∑ i, (e i).complexCutoffPullback (he i) (θ i) (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (T i).coefficient ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) :=
  (rfl)

/-- The patched quantization only depends on the coefficients of the symbols, and not on the orders
in which they are considered. -/
theorem patchedSymbolQuantization_congr {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m m' : ℝ} {T : ι → Symbol n ℂ ℂ m}
    {T' : ι → Symbol n ℂ ℂ m'} (h : ∀ i, (T i).coefficient = (T' i).coefficient) :
    patchedSymbolQuantization he φ θ T = patchedSymbolQuantization he φ θ T' :=
  LinearMap.ext fun u ↦ by simp only [patchedSymbolQuantization_apply, h]

/-- The patched quantization is additive in the symbols. -/
@[simp]
theorem patchedSymbolQuantization_add {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m : ℝ} (T T' : ι → Symbol n ℂ ℂ m) :
    patchedSymbolQuantization he φ θ (T + T') =
      patchedSymbolQuantization he φ θ T + patchedSymbolQuantization he φ θ T' := by
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearMap.add_apply, patchedSymbolQuantization_apply, patchedSymbolQuantization_apply,
    patchedSymbolQuantization_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_add]
  congr 1
  ext y
  simp [Symbol.quantizeSchwartzValue_coefficient_add]

/-- The patched quantization is homogeneous in the symbols. -/
@[simp]
theorem patchedSymbolQuantization_smul {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m : ℝ} (c : ℂ)
    (T : ι → Symbol n ℂ ℂ m) :
    patchedSymbolQuantization he φ θ (c • T) = c • patchedSymbolQuantization he φ θ T := by
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearMap.smul_apply, patchedSymbolQuantization_apply, patchedSymbolQuantization_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_smul]
  congr 1
  ext y
  simp [quantizeSchwartzValue_smul_left]

/-- The patched quantization of the zero symbols is zero. -/
@[simp]
theorem patchedSymbolQuantization_zero {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m : ℝ} :
    patchedSymbolQuantization he φ θ (0 : ι → Symbol n ℂ ℂ m) = 0 := by
  rw [← zero_smul ℂ (0 : ι → Symbol n ℂ ℂ m), patchedSymbolQuantization_smul, zero_smul]

end PatchedSymbolQuantization

section ChartSobolevQuantization

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ θ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {m : ℝ}

/-- The **chart quantization on the Sobolev scale** of symbols `Tᵢ` of order `m` with compact
spatial support, localized in the charts `eᵢ` of a chart partition `φ`: the continuous linear map
`H^r(M) → H^{r - m}(M)` that reads in each chart `eᵢ` through the cutoff `ψᵢ`
(`TauCeti.chartSobolevReading`), applies `Op(Tᵢ) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)`
(`TauCeti.Symbol.quantizeSobolev`), pulls back through the cutoff `θᵢ`
(`TauCeti.chartSobolevPullback`) and adds up. On smooth functions it is
`u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ`
(`TauCeti.chartSobolevQuantization_toChartSobolevSpace`). -/
def chartSobolevQuantization (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) :
    chartSobolevSpace he φ r →L[ℂ] chartSobolevSpace he φ (r - m) :=
  ∑ i, chartSobolevPullback he φ (he i) (θ i) (r - m) ∘L (T i).quantizeSobolev (hT i) r ∘L
    chartSobolevReading he φ (he i) (ψ i) r

/-- The chart quantization on the Sobolev scale is the sum over the charts of the reading through
`ψᵢ`, the operator `Op(Tᵢ) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)` and the pullback through `θᵢ`. -/
theorem chartSobolevQuantization_def (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) :
    chartSobolevQuantization he φ θ ψ T hT r =
      ∑ i, chartSobolevPullback he φ (he i) (θ i) (r - m) ∘L (T i).quantizeSobolev (hT i) r ∘L
        chartSobolevReading he φ (he i) (ψ i) r :=
  (rfl)

variable {φ} in
/-- On smooth functions, the chart quantization on the Sobolev scale is the patched quantization
`u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ` (`TauCeti.patchedSymbolQuantization`). -/
@[simp]
theorem chartSobolevQuantization_toChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevQuantization he φ θ ψ T hT r (toChartSobolevSpace he φ r u) =
      toChartSobolevSpace he φ (r - m) (patchedSymbolQuantization he ψ θ T u) := by
  simp only [chartSobolevQuantization_def, patchedSymbolQuantization_apply, sum_apply,
    ContinuousLinearMap.comp_apply, chartSobolevReading_toChartSobolevSpace he φ (he _) _ hφ,
    Symbol.HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM,
    chartSobolevPullback_toBesselPotentialSpaceCLM, map_sum]
  -- Each summand: `Op(Tᵢ)` of a Schwartz function, as a Schwartz function, is the smooth function
  -- `Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))`.
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg _ (ContMDiffMap.ext fun x ↦ ?_))
  simp only [ContMDiffMap.coe_ofContDiff, HasCompactSupport.toSchwartzMap_toFun]

variable {φ} in
/-- **Chart quantizations of classical symbols on smooth functions.** For classical symbols `cᵢ`,
the chart quantization on the Sobolev scale is, on smooth functions, the sum over the charts of the
chart quantizations `u ↦ (θᵢ · Op(cᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ` of the `cᵢ`
(`OpenPartialHomeomorph.chartQuantization`), each a classical pseudodifferential operator of order
`m` (`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`). -/
theorem chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (c : ι → ClassicalSymbol n ℂ ℂ m)
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport) (r : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevQuantization he φ θ ψ (fun i ↦ (c i).toSymbol) hc r (toChartSobolevSpace he φ r u) =
      toChartSobolevSpace he φ (r - m)
        ((∑ i, (e i).chartQuantization (he i) (θ i) (ψ i) (c i)) u) := by
  rw [chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ]
  simp only [patchedSymbolQuantization_apply, LinearMap.sum_apply,
    chartQuantization_eq_complexCutoffPullback]

/-- The chart quantization on the Sobolev scale is additive in the symbols, so it takes
differences of symbols to differences of operators. -/
theorem chartSobolevQuantization_sub (T T' : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (hT' : ∀ i, (T' i).HasCompactSpatialSupport)
    (hTT' : ∀ i, (T i - T' i).HasCompactSpatialSupport) (r : ℝ) :
    chartSobolevQuantization he φ θ ψ (fun i ↦ T i - T' i) hTT' r =
      chartSobolevQuantization he φ θ ψ T hT r - chartSobolevQuantization he φ θ ψ T' hT' r := by
  simp only [chartSobolevQuantization_def, ← sum_sub_distrib,
    Symbol.quantizeSobolev_sub (hT _) (hT' _) (hTT' _), ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp]

/-- The operator norm of the chart quantization on the Sobolev scale is at most the sum over the
charts of the norms of the readings, of the operators `Op(Tᵢ)` and of the pullbacks. -/
theorem norm_chartSobolevQuantization_le (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) :
    ‖chartSobolevQuantization he φ θ ψ T hT r‖ ≤
      ∑ i, ‖chartSobolevPullback he φ (he i) (θ i) (r - m)‖ * ‖(T i).quantizeSobolev (hT i) r‖ *
        ‖chartSobolevReading he φ (he i) (ψ i) r‖ := by
  rw [chartSobolevQuantization_def]
  refine (norm_sum_le (E := chartSobolevSpace he φ r →L[ℂ] chartSobolevSpace he φ (r - m))
    univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)).trans_eq (mul_assoc _ _ _).symm

/-- **Continuity in the symbols.** If the operators `Op(Tᵢ(a)) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)` depend
continuously on a parameter `a ∈ s` in operator norm, so does the chart quantization on the
Sobolev scale. -/
theorem continuousOn_chartSobolevQuantization {α : Type*} [TopologicalSpace α]
    {T : α → ι → Symbol n ℂ ℂ m} (hT : ∀ a i, (T a i).HasCompactSpatialSupport) {r : ℝ}
    {s : Set α} (hcont : ∀ i, ContinuousOn (fun a ↦ (T a i).quantizeSobolev (hT a i) r) s) :
    ContinuousOn (fun a ↦ chartSobolevQuantization he φ θ ψ (T a) (hT a) r) s := by
  simp only [chartSobolevQuantization_def]
  exact continuousOn_finsetSum _ fun i _ ↦
    continuousOn_const.clm_comp ((hcont i).clm_comp continuousOn_const)

variable {φ} in
/-- **Raising the order of the symbols.** Viewing the symbols `Tᵢ` of order `m` as symbols of a
larger order `m'` gives the chart quantization `H^r(M) → H^{r - m'}(M)`, which is the one of order
`m` followed by the inclusion `H^{r - m}(M) ⊆ H^{r - m'}(M)`. -/
theorem chartSobolevInclusion_comp_chartSobolevQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {m' : ℝ} (h : m ≤ m')
    (T : ι → Symbol n ℂ ℂ m) (hT : ∀ i, (T i).HasCompactSpatialSupport)
    (hT' : ∀ i, (Symbol.inclusion h (T i)).HasCompactSpatialSupport) (r : ℝ) :
    chartSobolevInclusion he φ (sub_le_sub_left h r) ∘L chartSobolevQuantization he φ θ ψ T hT r =
      chartSobolevQuantization he φ θ ψ (fun i ↦ Symbol.inclusion h (T i)) hT' r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ,
    chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ]
  simp [Symbol.coefficient_inclusion]

variable {φ} in
/-- **Changing the Sobolev order.** The chart quantization on the Sobolev scale commutes with the
inclusions of Sobolev spaces: for `r ≤ r'`, quantizing the inclusion in `H^r(M)` of an element of
`H^{r'}(M)` gives the inclusion in `H^{r - m}(M)` of its quantization in `H^{r' - m}(M)`. -/
theorem chartSobolevQuantization_comp_chartSobolevInclusion
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) {r r' : ℝ} (h : r ≤ r') :
    chartSobolevQuantization he φ θ ψ T hT r ∘L chartSobolevInclusion he φ h =
      chartSobolevInclusion he φ (sub_le_sub_right h m) ∘L
        chartSobolevQuantization he φ θ ψ T hT r' := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  simp [chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ]

variable {φ} in
/-- **The identity as a chart quantization, on smooth functions.** If the symbols `Tᵢ` are
`χᵢ(x)`, and `χᵢ` and `θᵢ` are `1` on the support of `φᵢ`, then
`∑ᵢ (θᵢ · Op(Tᵢ) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ = u`: `Op(Tᵢ)` is multiplication by `χᵢ`, and the `φᵢ`
add up to `1`. -/
theorem sum_complexCutoffPullback_quantizeSchwartzValue_eq_self
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {χ : ι → CoordinateSpace n → ℝ}
    (hφχ : ∀ i, ∀ x ∈ tsupport (φ i), χ i x = 1) (hφθ : ∀ i, ∀ x ∈ tsupport (φ i), θ i x = 1)
    {T : ι → Symbol n ℂ ℂ m}
    (hT : ∀ i x ξ, (T i).coefficient (x, ξ) = χ i x • ContinuousLinearMap.id ℂ ℂ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _)) = u := by
  -- `Op(Tᵢ)` is multiplication by `χᵢ`.
  have hQ (i : ι) (f : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
      quantizeSchwartzValue (T i).coefficient f x = χ i x • f x := by
    rw [quantizeSchwartzValue_congr_left (b := fun p ↦ χ i p.1 • ContinuousLinearMap.id ℂ ℂ)
      (fun ξ ↦ hT i x ξ), quantizeSchwartzValue_comp_fst (fun y ↦ χ i y • _)]
    simp
  -- So each summand is `(φᵢ ∘ eᵢ) u`.
  have hsum (i : ι) : (e i).complexCutoffPullback (he i) (θ i)
      (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
        ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      (e i).complexCutoffPullback (he i) (φ i) 1 * u := by
    ext p
    by_cases hp : p ∈ (e i).source
    · simp only [complexCutoffPullback_apply_of_mem (he i) _ _ hp, ContMDiffMap.coe_ofContDiff, hQ,
        cutoffPushforwardSchwartz_apply_eq_of_mem (he i) _ _ hp, ContMDiffMap.coe_mul, Pi.mul_apply,
        cutoffPullback_one_apply_of_mem (he i) _ hp]
      by_cases hφp : e i p ∈ tsupport (φ i)
      · simp [hφχ i _ hφp, hφθ i _ hφp]
      · simp [image_eq_zero_of_notMem_tsupport hφp]
    · simp [complexCutoffPullback_apply_of_notMem (he i) _ _ hp]
  simp only [hsum, ← Finset.sum_mul, sum_complexCutoffPullback_one_eq_one he φ hφ, one_mul]

variable {φ} in
/-- **The identity as a chart quantization.** If the symbols `Tᵢ` of order `m ≥ 0` are `χᵢ(x)`, and
`χᵢ` and `θᵢ` are `1` on the support of `φᵢ`, then the chart quantization
`H^r(M) → H^{r - m}(M)` of the `Tᵢ`, reading through the `φᵢ` and pulling back through the `θᵢ`, is
the inclusion `H^r(M) ⊆ H^{r - m}(M)`. -/
theorem chartSobolevQuantization_eq_chartSobolevInclusion
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {χ : ι → CoordinateSpace n → ℝ}
    (hφχ : ∀ i, ∀ x ∈ tsupport (φ i), χ i x = 1) (hφθ : ∀ i, ∀ x ∈ tsupport (φ i), θ i x = 1)
    (hm : 0 ≤ m) {T : ι → Symbol n ℂ ℂ m} (hT : ∀ i, (T i).HasCompactSpatialSupport)
    (hTχ : ∀ i x ξ, (T i).coefficient (x, ξ) = χ i x • ContinuousLinearMap.id ℂ ℂ) (r : ℝ) :
    chartSobolevQuantization he φ θ φ T hT r = chartSobolevInclusion he φ (sub_le_self r hm) := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [chartSobolevQuantization_toChartSobolevSpace he θ φ hφ, patchedSymbolQuantization_apply,
    sum_complexCutoffPullback_quantizeSchwartzValue_eq_self he θ hφ hφχ hφθ hTχ]
  simp

/-- **Uniform bounds.** If symbols `Tᵢ(a)` all vanish at the positions outside a compact set `Kᵢ`
and each of their seminorms on `Kᵢ` is bounded uniformly in `a ∈ s`, then their chart quantizations
on the Sobolev scale are bounded uniformly in `a ∈ s`. -/
theorem exists_forall_norm_chartSobolevQuantization_le {α : Type*}
    {T : α → ι → Symbol n ℂ ℂ m} (hT : ∀ a i, (T a i).HasCompactSpatialSupport) {s : Set α}
    (K : ι → Compacts (CoordinateSpace n))
    (hTK : ∀ a ∈ s, ∀ i, ∀ x ∉ K i, ∀ ξ, (T a i).coefficient (x, ξ) = 0)
    (hTb : ∀ i β, BddAbove ((fun a ↦ Symbol.seminorm (K i) β [] (T a i)) '' s)) (r : ℝ) :
    ∃ C, ∀ a ∈ s, ‖chartSobolevQuantization he φ θ ψ (T a) (hT a) r‖ ≤ C := by
  have hop (i : ι) : ∃ C, ∀ a ∈ s, ‖(T a i).quantizeSobolev (hT a i) r‖ ≤ C := by
    obtain ⟨t, C, hC, hop⟩ :=
      Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := ℂ) (W := ℂ) (m := m) (K i) r
    choose M hM using hTb i
    exact ⟨C * ∑ β ∈ t, M β, fun a ha ↦ (hop _ _ (hTK a ha i)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ hM β ⟨a, ha, rfl⟩) hC)⟩
  choose C hC using hop
  refine ⟨∑ i, ‖chartSobolevPullback he φ (he i) (θ i) (r - m)‖ * C i *
    ‖chartSobolevReading he φ (he i) (ψ i) r‖, fun a ha ↦
      (norm_chartSobolevQuantization_le he φ θ ψ _ _ r).trans (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  gcongr
  exact hC i a ha

/-- **Continuity in the spectral parameter.** Let `Bᵢ` be parameter-dependent symbols of order `m`
on the spectral parameters `Λ`, vanishing at the positions outside a compact set `Kᵢ`. For
`m < m'`, the chart quantizations `H^r(M) → H^{r - m}(M)` on the Sobolev scale of their symbols
`Bᵢ(z)`, followed by the inclusion `H^{r - m}(M) ⊆ H^{r - m'}(M)`, depend continuously on `z ∈ Λ`
in operator norm. -/
theorem continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {Λ : Opens ℂ}
    (B : ι → ParameterSymbol n Λ ℂ ℂ m) {m' : ℝ} (h : m < m')
    (hB : ∀ z i, ((B i).toSymbol z).HasCompactSpatialSupport) (K : ι → Compacts (CoordinateSpace n))
    (hBK : ∀ i z, ∀ x ∉ K i, ∀ ξ, ((B i).toSymbol z).coefficient (x, ξ) = 0) (r : ℝ) :
    ContinuousOn (fun z ↦ chartSobolevInclusion he φ (sub_le_sub_left h.le r) ∘L
      chartSobolevQuantization he φ θ ψ (fun i ↦ (B i).toSymbol z) (hB z) r) Λ := by
  have hBK' (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) :
      (Symbol.inclusion h.le ((B i).toSymbol z)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion]
    exact hBK i z x hx ξ
  have hB' (z : ℂ) (i : ι) : (Symbol.inclusion h.le ((B i).toSymbol z)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (K i).isCompact, hBK' i z⟩
  -- Viewed as symbols of order `m'`, the `Bᵢ(z)` depend continuously on `z ∈ Λ`.
  refine ContinuousOn.congr (continuousOn_chartSobolevQuantization he φ θ ψ hB' fun i ↦ ?_)
    fun z _ ↦ chartSobolevInclusion_comp_chartSobolevQuantization he θ ψ hφ h.le _ (hB z) (hB' z) r
  rw [continuousOn_iff_continuous_domRestrict]
  exact Symbol.continuous_quantizeSobolev
    (a := fun z : Λ ↦ Symbol.inclusion h.le ((B i).toSymbol z))
    (continuousOn_iff_continuous_domRestrict.1 ((B i).continuousOn_inclusion_toSymbol h))
    (fun z ↦ hBK' i z) r

open MeasureTheory in
/-- **Integral formulas in the charts, between fixed operators.** Suppose that in every chart the
operator `Op(Tᵢ) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)` is `c ∫ g(t) Op(Tᵢ(t)) dμ(t)`, a Bochner integral of
an integrable family of operators. Then for bounded operators `P : H^{r - m}(M) → G` and
`Q : G' → H^r(M)`, the chart quantizations satisfy

`P Op(T) Q = c ∫ g(t) P Op(T(t)) Q dμ(t)`,

a Bochner integral of operators `G' → G`. -/
theorem comp_chartSobolevQuantization_comp_eq_smul_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] {T : ι → Symbol n ℂ ℂ m}
    {hT : ∀ i, (T i).HasCompactSpatialSupport} {T' : X → ι → Symbol n ℂ ℂ m}
    {hT' : ∀ t i, (T' t i).HasCompactSpatialSupport} {c : ℝ} {g : X → ℝ} (r : ℝ)
    (hint : ∀ i, Integrable (fun t ↦ g t • (T' t i).quantizeSobolev (hT' t i) r) μ)
    (heq : ∀ i, (T i).quantizeSobolev (hT i) r =
      c • ∫ t, g t • (T' t i).quantizeSobolev (hT' t i) r ∂μ)
    (P : chartSobolevSpace he φ (r - m) →L[ℂ] G) (Q : G' →L[ℂ] chartSobolevSpace he φ r) :
    P ∘L chartSobolevQuantization he φ θ ψ T hT r ∘L Q =
      c • ∫ t, g t • (P ∘L chartSobolevQuantization he φ θ ψ (T' t) (hT' t) r ∘L Q) ∂μ := by
  -- The operator is `∑ᵢ Pᵢ Op(Tᵢ) Qᵢ` for the reading `Qᵢ` through `ψᵢ`, preceded by `Q`,
  -- and the pullback `Pᵢ` through `θᵢ`, followed by `P`.
  have hsum (F : ι → H^{r}(CoordinateSpace n, ℂ) →L[ℂ] H^{r - m}(CoordinateSpace n, ℂ)) :
      P ∘L (∑ i, chartSobolevPullback he φ (he i) (θ i) (r - m) ∘L F i ∘L
        chartSobolevReading he φ (he i) (ψ i) r) ∘L Q =
      ∑ i, (P ∘L chartSobolevPullback he φ (he i) (θ i) (r - m)) ∘L F i ∘L
        (chartSobolevReading he φ (he i) (ψ i) r ∘L Q) := by
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.comp_assoc]
  have hsmul (a : ℝ) (F : ι → H^{r}(CoordinateSpace n, ℂ) →L[ℂ] H^{r - m}(CoordinateSpace n, ℂ)) :
      a • ∑ i, (P ∘L chartSobolevPullback he φ (he i) (θ i) (r - m)) ∘L F i ∘L
        (chartSobolevReading he φ (he i) (ψ i) r ∘L Q) =
      ∑ i, (P ∘L chartSobolevPullback he φ (he i) (θ i) (r - m)) ∘L (a • F i) ∘L
        (chartSobolevReading he φ (he i) (ψ i) r ∘L Q) := by
    simp only [Finset.smul_sum, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  simp only [chartSobolevQuantization_def, hsum, hsmul]
  rw [integral_finsetSum univ fun i _ ↦ (hint i).clm_comp_comp _ _, Finset.smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [heq i, ContinuousLinearMap.integral_comp_comp _ _ (hint i)]
  exact ContinuousLinearMap.ext fun x ↦ by simp

end ChartSobolevQuantization

end TauCeti
