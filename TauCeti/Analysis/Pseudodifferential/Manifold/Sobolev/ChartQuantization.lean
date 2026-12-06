/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
public import TauCeti.Geometry.Manifold.Sobolev.Completion
public import TauCeti.Geometry.Manifold.Sobolev.L2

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
(`TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol`).

Read in `L²(M, μ)` for a smooth positive density `μ` (`TauCeti.chartSobolevToLp`), Balakrishnan's
integral passes inside the chart quantization: for parameter-dependent symbols `bᵢ` with compact
spatial support, the integral of the chart quantizations of the `bᵢ(-t)` is the chart quantization
of the Balakrishnan integrals `B_σ(bᵢ)` of the symbols
(`TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp`). An operator
given by such an integral up to a remainder is then a chart quantization up to a remainder
(`TauCeti.eq_chartSobolevQuantization_sub_of_eq_integral_sub`).

## Main definitions

* `TauCeti.chartSobolevQuantization`: the chart quantization `H^r(M) → H^{r - m}(M)` of symbols
  localized in the charts of a chart partition.

## Main results

* `TauCeti.chartSobolevQuantization_def`: it is `∑ᵢ (pullback through θᵢ) ∘ Op(Tᵢ) ∘ (reading
  through ψᵢ)`.
* `TauCeti.chartSobolevQuantization_toChartSobolevSpace`: on smooth functions it is
  `u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ`.
* `TauCeti.chartSobolevQuantization_add`: it is additive in the symbols.
* `TauCeti.chartSobolevInclusion_comp_chartSobolevQuantization`: raising the order of the symbols
  is following the quantization by an inclusion of Sobolev spaces.
* `TauCeti.exists_forall_norm_chartSobolevQuantization_le`,
  `TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol`: uniform
  bounds and continuity in the symbols.
* `TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp`: the chart
  quantization of Balakrishnan integrals of symbols is the Balakrishnan integral of the chart
  quantizations, read in `L²`.
* `TauCeti.eq_chartSobolevQuantization_sub_of_eq_integral_sub`: from a Balakrishnan integral of
  chart quantizations up to a remainder to a chart quantization up to a remainder.
-/

public section

noncomputable section

open Finset Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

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
/-- On smooth functions, the chart quantization on the Sobolev scale is
`u ↦ ∑ᵢ (θᵢ · Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ`. -/
@[simp]
theorem chartSobolevQuantization_toChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevQuantization he φ θ ψ T hT r (toChartSobolevSpace he φ r u) =
      toChartSobolevSpace he φ (r - m) (∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) := by
  simp only [chartSobolevQuantization_def, sum_apply,
    ContinuousLinearMap.comp_apply, chartSobolevReading_toChartSobolevSpace he φ (he _) _ hφ,
    Symbol.HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM,
    chartSobolevPullback_toBesselPotentialSpaceCLM, map_sum]
  -- Each summand: `Op(Tᵢ)` of a Schwartz function, as a Schwartz function, is the smooth function
  -- `Op(Tᵢ) (ψᵢ · (u ∘ eᵢ⁻¹))`.
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg _ (ContMDiffMap.ext fun x ↦ ?_))
  simp only [ContMDiffMap.coe_ofContDiff, HasCompactSupport.toSchwartzMap_toFun]

/-- The chart quantization on the Sobolev scale is additive in the symbols. -/
theorem chartSobolevQuantization_add (T T' : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (hT' : ∀ i, (T' i).HasCompactSpatialSupport)
    (hTT' : ∀ i, (T i + T' i).HasCompactSpatialSupport) (r : ℝ) :
    chartSobolevQuantization he φ θ ψ (fun i ↦ T i + T' i) hTT' r =
      chartSobolevQuantization he φ θ ψ T hT r + chartSobolevQuantization he φ θ ψ T' hT' r := by
  simp only [chartSobolevQuantization_def, Symbol.quantizeSobolev_add (hT _) (hT' _),
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, Finset.sum_add_distrib]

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

end ChartSobolevQuantization

/-! ### Reading in `L²` and Balakrishnan's integral -/

section L2

open MeasureTheory

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

include hφ in
/-- Raising the order of the symbols of a chart quantization does not change its image in `L²`. -/
private theorem chartSobolevToLp_comp_chartSobolevQuantization_inclusion {m m' : ℝ} (h : m ≤ m')
    (T : ι → Symbol n ℂ ℂ m) (hT : ∀ i, (T i).HasCompactSpatialSupport)
    (hT' : ∀ i, (Symbol.inclusion h (T i)).HasCompactSpatialSupport) {r : ℝ}
    (hr : 0 ≤ r - m') :
    chartSobolevToLp μ he φ hμ hφ hr ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ Symbol.inclusion h (T i)) hT' r =
      chartSobolevToLp μ he φ hμ hφ (hr.trans (by linarith)) ∘L
        chartSobolevQuantization he φ θ ψ T hT r := by
  rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ ψ hφ h T hT hT' r,
    ← ContinuousLinearMap.comp_assoc, chartSobolevToLp_comp_chartSobolevInclusion]

/-- The chart quantization followed by `H^{r - m}(M) ⊆ L²` is a sum over the charts of the operators
`Op(Tᵢ)` between fixed operators. -/
private theorem chartSobolevToLp_comp_chartSobolevQuantization_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℝ} (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) {r : ℝ} (hr : 0 ≤ r - m)
    (E : X →L[ℂ] chartSobolevSpace he φ r) :
    chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevQuantization he φ θ ψ T hT r ∘L E =
      ∑ i, (chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevPullback he φ (he i) (θ i) (r - m)) ∘L
        (T i).quantizeSobolev (hT i) r ∘L (chartSobolevReading he φ (he i) (ψ i) r ∘L E) := by
  simp only [chartSobolevQuantization_def, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_assoc]

include hφ in
/-- **Balakrishnan's formula for chart quantizations, read in `L²`.** Let `bᵢ` be
parameter-dependent symbols of order `m` vanishing at the positions outside compact sets `Kᵢ`,
on a set of spectral parameters containing the closed negative real axis, and let `σ < 1` with
`m - 2 σ + 2 < 0`. Then, as operators `X → L²(M, μ)` for any `R : X → H^r(M)` with `r ≥ 0`, the
chart quantization of the Balakrishnan integrals `B_σ(bᵢ)` is the Balakrishnan integral of the
chart quantizations of the `bᵢ(-t)`:

`Op(B_σ(b)) R = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) Op(b(-t)) R dt`. -/
theorem chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ : Opens ℂ} {m σ : ℝ}
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : m - 2 * σ + 2 < 0)
    (b : ι → ParameterSymbol n Λ ℂ ℂ m) (K : ι → Compacts (CoordinateSpace n))
    (hb : ∀ i, ∀ x ∉ K i, ∀ ξ z, (b i).coefficient ((x, ξ), z) = 0) {r : ℝ} (hr : 0 ≤ r)
    (R : X →L[ℂ] chartSobolevSpace he φ r) :
    chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ ψ
        (fun i ↦ (b i).balakrishnanIntegral hΛ hσ hm)
        (fun i ↦ (b i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
          (hb i)) r ∘L R =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ) •
        (chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ ψ
          (fun i ↦ (b i).toSymbol (-(t : ℂ)))
          (fun i ↦ (b i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
            fun x hx ξ ↦ hb i x hx ξ _) r ∘L R) := by
  -- View all symbols as symbols of order `0`, and split the chart quantizations over the charts.
  rw [← ContinuousLinearMap.comp_assoc,
    ← chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ hm.le _ _
      (fun i ↦ (((b i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
        (hb i)).inclusion hm.le)) (by linarith),
    ContinuousLinearMap.comp_assoc, chartSobolevToLp_comp_chartSobolevQuantization_comp,
    ParameterSymbol.sum_comp_quantizeSobolev_balakrishnanIntegral_comp hΛ hσ hm b hm le_rfl K hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc,
    ← chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ (by linarith : m ≤ 0) _ _
      (fun i ↦ ((b i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
        fun x hx ξ ↦ hb i x hx ξ _).inclusion (by linarith)) (by linarith),
    ContinuousLinearMap.comp_assoc, chartSobolevToLp_comp_chartSobolevQuantization_comp]
  -- The two sides differ only in the proofs of the order inequalities.
  rfl

include hφ in
/-- If an operator `A` is Balakrishnan's integral of the chart quantizations of the symbols
`bᵢ(-t)`, up to a remainder `S` into `H^r(M)`, and the symbols `Tᵢ` are `B_σ(bᵢ) + B_σ(dᵢ)`, then
`A` is the chart quantization of the `Tᵢ` up to `S` and the chart quantization of the `B_σ(dᵢ)`,
which maps into `H^r(M)` as soon as `r` is at most the order gained by the `B_σ(dᵢ)`. -/
theorem eq_chartSobolevQuantization_sub_of_eq_integral_sub {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ : Opens ℂ} {σ m m' k r : ℝ}
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : m - 2 * σ + 2 < 0)
    (hm' : m' - 2 * σ + 2 < 0) (b : ι → ParameterSymbol n Λ ℂ ℂ m)
    (d : ι → ParameterSymbol n Λ ℂ ℂ m') (K : ι → Compacts (CoordinateSpace n))
    (hbK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (b i).coefficient ((x, ξ), z) = 0)
    (hdK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (d i).coefficient ((x, ξ), z) = 0)
    (T : ι → Symbol n ℂ ℂ k) (hT : ∀ i, (T i).HasCompactSpatialSupport) (hk : k ≤ 0)
    (hbk : m - 2 * σ + 2 ≤ k) (hdk : m' - 2 * σ + 2 ≤ k)
    (hsplit : ∀ i, T i = Symbol.inclusion hbk ((b i).balakrishnanIntegral hΛ hσ hm) +
      Symbol.inclusion hdk ((d i).balakrishnanIntegral hΛ hσ hm'))
    (hr : 0 ≤ r) (hrd : r ≤ 0 - (m' - 2 * σ + 2)) (E : X →L[ℂ] chartSobolevSpace he φ 0)
    {A : X →L[ℂ] Lp ℂ 2 μ} {S : X →L[ℂ] chartSobolevSpace he φ r}
    (hA : A = (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-σ) •
      (chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ ψ
        (fun i ↦ (b i).toSymbol (-(t : ℂ))) (fun i ↦ (b i).hasCompactSpatialSupport_toSymbol _
          (K i).isCompact fun x hx ξ ↦ hbK i x hx ξ _) 0 ∘L E)) -
      chartSobolevToLp μ he φ hμ hφ hr ∘L S) :
    A = chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L
        chartSobolevQuantization he φ θ ψ T hT 0 ∘L E -
      chartSobolevToLp μ he φ hμ hφ hr ∘L (chartSobolevInclusion he φ hrd ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ (d i).balakrishnanIntegral hΛ hσ hm')
          (fun i ↦ (d i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm' (K i).isCompact
            (hdK i)) 0 ∘L E + S) := by
  have hbc (i : ι) := (b i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm
    (K i).isCompact (hbK i)
  have hdc (i : ι) := (d i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm'
    (K i).isCompact (hdK i)
  rw [hA, ← chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp hμ he hφ hΛ
    hσ hm b K hbK le_rfl E]
  -- Split the `Tᵢ`, and view each part as a symbol of its own order.
  obtain rfl : T = fun i ↦ Symbol.inclusion hbk ((b i).balakrishnanIntegral hΛ hσ hm) +
      Symbol.inclusion hdk ((d i).balakrishnanIntegral hΛ hσ hm') := funext hsplit
  rw [chartSobolevQuantization_add he φ θ ψ _ _ (fun i ↦ (hbc i).inclusion _)
      (fun i ↦ (hdc i).inclusion _), ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  simp only [← ContinuousLinearMap.comp_assoc]
  rw [chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ _ _ hbc,
    chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ _ _ hdc]
  rw [← chartSobolevToLp_comp_chartSobolevInclusion he φ hμ hφ hr hrd]
  simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add]
  abel

end L2

end TauCeti
