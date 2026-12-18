/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.Differential
public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# A differential operator after a chart quantization

Let `D` be a real differential operator of order at most `m` on a manifold `M` modelled on `ℝⁿ`,
and `P` its complexification. Near the support of a cutoff `ψ` in a chart `e`, suppose `P` reads in
the chart as the differential operator on `ℝⁿ` with symbol `p'`. For a symbol `c` vanishing outside
the support of `ψ`, the function `Op(c) f` is supported there, so applying `P` after the chart
quantization of `c` is exactly the chart quantization of the composition symbol `p' # c`
(`TauCeti.Symbol.sharp`), with no remainder, since `Op(p' # c) = Op(p') Op(c)`.

## Main results

* `TauCeti.complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_eq_sharp`: in one chart,
  `P ((θ · Op(c) f) ∘ e) = (θ · Op(p' # c) f) ∘ e`.
* `TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization`: on the
  Sobolev scale, `P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`, up to inclusions of Sobolev spaces.
-/

public section

noncomputable section

open Filter Finset Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Topology Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

variable {m : ℕ} {κ : Type*}

variable {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m}

/-- **A differential operator after a chart quantization, in one chart.** Let `D` be a real
differential operator of order at most `m` on `M`, `P` its complexification, `e` a chart, `ψ`, `θ`
cutoffs in its target with `θ = 1` on the support of `ψ`, and `p'` the classical symbol of a
differential operator of order at most `m` on `ℝⁿ` whose full symbol equals, near the support of
`ψ`, that of the chart compression of `D` by `θ`. For a symbol `c` vanishing at the positions
outside the support of `ψ` and a Schwartz function `f`, the pullback `g` through `θ` of `Op(c) f`
satisfies `P g = (θ · Op(p' # c) f) ∘ e`, with the composition symbol `p' # c` and no remainder. -/
theorem complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_eq_sharp
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1) {k' : κ → ℕ}
    {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
    {b' : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
    (hk' : ∀ α ∈ s', k' α ≤ m)
    (heq : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, differentialSymbol s' v' b' (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ m D)).toSymbol.coefficient (x, ξ))
    {a : ℝ} {c : Symbol n ℂ ℂ a} (hc : c.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.coefficient (x, ξ) = 0) (f : 𝓢(CoordinateSpace n, ℂ)) :
    ContMDiffMap.complexifyLinearMap D.val (e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue c.coefficient f)
          (Symbol.contDiff_quantizeSchwartzValue _ _))) =
      e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((ClassicalSymbol.ofDifferentialSymbol m s' v' b' hb' hk').toSymbol.sharp c
          hc).coefficient f) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  -- `w = Op(c) f`, as a Schwartz function supported in the support of `ψ`.
  set w := (hc.hasCompactSupport_quantizeSchwartzValue f).toSchwartzMap
    (c.contDiff_quantizeSchwartzValue f) with hw_def
  have hw : ⇑w = quantizeSchwartzValue c.coefficient f :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hwψ : tsupport w ⊆ tsupport ψ := by
    refine closure_minimal (Function.support_subset_iff'.2 fun x hx ↦ ?_) (isClosed_tsupport _)
    rw [hw, quantizeSchwartzValue_congr_left (b := 0) (hcψ x hx), quantizeSchwartzValue_zero_left]
  have hgw : ContMDiffMap.ofContDiff (quantizeSchwartzValue c.coefficient f)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext y
    simp [hw]
  rw [hgw, complexifyLinearMap_complexCutoffPullback_eq_quantizeSchwartzValue he D
    fun y hy ↦ hθψ y (hwψ hy)]
  congr 1
  ext y
  simp only [ContMDiffMap.coe_ofContDiff]
  rw [Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hc, ← hw_def]
  -- Near the support of `ψ` the two symbols agree; away from it both operators vanish on `w`.
  obtain ⟨U, -, hψU, hUeq⟩ := mem_nhdsSet_iff_exists.1 heq
  by_cases hy : y ∈ U
  · refine quantizeSchwartzValue_congr_left (fun ξ ↦ ?_) w
    rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol, hUeq hy ξ]
  · have h0 (g : CoordinateSpace n → ℂ) (hg : Function.support g ⊆ tsupport w) : g y = 0 :=
      Function.notMem_support.1 fun h ↦ hy (hψU (hwψ (hg h)))
    rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol,
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol,
      h0 _ (support_quantizeSchwartzValue_differentialSymbol_subset _ _ _ w),
      h0 _ (support_quantizeSchwartzValue_differentialSymbol_subset _ _ _ w)]

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {k' : ι → κ → ℕ}
  {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
  {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
  (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ m)

/-- **A differential operator after a chart quantization, on the Sobolev scale.** Let `φᵢ` be
cutoffs in charts `eᵢ` whose readings on `M` add up to `1`, and `ψᵢ`, `θᵢ`, `p'ᵢ` as in
`TauCeti.complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_eq_sharp` in each chart.
For symbols `cᵢ` of order `a` vanishing outside the supports of the `ψᵢ`, the extension of `P` to
`H^s(M) → H^t(M)`, composed with the chart quantization `H^r(M) → H^{r - a}(M)` of the `cᵢ`
through the `φᵢ` and `θᵢ`, is the chart quantization `H^r(M) → H^{r - (m + a)}(M)` of the
compositions `p'ᵢ # cᵢ`, up to the inclusions of Sobolev spaces:
`P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`. -/
theorem chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) m D)).toSymbol.coefficient (x, ξ))
    {a : ℝ} {c : ι → Symbol n ℂ ℂ a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0)
    {r s t : ℝ} (hs : s ≤ r - a) (hts : t ≤ s - m) :
    chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val) s t ∘L
        chartSobolevInclusion he φ hs ∘L chartSobolevQuantization he φ θ φ c hc r =
      chartSobolevInclusion he φ (by linarith : t ≤ r - (m + a)) ∘L
        chartSobolevQuantization he φ θ φ
        (fun i ↦ (ClassicalSymbol.ofDifferentialSymbol m (s' i) (v' i) (b' i) (hb' i)
          (hk' i)).toSymbol.sharp (c i) (hc i))
        (fun i ↦ ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp (hb' i) (hk' i)
          (hc i) (ψ i).hasCompactSupport.isCompact (hcψ i)) r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  simp only [ContinuousLinearMap.comp_apply, chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    patchedSymbolQuantization_apply, LinearMap.rangeClosureMap_toRangeClosure]
  rw [chartSobolevExtension_toChartSobolevSpace_of_mem hP hφ hts, map_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦
    complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_eq_sharp (he i) (hθψ i)
      (hb' i) (hk' i) (heq i) (hc i) (hcψ i) _

end TauCeti
