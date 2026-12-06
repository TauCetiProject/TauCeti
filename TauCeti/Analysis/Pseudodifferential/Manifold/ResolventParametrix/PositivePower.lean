/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower
import TauCeti.Analysis.Pseudodifferential.Composition.Classical
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic

/-!
# The positive powers of an operator of Laplace type are chart quantizations of classical symbols

Let `D` be a real differential operator of order at most `2` on a compact manifold `M` modelled on
`ℝⁿ` whose geometric principal symbol is negative definite (an operator of Laplace type such as
`1 - Δ`), `P` its complexification, and `A` the realization of `P` in `L²(M, μ)`, assumed
self-adjoint, strictly positive and with compact resolvent. For `0 < σ < 1` this file shows that
the positive power `A^σ`, whose domain contains `H^{2 σ}(M)`, is patched from classical
pseudodifferential operators of order `2 σ` in the charts, with principal symbols the powers
`q ^ σ` of the principal symbol of `D`, modulo an operator mapping `L²(M, μ)` into every
`H^{2 s}(M)`
(`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`):

`A^σ = ∑ᵢ θᵢ Op(dᵢ) φᵢ - S` on `H^{2 σ}(M)`.

This is the positive counterpart of
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
which writes `A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S'` with classical symbols `cᵢ` of order
`-2 (1 - σ)` and principal symbols `ψᵢ q ^ (-(1 - σ))`, vanishing outside the supports of cutoffs
`ψᵢ` on which `θᵢ = 1`. Since `A^σ = A A^{-(1 - σ)}`
(`LinearPMap.posPow_apply_eq_apply_negPow`), it remains to apply `P` to these chart quantizations.

**Composing with a differential operator in a chart.** Near the support of `ψᵢ`, `P` reads in the
chart `eᵢ` as the differential operator on `ℝⁿ` with symbol `p'ᵢ`, a polynomial of degree `2` in
the frequency whose summands of order `2` make up `qᵢ`. As `Op(cᵢ) f` is supported in the
support of `ψᵢ`, `P ((θᵢ · Op(cᵢ) f) ∘ eᵢ) = (θᵢ · Op(p'ᵢ # cᵢ) f) ∘ eᵢ`, with the composition
symbol `p'ᵢ # cᵢ` (`TauCeti.Symbol.sharp`) and no remainder, since `Op(p'ᵢ # cᵢ) = Op(p'ᵢ) Op(cᵢ)`
exactly. Extending from smooth functions to the Sobolev scale, `P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ` is the chart
quantization of the `p'ᵢ # cᵢ`. These are classical of order `2 + (-2 (1 - σ)) = 2 σ`, with
principal symbol `qᵢ · ψᵢ qᵢ ^ (-(1 - σ)) = ψᵢ qᵢ ^ σ` (`TauCeti.ClassicalSymbol.principal_sharp`).

## Main results

* `TauCeti.complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_eq_sharp`,
  `TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization`: a
  differential operator applied after a chart quantization of symbols supported where the operator
  reads as `Op(p'ᵢ)` is the chart quantization of the compositions `p'ᵢ # cᵢ`, with no remainder.
* `TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`:
  for `0 < σ < 1`, the positive power `A^σ` of an operator of Laplace type is, on `H^{2 σ}(M)`, the
  chart quantization of classical symbols of order `2 σ` with principal symbol `ψᵢ q ^ σ`, modulo an
  operator mapping `L²(M, μ)` into every `H^{2 s}(M)`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers and their symbols).
-/

public section

noncomputable section

open Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology NNReal Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-! ### Composing chart quantizations with a differential operator -/

section Composition

variable {m : ℕ} {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m} {κ : Type*}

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
    (hd : ∀ i, ((ClassicalSymbol.ofDifferentialSymbol m (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).toSymbol.sharp (c i) (hc i)).HasCompactSpatialSupport)
    {r s t : ℝ} (hs : s ≤ r - a) (ht : t ≤ r - (m + a)) (hts : t ≤ s - m) :
    chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val) s t ∘L
        chartSobolevInclusion he φ hs ∘L chartSobolevQuantization he φ θ φ c hc r =
      chartSobolevInclusion he φ ht ∘L chartSobolevQuantization he φ θ φ
        (fun i ↦ (ClassicalSymbol.ofDifferentialSymbol m (s' i) (v' i) (b' i) (hb' i)
          (hk' i)).toSymbol.sharp (c i) (hc i)) hd r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  simp only [ContinuousLinearMap.comp_apply, chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    LinearMap.rangeClosureMap_toRangeClosure]
  rw [chartSobolevExtension_toChartSobolevSpace_of_mem hP hφ hts, map_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦
    complexifyLinearMap_complexCutoffPullback_quantizeSchwartzValue_eq_sharp (he i) (hθψ i)
      (hb' i) (hk' i) (heq i) (hc i) (hcψ i) _

end Composition

/-! ### The symbols of the positive powers in a chart -/

section Symbol

variable {κ : Type*} {k' : κ → ℕ} {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
  {b' : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
  (hk' : ∀ α ∈ s', k' α ≤ 2)

/-- **In one chart.** Let `p'` be the classical symbol of a differential operator of order at most
`2` on `ℝⁿ` whose summands of order `2` make up `q • id`, with `q (x, ξ) > 0` for `ξ ≠ 0`, and let
`c` be a classical symbol of order `-2 (1 - σ)`, vanishing at the positions outside the support of
`ψ`, with principal symbol `ψ(x) q(x, ξ) ^ (-(1 - σ))` at frequencies `‖ξ‖ > 2`. Then the
composition `p' # c` is a classical symbol `d` of order `2 σ`, vanishing at the positions outside
the support of `ψ`, with principal symbol `ψ(x) q(x, ξ) ^ σ` at frequencies `‖ξ‖ > 2`. -/
private theorem exists_classicalSymbol_coefficient_eq_sharp
    {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hpq : ∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    {ψ : CoordinateSpace n → ℝ} {σ : ℝ≥0} (hσ1 : σ ≤ 1)
    (c : ClassicalSymbol n ℂ ℂ (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2))
    (hc : c.toSymbol.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0)
    (hprin : ∀ x ξ, 2 < ‖ξ‖ → c.principal.coefficient (x, ξ) =
      (ψ x * q (x, ξ) ^ (-((1 - σ : ℝ≥0) : ℝ))) • ContinuousLinearMap.id ℂ ℂ) :
    ∃ d : ClassicalSymbol n ℂ ℂ (2 * σ),
      (∀ p, d.toSymbol.coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb'
        hk').toSymbol.sharp c.toSymbol hc).coefficient p) ∧
      (∀ x ∉ tsupport ψ, ∀ ξ, d.toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ x ξ, 2 < ‖ξ‖ → d.principal.coefficient (x, ξ) =
        (ψ x * q (x, ξ) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ) := by
  have hcoe : ((1 - σ : ℝ≥0) : ℝ) = 1 - σ := by rw [NNReal.coe_sub hσ1, NNReal.coe_one]
  have hord : ((2 : ℕ) : ℝ) + (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2) = 2 * σ - ((0 : ℕ) : ℝ) := by
    rw [hcoe]
    push_cast
    ring
  refine ⟨ClassicalSymbol.inclusion 0 hord
    ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').sharp c hc), fun p ↦ by simp,
    fun x hx ξ ↦ ?_, fun x ξ hξ ↦ ?_⟩
  · have hcx : c.toSymbol.coefficient =ᶠ[𝓝 (x, ξ)] 0 := by
      filter_upwards [((isClosed_tsupport ψ).isOpen_compl.preimage continuous_fst).mem_nhds hx]
        with p hp
      exact hcψ p.1 hp p.2
    -- `p'` is a polynomial of degree `2` in the frequency, so `p' # c` is the finite sum of the
    -- terms of the composition expansion, each made of position derivatives of `c`.
    simp only [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_sharp]
    rw [Symbol.sharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero (N := 3) (fun β hβ x ξ ↦
      ClassicalSymbol.mixedDeriv_nil_coefficient_toSymbol_ofDifferentialSymbol_eq_zero _ _ _ _ _ _
        (by rw [hβ]; norm_num) x ξ) hc]
    simp only [Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_inclusion]
    exact sum_eq_zero fun k _ ↦
      Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right hcx _ k
  · -- The principal symbol is `q · ψ q ^ (-(1 - σ)) = ψ q ^ σ`.
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (two_pos.trans hξ)
    have hpow : q (x, ξ) * q (x, ξ) ^ (-((1 - σ : ℝ≥0) : ℝ)) = q (x, ξ) ^ (σ : ℝ) := by
      have hadd := Real.rpow_add (hq x ξ hξ0) 1 (-((1 - σ : ℝ≥0) : ℝ))
      rw [Real.rpow_one] at hadd
      rw [← hadd, hcoe]
      congr 1
      ring
    simp only [ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_sharp,
      HomogeneousSymbol.coefficient_comp,
      ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ0, hpq,
      hprin x ξ hξ]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Complex.real_smul, smul_eq_mul]
    rw [← hpow]
    push_cast
    ring

end Symbol

/-! ### The positive powers -/

section PositivePower

variable {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

/-- **The negative power lands in `H²(M)`.** If `A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S` with symbols
`cᵢ` of order `-2 (1 - σ)` and `S : L²(M, μ) → H^{2 (s + 1)}(M)`, then for `x ∈ H^{2 σ}(M)` the
element `A^{-(1 - σ)} x` of `L²(M, μ)` is the image of `∑ᵢ θᵢ Op(cᵢ) φᵢ x - S x ∈ H²(M)`. -/
private theorem chartSobolevToLp_sub_eq_negPow_chartSobolevRealization
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    {σ : ℝ≥0} (hσ1 : σ ≤ 1) {c : ι → Symbol n ℂ ℂ (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2)}
    (hc : ∀ i, (c i).HasCompactSpatialSupport) {s : ℝ≥0}
    {S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ ((s + 1 : ℝ≥0) * 2)}
    (hS : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (1 - σ) =
      chartSobolevToLp μ he φ hμ hφ (by linarith [(1 - σ : ℝ≥0).coe_nonneg]) ∘L
          chartSobolevQuantization he φ θ φ c hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
        chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S)
    (x : chartSobolevSpace he φ (2 * σ)) :
    chartSobolevToLp μ he φ hμ hφ zero_le_two
        (chartSobolevInclusion he φ (by rw [NNReal.coe_sub hσ1]; push_cast; linarith)
          (chartSobolevQuantization he φ θ φ c hc (2 * σ) x) -
        chartSobolevInclusion he φ (by push_cast; linarith [s.coe_nonneg])
          (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x))) =
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (1 - σ)
          (chartSobolevToLp μ he φ hμ hφ (by positivity) x) := by
  have hQ0 := DFunLike.congr_fun
    (chartSobolevQuantization_comp_chartSobolevInclusion he θ φ hφ _ hc (by positivity)) x
  simp only [ContinuousLinearMap.comp_apply] at hQ0
  rw [hS]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub,
    chartSobolevToLp_chartSobolevInclusion]
  rw [chartSobolevToLp_apply he φ hμ hφ _ x, ContinuousLinearEquiv.symm_apply_apply, hQ0,
    chartSobolevToLp_chartSobolevInclusion]

/-- **From the negative to the positive power.** Let `cᵢ` be symbols of order `-2 (1 - σ)` as in
`exists_classicalSymbol_coefficient_eq_sharp` and suppose that `A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`
with `S : L²(M, μ) → H^{2 (s + 1)}(M)`. If the symbols `dᵢ` of order `2 σ` have the coefficients of
the compositions `p'ᵢ # cᵢ`, then for every `x ∈ H^{2 σ}(M)`,
`A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - P S x`, with the extension `P : H^{2 (s + 1)}(M) → H^{2 s}(M)`. -/
private theorem posPow_chartSobolevRealization_eq_chartSobolevQuantization_sub
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {σ : ℝ≥0} (hσ1 : σ ≤ 1) {c : ι → Symbol n ℂ ℂ (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2)}
    (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0) {s : ℝ≥0}
    {S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ ((s + 1 : ℝ≥0) * 2)}
    (hS : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (1 - σ) =
      chartSobolevToLp μ he φ hμ hφ (by linarith [(1 - σ : ℝ≥0).coe_nonneg]) ∘L
          chartSobolevQuantization he φ θ φ c hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
        chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S)
    {d : ι → Symbol n ℂ ℂ (2 * σ)} (hd : ∀ i, (d i).HasCompactSpatialSupport)
    (hdc : ∀ i p, (d i).coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i)
      (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)).coefficient p)
    (x : chartSobolevSpace he φ (2 * σ)) :
    ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
      ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
        chartSobolevToLp μ he φ hμ hφ (sub_self _).ge
          (chartSobolevQuantization he φ θ φ d hd (2 * σ) x) -
        chartSobolevToLp μ he φ hμ hφ (by positivity)
          ((chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
            ((s + 1 : ℝ≥0) * 2) (s * 2) ∘L S)
            (chartSobolevToLp μ he φ hμ hφ (by positivity) x)) := by
  have hcoe : ((1 - σ : ℝ≥0) : ℝ) = 1 - σ := by rw [NNReal.coe_sub hσ1, NNReal.coe_one]
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  have h2σ : (0 : ℝ) ≤ 2 * σ := by positivity
  have h2a : (2 : ℝ) ≤ 2 * σ - (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2) := by
    rw [hcoe]
    linarith
  have hle : ((2 : ℕ) : ℝ) + (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2) ≤ 2 * σ := by
    rw [hcoe]
    push_cast
    linarith
  have h2s : (2 : ℝ) ≤ ((s + 1 : ℝ≥0) : ℝ) * 2 := by
    push_cast
    linarith [s.coe_nonneg]
  have hd₀ (i : ι) : ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).toSymbol.sharp (c i) (hc i)).HasCompactSpatialSupport := by
    obtain ⟨K, hK, hdK⟩ := Symbol.hasCompactSpatialSupport_iff.1 (hd i)
    exact Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by rw [← hdc, hdK x hx ξ]⟩
  -- `A^{-(1 - σ)} x` is the image of `y = ∑ᵢ θᵢ Op(cᵢ) φᵢ x - S x ∈ H²(M)`.
  have hy := chartSobolevToLp_sub_eq_negPow_chartSobolevRealization hμ he hφ hA h hσ1 hc hS x
  have hdom := hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ he φ hφ
    (ContMDiffMap.complexifyLinearMap D.val) zero_le_two _
  -- So `A^σ x = A A^{-(1 - σ)} x = P y`.
  obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_eq_apply_negPow hpos hker hσ1 hdom
  refine ⟨hx, hpow.trans ?_⟩
  rw [chartSobolevRealization_apply hμ he φ hφ _ _ (y := ⟨_, hdom⟩) hy, map_sub, map_sub]
  congr 1
  · -- `P ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`, which is `∑ᵢ θᵢ Op(dᵢ) φᵢ`.
    have hC := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization he hb' hk'
        hφ hθψ heq hc hcψ hd₀ (t := 0) h2a (sub_nonneg.2 hle) (by norm_num)) x
    have hQd : chartSobolevQuantization he φ θ φ d hd (2 * σ) =
        chartSobolevInclusion he φ (sub_le_sub_left hle _) ∘L
          chartSobolevQuantization he φ θ φ (fun i ↦ (ClassicalSymbol.ofDifferentialSymbol 2
            (s' i) (v' i) (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)) hd₀ (2 * σ) := by
      rw [chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hle _ hd₀
        fun i ↦ (hd₀ i).inclusion hle]
      congr 1
      exact funext fun i ↦ Symbol.ext (funext fun p ↦ by rw [Symbol.coefficient_inclusion, hdc])
    simp only [ContinuousLinearMap.comp_apply] at hC
    rw [hC, hQd, ContinuousLinearMap.comp_apply, chartSobolevToLp_chartSobolevInclusion,
      ← chartSobolevToLp_apply he φ hμ hφ]
  · -- The remainder `P S` maps `L²(M, μ)` into `H^{2 s}(M)`.
    have hE := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
        (hc' := he) (φ := φ) hP hφ h2s (by positivity : (0 : ℝ) ≤ s * 2) (by norm_num)
        (by push_cast; linarith))
      (S (chartSobolevToLp μ he φ hμ hφ h2σ x))
    simp only [ContinuousLinearMap.comp_apply] at hE
    rw [hE, ← chartSobolevToLp_apply he φ hμ hφ, ContinuousLinearMap.comp_apply]

/-- **The positive powers of an operator of Laplace type are chart quantizations of classical
symbols.** Let `D`, `P`, the charts `eᵢ` and the cutoffs `φᵢ`, `ψᵢ`, `θᵢ` be as in
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
suppose that the realization `A` of `P` in `L²(M, μ)` with domain `H²(M)` is self-adjoint, strictly
positive and has compact resolvent, and let `0 < σ < 1`. Then, with `q i` the principal symbol of
`D` read in the chart `eᵢ`, there are classical symbols `dᵢ` of order `2 σ`, vanishing at the
positions outside the support of `ψᵢ`, with principal symbol `ψᵢ(x) q i (x, ξ) ^ σ` at frequencies
`‖ξ‖ > 2`, such that for every `s ≥ 0` there is a bounded operator `S : L²(M, μ) → H^{2 s}(M)` with

`A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x`

for every `x ∈ H^{2 σ}(M)`, read in `L²(M, μ)`; in particular `x` lies in the domain of `A^σ`. Here
`∑ᵢ θᵢ Op(dᵢ) φᵢ` is the chart quantization `H^{2 σ}(M) → H⁰(M)` of the `dᵢ`. The symbols `dᵢ` do
not depend on `s`, so `A^σ - ∑ᵢ θᵢ Op(dᵢ) φᵢ` maps `H^{2 σ}(M)` into every `H^{2 s}(M)`. -/
theorem exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (d : ι → ClassicalSymbol n ℂ ℂ (2 * σ))
        (hd : ∀ i, (d i).toSymbol.HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (d i).toSymbol.coefficient (x, ξ) = 0) ∧
        (∀ i x ξ, 2 < ‖ξ‖ → (d i).principal.coefficient (x, ξ) =
          (ψ i x * q i (x, ξ) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ) ∧
        ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
          ∀ x : chartSobolevSpace he φ (2 * σ),
            ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
              ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
                (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
              (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
                  (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
                chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ
                  (fun i ↦ (d i).toSymbol) hd (2 * σ) x) -
                chartSobolevToLp μ he φ hμ hφ (by positivity)
                  (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x)) := by
  have hσ0' : 0 < (1 - σ : ℝ≥0) := tsub_pos_of_lt hσ1
  have hσ1' : (1 - σ : ℝ≥0) < 1 := tsub_lt_self one_pos hσ
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, c, hc, hcψ, hprin, hS⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hφψ hθψ hA h hpos hker hσ0' hσ1'
  -- In the chart `eᵢ`, `dᵢ` is the composition `p'ᵢ # cᵢ` of the symbol `p'ᵢ` of `P` there.
  have hq0 (i : ι) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  choose d hdc hdψ hprin_d using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq0 i) (hpq i) hσ1.le (c i) (hc i) (hcψ i) (hprin i)
  have hd (i : ι) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d, hd, hdψ, hprin_d, fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  exact ⟨_, posPow_chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hA h hpos
    hker hb' hk' heq hσ1.le (fun i ↦ hc i) (fun i ↦ hcψ i) hS hd hdc⟩

end PositivePower

end TauCeti
