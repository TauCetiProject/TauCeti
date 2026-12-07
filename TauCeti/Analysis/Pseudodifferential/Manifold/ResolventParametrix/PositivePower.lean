/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower
import TauCeti.Analysis.Pseudodifferential.Composition.Classical
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.DifferentialOperator

/-!
# The positive powers of an operator of Laplace type are chart quantizations of classical symbols

Let `D` be a real differential operator of order at most `2` on a compact manifold `M` modelled on
`ℝⁿ` whose geometric principal symbol is negative definite (an operator of Laplace type such as
`1 - Δ`), `P` its complexification, and `A` the realization of `P` in `L²(M, μ)`, assumed
self-adjoint, strictly positive and with compact resolvent. For every real `σ ≥ 0` this file shows
that the positive power `A^σ`, whose domain contains `H^{2 σ}(M)`, is patched from classical
pseudodifferential operators of order `2 σ` in the charts, with principal symbols the powers
`q ^ σ` of the principal symbol of `D`, modulo an operator mapping `H^{2 σ}(M)` into every
`H^{2 s}(M)`
(`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`):

`A^σ = ∑ᵢ θᵢ Op(dᵢ) φᵢ - S` on `H^{2 σ}(M)`.

Write `σ = τ + k` with `0 ≤ τ < 1` and `k` a natural number. The proof has three steps.

**The powers `0 < σ < 1`.** By
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
`A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S'` with classical symbols `cᵢ` of order `-2 (1 - σ)` and
principal symbols `ψᵢ q ^ (-(1 - σ))`, vanishing outside the supports of cutoffs `ψᵢ` on which
`θᵢ = 1`. Since `A^σ = A A^{-(1 - σ)}` (`LinearPMap.posPow_apply_eq_apply_negPow`), it remains to
apply `P` to these chart quantizations.

**The power `0`.** `A^0` is the identity, and so is the chart quantization `∑ᵢ θᵢ Op(ψᵢ) φᵢ` of the
symbols `ψᵢ(x)` of order `0`: `Op(ψᵢ)` is multiplication by `ψᵢ`, which is `1` on the support of
`φᵢ`, as is `θᵢ`, and the `φᵢ` add up to `1`.

**From `σ` to `σ + 1`.** On `H^{2 (σ + 1)}(M)`, `A^σ = ∑ᵢ θᵢ Op(dᵢ) φᵢ - S` takes values in
`H²(M)`, the domain of `A`, and `A^{σ + 1} = A A^σ`
(`LinearPMap.posPow_add_one_apply_eq_apply_posPow`). So again it remains to apply `P`.

**Composing with a differential operator in a chart.** Near the support of `ψᵢ`, `P` reads in the
chart `eᵢ` as the differential operator on `ℝⁿ` with symbol `p'ᵢ`, a polynomial of degree `2` in
the frequency whose summands of order `2` make up `qᵢ`. For a symbol `cᵢ` vanishing outside the
support of `ψᵢ`, `Op(cᵢ) f` is supported there, so
`P ((θᵢ · Op(cᵢ) f) ∘ eᵢ) = (θᵢ · Op(p'ᵢ # cᵢ) f) ∘ eᵢ`, with the composition symbol `p'ᵢ # cᵢ`
(`TauCeti.Symbol.sharp`) and no remainder, since `Op(p'ᵢ # cᵢ) = Op(p'ᵢ) Op(cᵢ)` exactly. Extending
from smooth functions to the Sobolev scale, `P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ` is the chart quantization of the
`p'ᵢ # cᵢ`
(`TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization`). If `cᵢ`
is classical of order `a` with principal symbol `ψᵢ qᵢ ^ r`, these are classical of order `a + 2`,
with principal symbol `qᵢ · ψᵢ qᵢ ^ r = ψᵢ qᵢ ^ (r + 1)`
(`TauCeti.ClassicalSymbol.principal_sharp`).

## Main results

* `TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`:
  for every `σ ≥ 0`, the positive power `A^σ` of an operator of Laplace type is, on `H^{2 σ}(M)`,
  the chart quantization of classical symbols of order `2 σ` with principal symbol `ψᵢ q ^ σ`,
  modulo an operator mapping `H^{2 σ}(M)` into every `H^{2 s}(M)`.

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

/-! ### The symbols of the positive powers in a chart -/

section Symbol

variable {κ : Type*} {k' : κ → ℕ} {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
  {b' : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
  (hk' : ∀ α ∈ s', k' α ≤ 2)

/-- **In one chart.** Let `p'` be the classical symbol of a differential operator of order at most
`2` on `ℝⁿ` whose summands of order `2` make up `q • id`, with `q (x, ξ) > 0` for `ξ ≠ 0`, and let
`c` be a classical symbol of order `a`, vanishing at the positions outside the support of `ψ`, with
principal symbol `ψ(x) q(x, ξ) ^ r` at frequencies `‖ξ‖ > 2`. Then the composition `p' # c` is a
classical symbol `d` of order `a + 2`, vanishing at the positions outside the support of `ψ`, with
principal symbol `ψ(x) q(x, ξ) ^ (r + 1)` at frequencies `‖ξ‖ > 2`. -/
private theorem exists_classicalSymbol_coefficient_eq_sharp
    {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hpq : ∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    {ψ : CoordinateSpace n → ℝ} {a m r r' : ℝ} (ham : 2 + a = m) (hr : r + 1 = r')
    (c : ClassicalSymbol n ℂ ℂ a) (hc : c.toSymbol.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0)
    (hprin : ∀ x ξ, 2 < ‖ξ‖ → c.principal.coefficient (x, ξ) =
      (ψ x * q (x, ξ) ^ r) • ContinuousLinearMap.id ℂ ℂ) :
    ∃ d : ClassicalSymbol n ℂ ℂ m,
      (∀ p, d.toSymbol.coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb'
        hk').toSymbol.sharp c.toSymbol hc).coefficient p) ∧
      (∀ x ∉ tsupport ψ, ∀ ξ, d.toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ x ξ, 2 < ‖ξ‖ → d.principal.coefficient (x, ξ) =
        (ψ x * q (x, ξ) ^ r') • ContinuousLinearMap.id ℂ ℂ) := by
  have hord : ((2 : ℕ) : ℝ) + a = m - ((0 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine ⟨ClassicalSymbol.inclusion 0 hord
    ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').sharp c hc), fun p ↦ by simp,
    fun x hx ξ ↦ ?_, fun x ξ hξ ↦ ?_⟩
  · simp only [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_sharp]
    exact ClassicalSymbol.coefficient_ofDifferentialSymbol_sharp_eq_zero_of_notMem hb' hk' hc
      (isClosed_tsupport ψ) hcψ hx ξ
  · -- The principal symbol is `q · ψ q ^ r = ψ q ^ (r + 1)`.
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (two_pos.trans hξ)
    have hpow : q (x, ξ) * q (x, ξ) ^ r = q (x, ξ) ^ r' := by
      rw [← hr, Real.rpow_add (hq x ξ hξ0), Real.rpow_one, mul_comm]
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

/-- The conclusion of
`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub` for
the power `σ` and the chart symbols `q i`: there are classical symbols `dᵢ` of order `2 σ`,
vanishing at the positions outside the supports of the `ψᵢ`, with principal symbols
`ψᵢ(x) q i (x, ξ) ^ σ` at frequencies `‖ξ‖ > 2`, such that for every `s ≥ 0` there is a bounded
operator `S : L²(M, μ) → H^{2 s}(M)` with `A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x` on `H^{2 σ}(M)`. -/
private def PosPowChartQuantization
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ) (σ : ℝ≥0) : Prop :=
  ∃ (d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)) (hd : ∀ i, (d i).toSymbol.HasCompactSpatialSupport),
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
              (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x))

/-- **Applying `P` after a chart quantization.** Let `cᵢ` be symbols of order `a`, vanishing outside
the supports of the `ψᵢ`, and `dᵢ` symbols of order `r ≥ a + 2` with the coefficients of the
compositions `p'ᵢ # cᵢ`. For `x ∈ H^r(M)` and `w ∈ H^{2 (s + 1)}(M)`, the element
`y = ∑ᵢ θᵢ Op(cᵢ) φᵢ x - w` of `H²(M)` lies in the domain of the realization `A` of `P`, and
`A y = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - P w`, with the extension `P : H^{2 (s + 1)}(M) → H^{2 s}(M)`. -/
private theorem chartSobolevRealization_eq_chartSobolevQuantization_sub
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {a r : ℝ} (har : 2 ≤ r - a) {c : ι → Symbol n ℂ ℂ a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0)
    {d : ι → Symbol n ℂ ℂ r} (hd : ∀ i, (d i).HasCompactSpatialSupport)
    (hdc : ∀ i p, (d i).coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i)
      (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)).coefficient p)
    {s : ℝ≥0} (x : chartSobolevSpace he φ r) (w : chartSobolevSpace he φ ((s + 1 : ℝ≥0) * 2))
    {f : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).domain}
    (hf : chartSobolevToLp μ he φ hμ hφ zero_le_two
        (chartSobolevInclusion he φ har (chartSobolevQuantization he φ θ φ c hc r x) -
          chartSobolevInclusion he φ (by push_cast; linarith [s.coe_nonneg]) w) = f) :
    chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2) f =
      chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ d hd r x) -
        chartSobolevToLp μ he φ hμ hφ (by positivity)
          (chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
            ((s + 1 : ℝ≥0) * 2) (s * 2) w) := by
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  have hle : ((2 : ℕ) : ℝ) + a ≤ r := by
    push_cast
    linarith
  have h2s : (2 : ℝ) ≤ ((s + 1 : ℝ≥0) : ℝ) * 2 := by
    push_cast
    linarith [s.coe_nonneg]
  have hd₀ (i : ι) := ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp
    (v := v' i) (hb' i) (hk' i) (hc i) (ψ i).hasCompactSupport.isCompact (hcψ i)
  rw [chartSobolevRealization_apply hμ he φ hφ _ _ hf, map_sub, map_sub]
  congr 1
  · -- `P ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`, which is `∑ᵢ θᵢ Op(dᵢ) φᵢ`.
    have hC := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization he hb' hk'
        hφ hθψ heq hc hcψ (t := 0) har (by norm_num)) x
    have hQd : chartSobolevQuantization he φ θ φ d hd r =
        chartSobolevInclusion he φ (sub_le_sub_left hle _) ∘L
          chartSobolevQuantization he φ θ φ (fun i ↦ (ClassicalSymbol.ofDifferentialSymbol 2
            (s' i) (v' i) (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)) hd₀ r := by
      rw [chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hle _ hd₀
        fun i ↦ (hd₀ i).inclusion hle]
      congr 1
      exact funext fun i ↦ Symbol.ext (funext fun p ↦ by rw [Symbol.coefficient_inclusion, hdc])
    simp only [ContinuousLinearMap.comp_apply] at hC
    rw [hC, hQd, ContinuousLinearMap.comp_apply, chartSobolevToLp_chartSobolevInclusion,
      ← chartSobolevToLp_apply he φ hμ hφ]
  · -- The extension of `P` maps `H^{2 (s + 1)}(M)` into `H^{2 s}(M)`.
    have hE := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
        (hc' := he) (φ := φ) hP hφ h2s (by positivity : (0 : ℝ) ≤ s * 2) (by norm_num)
        (by push_cast; linarith)) w
    simp only [ContinuousLinearMap.comp_apply] at hE
    rw [hE, ← chartSobolevToLp_apply he φ hμ hφ]

/-! #### The powers `0 < σ < 1` -/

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

/-- **From the negative to the positive power.** Let `cᵢ` be symbols of order `-2 (1 - σ)` vanishing
outside the supports of the `ψᵢ`, and suppose that `A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S` with
`S : L²(M, μ) → H^{2 (s + 1)}(M)`. If the symbols `dᵢ` of order `2 σ` have the coefficients of the
compositions `p'ᵢ # cᵢ`, then for every `x ∈ H^{2 σ}(M)`,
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
  -- `A^{-(1 - σ)} x` is the image of `y = ∑ᵢ θᵢ Op(cᵢ) φᵢ x - S x ∈ H²(M)`.
  have hy := chartSobolevToLp_sub_eq_negPow_chartSobolevRealization hμ he hφ hA h hσ1 hc hS x
  have hdom := hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ he φ hφ
    (ContMDiffMap.complexifyLinearMap D.val) zero_le_two _
  -- So `A^σ x = A A^{-(1 - σ)} x = P y`.
  obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_eq_apply_negPow hpos hker hσ1 hdom
  exact ⟨hx, hpow.trans (chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hb'
    hk' heq _ hc hcψ hd hdc x _ hy)⟩

/-- **The powers `0 < σ < 1`.** With the chart symbols `q i` of `D` read in the charts, the positive
power `A^σ` is, on `H^{2 σ}(M)`, the chart quantization of classical symbols of order `2 σ` with
principal symbols `ψᵢ q i ^ σ`, modulo operators mapping `L²(M, μ)` into every `H^{2 s}(M)`. -/
private theorem exists_posPow_chartSobolevRealization_eq_of_lt_one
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
      PosPowChartQuantization hμ he hφ hA h ψ θ q σ := by
  have hσ0' : 0 < (1 - σ : ℝ≥0) := tsub_pos_of_lt hσ1
  have hσ1' : (1 - σ : ℝ≥0) < 1 := tsub_lt_self one_pos hσ
  have hcoe : ((1 - σ : ℝ≥0) : ℝ) = 1 - σ := by rw [NNReal.coe_sub hσ1.le, NNReal.coe_one]
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, c, hc, hcψ, hprin, hS⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hφψ hθψ hA h hpos hker hσ0' hσ1'
  -- In the chart `eᵢ`, `dᵢ` is the composition `p'ᵢ # cᵢ` of the symbol `p'ᵢ` of `P` there.
  have hq0 (i : ι) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  choose d hdc hdψ hprin_d using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq0 i) (hpq i) (m := 2 * σ) (r' := σ) (by linarith) (by linarith) (c i) (hc i)
    (hcψ i) (hprin i)
  have hd (i : ι) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d, hd, hdψ, hprin_d, fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  exact ⟨_, posPow_chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hA h hpos
    hker hb' hk' heq hσ1.le (fun i ↦ hc i) (fun i ↦ hcψ i) hS hd hdc⟩

/-! #### The power `0` -/

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
include hφ in
/-- On smooth functions, the chart quantization of symbols equal to `ψᵢ(x)` is the identity:
`∑ᵢ (θᵢ · Op(dᵢ) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ = u`, as `Op(dᵢ)` is multiplication by `ψᵢ`, the cutoffs
`ψᵢ` and `θᵢ` are `1` on the support of `φᵢ`, and the `φᵢ` add up to `1`. -/
private theorem sum_complexCutoffPullback_quantizeSchwartzValue_eq_self
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) {m : ℝ} {d : ι → Symbol n ℂ ℂ m}
    (hdc : ∀ i x ξ, (d i).coefficient (x, ξ) = ψ i x • ContinuousLinearMap.id ℂ ℂ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (d i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _)) = u := by
  -- Each summand is `(φᵢ ∘ eᵢ) u`.
  have hsum (i : ι) : (e i).complexCutoffPullback (he i) (θ i)
      (ContMDiffMap.ofContDiff (quantizeSchwartzValue (d i).coefficient
        ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      (e i).complexCutoffPullback (he i) (φ i) 1 * u := by
    ext p
    by_cases hp : p ∈ (e i).source
    · rw [complexCutoffPullback_apply_of_mem (he i) _ _ hp, ContMDiffMap.coe_ofContDiff,
        quantizeSchwartzValue_congr_left (b := (Symbol.ofSpatial
          (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ i).contDiff.smul contDiff_const)).coefficient)
          (fun ξ ↦ by rw [hdc, Symbol.coefficient_ofSpatial]),
        Symbol.quantizeSchwartzValue_ofSpatial,
        cutoffPushforwardSchwartz_apply_eq_of_mem (he i) _ _ hp,
        ContMDiffMap.coe_mul, Pi.mul_apply, complexCutoffPullback_one_apply,
        cutoffPullback_one_apply_of_mem (he i) _ hp]
      by_cases hφp : φ i (e i p) = 0
      · simp [hφp]
      · -- On the support of `φᵢ`, both `ψᵢ` and `θᵢ` are `1`.
        have hψ1 : ψ i (e i p) = 1 := (hφψ i).self_of_nhdsSet _ (subset_tsupport _ hφp)
        have hθ1 : θ i (e i p) = 1 :=
          hθψ i _ (subset_tsupport _ (by rw [Function.mem_support, hψ1]; exact one_ne_zero))
        simp [hψ1, hθ1]
    · simp [complexCutoffPullback_apply_of_notMem (he i) _ _ hp]
  simp only [hsum, ← Finset.sum_mul, sum_complexCutoffPullback_one_eq_one he φ hφ, one_mul]

/-- **The identity as a chart quantization.** The chart quantization `H^r(M) → H^{r - m}(M)` of
symbols equal to `ψᵢ(x)`, read in `L²(M, μ)`, is the inclusion of `H^r(M)`. -/
private theorem chartSobolevToLp_chartSobolevQuantization_eq_self
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) {m : ℝ} {d : ι → Symbol n ℂ ℂ m}
    (hd : ∀ i, (d i).HasCompactSpatialSupport)
    (hdc : ∀ i x ξ, (d i).coefficient (x, ξ) = ψ i x • ContinuousLinearMap.id ℂ ℂ) {r : ℝ}
    (hr : 0 ≤ r - m) (hr' : 0 ≤ r) (x : chartSobolevSpace he φ r) :
    chartSobolevToLp μ he φ hμ hφ hr (chartSobolevQuantization he φ θ φ d hd r x) =
      chartSobolevToLp μ he φ hμ hφ hr' x := by
  have hQ : chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevQuantization he φ θ φ d hd r =
      chartSobolevToLp μ he φ hμ hφ hr' := by
    refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
      chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace,
      sum_complexCutoffPullback_quantizeSchwartzValue_eq_self he hφ hφψ hθψ hdc]
  exact DFunLike.congr_fun hQ x

/-- **The power `0`.** `A^0` is the identity, the chart quantization of the symbols `ψᵢ(x)` of order
`0`, whose principal symbols are `ψᵢ q i ^ 0`, with remainder `0`. -/
private theorem posPowChartQuantization_zero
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
    (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ) :
    PosPowChartQuantization hμ he hφ hA h ψ θ q 0 := by
  have hord : (0 : ℝ) = 2 * ((0 : ℝ≥0) : ℝ) - ((0 : ℕ) : ℝ) := by simp
  let d : ι → ClassicalSymbol n ℂ ℂ (2 * ((0 : ℝ≥0) : ℝ)) := fun i ↦
    ClassicalSymbol.inclusion 0 hord (ClassicalSymbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const))
  have hdc (i : ι) (x ξ : CoordinateSpace n) :
      (d i).toSymbol.coefficient (x, ξ) = ψ i x • ContinuousLinearMap.id ℂ ℂ := by
    simp only [d, ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial]
  have hdψ (i : ι) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i)) (ξ : CoordinateSpace n) :
      (d i).toSymbol.coefficient (x, ξ) = 0 := by
    rw [hdc, image_eq_zero_of_notMem_tsupport hx]
    simp
  have hd (i : ι) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  refine ⟨d, hd, hdψ, fun i x ξ hξ ↦ ?_, fun s ↦ ⟨0, fun x ↦ ?_⟩⟩
  · have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (two_pos.trans hξ)
    simp only [d, ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal,
      ClassicalSymbol.coefficient_principal_ofSpatial _ _ hξ0]
    simp
  · -- `A^{-0} = 1`, so `A^0` is the identity.
    obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq (hA := hA) (h := h) (s := 0)
      hpos hker (f := chartSobolevToLp μ he φ hμ hφ (by positivity) x)
      (by rw [LinearPMap.negPow_zero hpos, one_apply_eq_self])
    refine ⟨hx, hpow.trans ?_⟩
    rw [zero_apply, map_zero, sub_zero,
      chartSobolevToLp_chartSobolevQuantization_eq_self hμ he hφ hφψ hθψ _ (fun i ↦ hdc i)]

/-! #### From `σ` to `σ + 1` -/

/-- **From `σ` to `σ + 1`.** If `A^σ` is, on `H^{2 σ}(M)`, the chart quantization of classical
symbols `dᵢ` of order `2 σ` with principal symbols `ψᵢ q i ^ σ` modulo smoothing remainders, then
`A^{σ + 1} = A A^σ` is, on `H^{2 (σ + 1)}(M)`, the chart quantization of the classical symbols
`p'ᵢ # dᵢ` of order `2 (σ + 1)` with principal symbols `ψᵢ q i ^ (σ + 1)`, modulo the remainders
`P S`. -/
private theorem PosPowChartQuantization.add_one
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    {hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2))}
    {h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent}
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2) {q : ι → CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ i x ξ, ξ ≠ 0 → 0 < q i (x, ξ))
    (hpq : ∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
      (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {σ : ℝ≥0} (H : PosPowChartQuantization hμ he hφ hA h ψ θ q σ) :
    PosPowChartQuantization hμ he hφ hA h ψ θ q (σ + 1) := by
  obtain ⟨d, hd, hdψ, hprin, hS⟩ := H
  -- In the chart `eᵢ`, the new symbol is the composition `p'ᵢ # dᵢ`.
  choose d' hd'c hd'ψ hprin' using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq i) (hpq i) (m := 2 * ((σ + 1 : ℝ≥0) : ℝ)) (r' := ((σ + 1 : ℝ≥0) : ℝ))
    (by push_cast; ring) (by push_cast; ring) (d i) (hd i) (hdψ i) (hprin i)
  have hd' (i : ι) : (d' i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hd'ψ i⟩
  refine ⟨d', hd', hd'ψ, hprin', fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  refine ⟨chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
    ((s + 1 : ℝ≥0) * 2) (s * 2) ∘L S, fun x ↦ ?_⟩
  have h2σ : 2 * (σ : ℝ) ≤ 2 * ((σ + 1 : ℝ≥0) : ℝ) := by
    push_cast
    linarith
  have h2 : (2 : ℝ) ≤ 2 * ((σ + 1 : ℝ≥0) : ℝ) - 2 * σ := by
    push_cast
    linarith
  -- On `H^{2 (σ + 1)}(M) ⊆ H^{2 σ}(M)`, `A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x`, the image of
  -- `y = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x ∈ H²(M)`.
  have hxx : chartSobolevToLp μ he φ hμ hφ (by positivity) (chartSobolevInclusion he φ h2σ x) =
      chartSobolevToLp μ he φ hμ hφ (by positivity) x :=
    chartSobolevToLp_chartSobolevInclusion ..
  rw [← hxx]
  obtain ⟨hx, hσx⟩ := hS (chartSobolevInclusion he φ h2σ x)
  have hQ := DFunLike.congr_fun (chartSobolevQuantization_comp_chartSobolevInclusion he θ φ hφ
    (fun i ↦ (d i).toSymbol) hd h2σ) x
  simp only [ContinuousLinearMap.comp_apply] at hQ
  have hy : chartSobolevToLp μ he φ hμ hφ zero_le_two
      (chartSobolevInclusion he φ h2 (chartSobolevQuantization he φ θ φ (fun i ↦ (d i).toSymbol)
          hd (2 * ((σ + 1 : ℝ≥0) : ℝ)) x) -
        chartSobolevInclusion he φ (by push_cast; linarith [s.coe_nonneg])
          (S (chartSobolevToLp μ he φ hμ hφ (by positivity) (chartSobolevInclusion he φ h2σ x)))) =
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ := by
    rw [hσx]
    simp only [map_sub, hQ, chartSobolevToLp_chartSobolevInclusion]
  have hdom := hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ he φ hφ
    (ContMDiffMap.complexifyLinearMap D.val) zero_le_two _
  -- So `A^{σ + 1} x = A A^σ x = P y`.
  obtain ⟨hx', hpow⟩ := LinearPMap.posPow_add_one_apply_eq_apply_posPow hpos hker σ ⟨_, hx⟩ hdom
  exact ⟨hx', hpow.trans (chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hb'
    hk' heq h2 hd hdψ hd' hd'c x _ hy)⟩

/-! #### Every power -/

/-- **The positive powers of an operator of Laplace type are chart quantizations of classical
symbols.** Let `D`, `P`, the charts `eᵢ` and the cutoffs `φᵢ`, `ψᵢ`, `θᵢ` be as in
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
suppose that the realization `A` of `P` in `L²(M, μ)` with domain `H²(M)` is self-adjoint, strictly
positive and has compact resolvent, and let `σ ≥ 0`. Then, with `q i` the principal symbol of `D`
read in the chart `eᵢ`, there are classical symbols `dᵢ` of order `2 σ`, vanishing at the positions
outside the support of `ψᵢ`, with principal symbol `ψᵢ(x) q i (x, ξ) ^ σ` at frequencies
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
    (σ : ℝ≥0) :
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
  -- Write `σ = τ + k` with `0 ≤ τ < 1` and `k = ⌊σ⌋`.
  have hτ1 : σ - ⌊σ⌋₊ < 1 := (tsub_lt_iff_left (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))).2
    (Nat.lt_floor_add_one σ)
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, H⟩ :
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
        PosPowChartQuantization hμ he hφ hA h ψ θ q (σ - ⌊σ⌋₊) := by
    rcases eq_zero_or_pos (σ - ⌊σ⌋₊) with hτ | hτ
    · -- For `τ = 0` only the chart symbols of `D` are needed, here taken from the power `1 / 2`.
      obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, -⟩ :=
        exists_posPow_chartSobolevRealization_eq_of_lt_one hμ he hφ hD hφψ hθψ hA h hpos hker
          (σ := 1 / 2) (by norm_num) (by norm_num)
      rw [hτ]
      exact ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq,
        posPowChartQuantization_zero hμ he hφ hφψ hθψ hA h hpos hker q⟩
    · exact exists_posPow_chartSobolevRealization_eq_of_lt_one hμ he hφ hD hφψ hθψ hA h hpos hker
        hτ hτ1
  have hq0 (i : ι) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  -- Then raise the power `τ` by one `k` times.
  have hk (k : ℕ) : PosPowChartQuantization hμ he hφ hA h ψ θ q (σ - ⌊σ⌋₊ + k) := by
    induction k with
    | zero => simpa using H
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.add_one hμ he hφ hθψ hpos hker hb' hk' hq0 hpq heq
  have hσ : σ - ⌊σ⌋₊ + ⌊σ⌋₊ = σ := tsub_add_cancel_of_le (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))
  exact ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, hσ ▸ hk ⌊σ⌋₊⟩

end PositivePower

end TauCeti
