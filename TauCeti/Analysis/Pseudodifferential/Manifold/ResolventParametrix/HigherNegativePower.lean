/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower
public import TauCeti.Analysis.Pseudodifferential.Composition.Division
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.DifferentialOperator

/-!
# From the negative power `A^{-σ}` to `A^{-(σ + 1)}` for an operator of Laplace type

Let `D` be a real differential operator of order at most `2` on a compact manifold `M` modelled on
`ℝⁿ` whose geometric principal symbol is negative definite (an operator of Laplace type such as
`1 - Δ`), `P` its complexification, and `A` the realization of `P` in `L²(M, μ)`, assumed
self-adjoint, strictly positive and with compact resolvent. Balakrishnan's formula describes the
negative powers `A^{-σ}` for `0 < σ < 1` as chart quantizations of classical symbols
(`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`).
This file passes from `A^{-σ}` to `A^{-(σ + 1)} = A^{-1} A^{-σ}` without a new contour integral.

**The step.** Suppose that `A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S` for classical symbols `cᵢ` of order
`a ≤ 0` vanishing at the positions outside closed sets `Kᵢ`, with `S : L²(M, μ) → H^{2 s}(M)` for
every `s`. Let `p'ᵢ` be the symbols of `P` in the charts near the supports of cutoffs `ψᵢ` with
`ψᵢ = 1` on `Kᵢ` and `θᵢ = 1` on the support of `ψᵢ`, with elliptic principal symbols. In each
chart, dividing `cᵢ` by `p'ᵢ` (`TauCeti.ClassicalSymbol.exists_isSmoothing_sharp_sub`) gives
classical symbols `c'ᵢ` of order `a - 2`, vanishing outside the support of `ψᵢ`, with principal
symbol `σ(p'ᵢ)⁻¹ σ(cᵢ)`, such that `p'ᵢ # c'ᵢ - cᵢ` is smoothing. Since
`P ∘ ∑ᵢ θᵢ Op(c'ᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # c'ᵢ) φᵢ`
(`TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization`), the
operator `T = ∑ᵢ θᵢ Op(c'ᵢ) φᵢ` satisfies `A T = A^{-σ} + R` with `R` mapping `L²(M, μ)` into every
`H^{2 s}(M)`. Applying the Green operator `A^{-1}`, which gains two orders, gives
`A^{-(σ + 1)} = T - A^{-1} R`, again of the same form
(`TauCeti.exists_negPow_add_one_chartSobolevRealization_eq_chartSobolevQuantization_sub`).

**The powers `1 < σ < 2`.** Starting from Balakrishnan's description of `A^{-(σ - 1)}`, the step
shows that `A^{-σ}` is the chart quantization of classical symbols of order `-2 σ` with principal
symbols `ψᵢ q ^ (-σ)`, `q` being the principal symbol of `D` read in the chart, modulo an operator
mapping `L²(M, μ)` into every `H^{2 s}(M)`. The division enlarges the supports of the symbols, so
this uses two cutoffs: the symbols of `A^{-(σ - 1)}` live in the support of `ψᵢ`, and those of
`A^{-σ}` in the support of a cutoff `χᵢ` equal to `1` there.

## Main results

* `TauCeti.exists_negPow_add_one_chartSobolevRealization_eq_chartSobolevQuantization_sub`: if
  `A^{-σ}` is a chart quantization of classical symbols modulo operators gaining every order, so is
  `A^{-(σ + 1)}`, with the principal symbols divided by those of `P`.
* `exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub_of_one_lt`
  (in the namespace `TauCeti`): for `1 < σ < 2`, the negative power `A^{-σ}` of an operator of
  Laplace type is a chart quantization of classical symbols of order `-2 σ` with principal symbols
  `ψᵢ q ^ (-σ)`.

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

variable {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

/-- **`P` after a chart quantization, read in `L²`.** Let `c'ᵢ` be symbols of order `a - 2`,
vanishing outside the supports of the `ψᵢ`, whose compositions with the symbols `p'ᵢ` of `P` in the
charts are `cᵢ + dᵢ`, for symbols `cᵢ` of order `a` and `dᵢ` of order `a - 2 s`. Then for
`x ∈ H⁰(M)`, the image in `L²(M, μ)` of `∑ᵢ θᵢ Op(c'ᵢ) φᵢ x ∈ H^{2 - a}(M)` lies in the domain of
the realization `A` of `P`, and `A` sends it to the image of
`∑ᵢ θᵢ Op(cᵢ) φᵢ x + ∑ᵢ θᵢ Op(dᵢ) φᵢ x`. -/
private theorem chartSobolevRealization_chartSobolevQuantization_eq_add
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {a : ℝ} (ha : a ≤ 0) {s : ℝ≥0} {c' : ι → Symbol n ℂ ℂ (a - 2)}
    (hc' : ∀ i, (c' i).HasCompactSpatialSupport)
    (hc'ψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c' i).coefficient (x, ξ) = 0)
    {c : ι → Symbol n ℂ ℂ a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    {d : ι → Symbol n ℂ ℂ (a - s * 2)} (hd : ∀ i, (d i).HasCompactSpatialSupport)
    (hcd : ∀ i p, ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).toSymbol.sharp (c' i) (hc' i)).coefficient p =
        (c i).coefficient p + (d i).coefficient p)
    (x : chartSobolevSpace he φ 0) :
    ∃ hx : chartSobolevToLp μ he φ hμ hφ (by linarith)
        (chartSobolevQuantization he φ θ φ c' hc' 0 x) ∈
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2) ⟨_, hx⟩ =
        chartSobolevToLp μ he φ hμ hφ (by linarith) (chartSobolevQuantization he φ θ φ c hc 0 x) +
        chartSobolevToLp μ he φ hμ hφ (by linarith [s.coe_nonneg])
          (chartSobolevQuantization he φ θ φ d hd 0 x) := by
  have h2 : (2 : ℝ) ≤ 0 - (a - 2) := by linarith
  -- The element of `H²(M)` whose image is the one of `∑ᵢ θᵢ Op(c'ᵢ) φᵢ x`.
  set y := chartSobolevInclusion he φ h2 (chartSobolevQuantization he φ θ φ c' hc' 0 x)
  have hy : chartSobolevToLp μ he φ hμ hφ zero_le_two y =
      chartSobolevToLp μ he φ hμ hφ (by linarith) (chartSobolevQuantization he φ θ φ c' hc' 0 x) :=
    chartSobolevToLp_chartSobolevInclusion _ _ _ _ _ _ _
  refine ⟨hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ he φ hφ _ _ y, ?_⟩
  rw [chartSobolevRealization_apply hμ he φ hφ _ _ hy]
  -- `P ∑ᵢ θᵢ Op(c'ᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # c'ᵢ) φᵢ`, and `p'ᵢ # c'ᵢ = cᵢ + dᵢ`.
  have hP := DFunLike.congr_fun
    (chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization he hb' hk'
      hφ hθψ heq hc' hc'ψ (r := 0) (t := 0) h2 (by norm_num)) x
  simp only [ContinuousLinearMap.comp_apply] at hP
  have hca : a ≤ ((2 : ℕ) : ℝ) + (a - 2) := by push_cast; linarith
  have hda : a - s * 2 ≤ ((2 : ℕ) : ℝ) + (a - 2) := by push_cast; linarith [s.coe_nonneg]
  have hsum : (fun i ↦ (ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).toSymbol.sharp (c' i) (hc' i) - Symbol.inclusion hda (d i)) =
        fun i ↦ Symbol.inclusion hca (c i) :=
    funext fun i ↦ Symbol.ext (funext fun p ↦ by
      simp [Symbol.coefficient_inclusion, hcd i p])
  have hT (i : ι) := ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp
    (v := v' i) (hb' i) (hk' i) (hc' i) (ψ i).hasCompactSupport.isCompact (hc'ψ i)
  have hQ := chartSobolevQuantization_sub he φ θ φ _ _ hT (fun i ↦ (hd i).inclusion hda)
    (fun i ↦ (hT i).sub ((hd i).inclusion hda)) 0
  simp only [hsum] at hQ
  rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hca _ hc,
    ← chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hda _ hd,
    eq_sub_iff_add_eq] at hQ
  rw [hP, ← hQ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [← chartSobolevToLp_apply he φ hμ hφ, ← chartSobolevToLp_apply he φ hμ hφ,
    chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_chartSobolevInclusion]

/-- **The symbols in one chart.** Let `p'` be the classical symbol of a differential operator of
order at most `2` on `ℝⁿ` with elliptic principal symbol, `c` a classical symbol of order `a`
vanishing at the positions outside a closed set `K`, and `ψ` a compactly supported smooth function
with `ψ = 1` on `K`. Then there is a classical symbol `c'` of order `a - 2`, vanishing outside the
support of `ψ`, with principal symbol `σ(p')⁻¹ ∘ σ(c)`, such that for every order `μ` the
composition `p' # c'` is `c` plus a symbol of order `μ` with compact spatial support. -/
private theorem exists_classicalSymbol_coefficient_sharp_eq_add {κ : Type*} {k' : κ → ℕ}
    {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
    {b' : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
    (hk' : ∀ α ∈ s', k' α ≤ 2)
    (hell : (ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').principal.IsElliptic)
    {K : Set (CoordinateSpace n)} (hK : IsClosed K) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hKψ : ∀ x ∈ K, ψ x = 1) {a : ℝ}
    (c : ClassicalSymbol n ℂ ℂ a) (hcK : ∀ x ∉ K, ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) :
    ∃ (c' : ClassicalSymbol n ℂ ℂ (a - 2)) (hc' : c'.toSymbol.HasCompactSpatialSupport),
      (∀ x ∉ tsupport ψ, ∀ ξ, c'.toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ x ξ, c'.principal.coefficient (x, ξ) =
        ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').principal.coefficient
          (x, ξ)).inverse ∘L c.principal.coefficient (x, ξ)) ∧
      ∀ μ : ℝ, ∃ (d : Symbol n ℂ ℂ μ) (_ : d.HasCompactSpatialSupport), ∀ p,
        ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').toSymbol.sharp c'.toSymbol
          hc').coefficient p = c.toSymbol.coefficient p + d.coefficient p := by
  have htsupp : tsupport (Complex.ofRealCLM ∘ ψ) = tsupport ψ := by
    simp only [tsupport]
    congr 1
    ext x
    simp [Function.mem_support]
  obtain ⟨b, hb, hbψ, hbprin, hbsm⟩ :=
    (ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').exists_isSmoothing_sharp_sub hell c
      hK hcK (Complex.ofRealCLM.contDiff.comp hψ) (hψc.comp_left Complex.ofReal_zero)
      fun x hx ↦ by simp [hKψ x hx]
  rw [htsupp] at hbψ
  -- Transport `b` from the order `a - ↑(2 : ℕ)` to the order `a - 2`.
  have hord : a - ((2 : ℕ) : ℝ) = a - 2 - ((0 : ℕ) : ℝ) := by push_cast; ring
  have hc'b (p : CoordinateSpace n × CoordinateSpace n) :
      (ClassicalSymbol.inclusion 0 hord b).toSymbol.coefficient p = b.toSymbol.coefficient p := by
    simp [ClassicalSymbol.toSymbol_inclusion]
  have hc'ψ : ∀ x ∉ tsupport ψ, ∀ ξ,
      (ClassicalSymbol.inclusion 0 hord b).toSymbol.coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ by rw [hc'b, hbψ x hx ξ]
  have hc' := Symbol.hasCompactSpatialSupport_iff.2 ⟨_, hψc.isCompact, hc'ψ⟩
  refine ⟨_, hc', hc'ψ, fun x ξ ↦ ?_, fun μ ↦ ?_⟩
  · have hbx := hbprin x ξ
    simp only [ClassicalSymbol.coefficient_principal] at hbx ⊢
    simpa only [ClassicalSymbol.term_inclusion_zero, HomogeneousSymbol.coefficient_castDegree]
      using hbx
  -- The smoothing symbol `p' # c' - c`, as a symbol of order `μ`, vanishes outside `tsupport ψ`.
  obtain ⟨d, hd⟩ := Symbol.isSmoothing_iff.1 hbsm μ
  have hdψ : ∀ x ∉ tsupport ψ, ∀ ξ, d.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    have hxK : x ∉ K := fun hxK ↦ hx (subset_tsupport _ (by simp [hKψ x hxK]))
    rw [hd]
    simp only [Symbol.coefficient_sub, ClassicalSymbol.toSymbol_sharp, Pi.sub_apply,
      Symbol.coefficient_inclusion, hcK x hxK ξ, sub_zero]
    exact ClassicalSymbol.coefficient_ofDifferentialSymbol_sharp_eq_zero_of_notMem hb' hk' hb
      (isClosed_tsupport _) hbψ hx ξ
  refine ⟨d, Symbol.hasCompactSpatialSupport_iff.2 ⟨_, hψc.isCompact, hdψ⟩, fun ⟨x, ξ⟩ ↦ ?_⟩
  have hbd := congrFun hd (x, ξ)
  simp only [Symbol.coefficient_sub, ClassicalSymbol.toSymbol_sharp, Pi.sub_apply,
    Symbol.coefficient_inclusion] at hbd
  rw [hbd, add_sub_cancel]
  simp only [Symbol.coefficient_sharp, hc'b]

/-- **From `A^{-σ}` to `A^{-(σ + 1)}`.** Let `D`, `P`, the charts `eᵢ` and the cutoffs `φᵢ`, `θᵢ`
be as in
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
let the realization `A` of `P` in `L²(M, μ)` with domain `H²(M)` be self-adjoint, strictly positive
and with compact resolvent, and let `p'ᵢ` be classical symbols of differential operators of order
at most `2` on `ℝⁿ` with elliptic principal symbols, equal near the supports of cutoffs `ψᵢ` to the
symbols of `D` read in the charts, where `θᵢ = 1`. Suppose that

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`

for classical symbols `cᵢ` of order `a ≤ 0` vanishing at the positions outside closed sets `Kᵢ`
on which `ψᵢ = 1`, with an operator `S : L²(M, μ) → H^{2 s}(M)` for each `s ≥ 0`. Then there are
classical symbols `c'ᵢ` of order `a - 2`, vanishing outside the supports of the `ψᵢ`, with principal
symbols `σ(p'ᵢ)⁻¹ ∘ σ(cᵢ)`, such that for each `s ≥ 0`

`A^{-(σ + 1)} = ∑ᵢ θᵢ Op(c'ᵢ) φᵢ - S'`

with an operator `S' : L²(M, μ) → H^{2 s}(M)`. -/
theorem exists_negPow_add_one_chartSobolevRealization_eq_chartSobolevQuantization_sub
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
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
    (hell : ∀ i, (ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).principal.IsElliptic)
    {K : ι → Set (CoordinateSpace n)} (hK : ∀ i, IsClosed (K i))
    (hKψ : ∀ i, ∀ x ∈ K i, ψ i x = 1) {a : ℝ} (ha : a ≤ 0) {c : ι → ClassicalSymbol n ℂ ℂ a}
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport)
    (hcK : ∀ i, ∀ x ∉ K i, ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) {σ : ℝ≥0}
    (hS : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ =
        chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L
          chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
          chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S) :
    ∃ (c' : ι → ClassicalSymbol n ℂ ℂ (a - 2))
      (hc' : ∀ i, (c' i).toSymbol.HasCompactSpatialSupport),
      (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c' i).toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ i x ξ, (c' i).principal.coefficient (x, ξ) =
        ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
          (hk' i)).principal.coefficient (x, ξ)).inverse ∘L (c i).principal.coefficient (x, ξ)) ∧
      ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
        (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
            (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (σ + 1) =
          chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L
            chartSobolevQuantization he φ θ φ (fun i ↦ (c' i).toSymbol) hc' 0 ∘L
              ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
            chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S := by
  set A := chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)
  have hPe : IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap D.val) := by
    have h2 := fun x ↦
      (isClassicalEllipticAt_complexifyLinearMap_iff D.property x).2 fun ξ hξ ↦ (hD x ξ hξ).ne
    rw [Nat.cast_ofNat] at h2
    exact isClassicalElliptic_iff.2 h2
  -- In each chart, divide `cᵢ` by `p'ᵢ` within the support of `ψᵢ`.
  choose c' hc' hc'ψ hprin hsharp using fun i ↦ exists_classicalSymbol_coefficient_sharp_eq_add
    (hb' i) (hk' i) (hell i) (hK i) (ψ i).contDiff (ψ i).hasCompactSupport (hKψ i) (c i) (hcK i)
  refine ⟨c', hc', hc'ψ, hprin, fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS s
  -- The smoothing symbols `dᵢ = p'ᵢ # c'ᵢ - cᵢ`, as symbols of order `a - 2 s`.
  choose d hdc hcd using fun i ↦ hsharp i (a - s * 2)
  -- `A^{-1}` gains two orders.
  obtain ⟨E, hE⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp hA h hpos hker 1 s
  have hs1 : (s : ℝ) * 2 ≤ ((1 + s : ℝ≥0) : ℝ) * 2 := by push_cast; linarith
  have hsd : (s : ℝ) * 2 ≤ 0 - (a - s * 2) := by linarith
  refine ⟨chartSobolevInclusion he φ hs1 ∘L (E : _ →L[ℂ] _) ∘L
    (S + chartSobolevInclusion he φ hsd ∘L chartSobolevQuantization he φ θ φ d hdc 0 ∘L
      ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _)), ?_⟩
  refine ContinuousLinearMap.ext fun f ↦ ?_
  obtain ⟨hx, hAx⟩ := chartSobolevRealization_chartSobolevQuantization_eq_add hμ he hφ hθψ hb' hk'
    heq ha hc' hc'ψ hc hdc hcd ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm f)
  -- `T f = A^{-1} (A T f) = A^{-1} (A^{-σ} f + S f + R f)`.
  have hT := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker ⟨_, hx⟩
  rw [hAx] at hT
  dsimp only at hT
  have hσ := DFunLike.congr_fun hS f
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hσ
  rw [eq_sub_iff_add_eq] at hσ
  rw [add_comm σ 1, LinearPMap.negPow_add hpos, LinearPMap.negPow_one hpos]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    mul_apply_eq_comp, add_apply, map_add, chartSobolevToLp_chartSobolevInclusion, hE]
  rw [← hT, ← hσ, map_add, map_add, LinearPMap.negPow_one hpos]
  abel

/-- The principal symbols of two differential symbols of order at most `2` that agree at the
position `x` agree there; in particular so do their summands of order `2`, when these are real
multiples `q (x, ξ)`, `q' (x, ξ)` of the identity. -/
private theorem eq_of_differentialSymbol_eq {κ κ' : Type*} {k : κ → ℕ} {s : Finset κ}
    {v : ∀ α, Fin (k α) → CoordinateSpace n} {b : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hb : ∀ α ∈ s, ContDiff ℝ ∞ (b α)) (hk : ∀ α ∈ s, k α ≤ 2) {k' : κ' → ℕ} {s' : Finset κ'}
    {v' : ∀ α, Fin (k' α) → CoordinateSpace n} {b' : κ' → CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α)) (hk' : ∀ α ∈ s', k' α ≤ 2)
    {q q' : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ x ξ, differentialSymbol {α ∈ s | k α = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hq' : ∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
      (q' (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    {x : CoordinateSpace n} (h : ∀ η, differentialSymbol s v b (x, η) =
      differentialSymbol s' v' b' (x, η)) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    q (x, ξ) = q' (x, ξ) := by
  have hp := ClassicalSymbol.coefficient_principal_eq_of_forall_coefficient_eq_add
    (a := ClassicalSymbol.ofDifferentialSymbol 2 s v b hb hk)
    (b := ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk')
    (t := (0 : Symbol n ℂ ℂ (2 - 1))) (by norm_num) (x := x)
    (fun η ↦ by simp [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol, h η]) ξ
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ,
    ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ, hq, hq'] at hp
  simpa using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hp

/-- Dividing the scalar symbol `ψ q ^ (-τ)` by `q > 0` gives `ψ q ^ (-(τ + 1))`. -/
private theorem inverse_smul_id_comp_smul_id {q : ℝ} (hq : 0 < q) (ψ τ : ℝ) :
    ((q : ℂ) • ContinuousLinearMap.id ℂ ℂ).inverse ∘L
        ((ψ * q ^ (-τ)) • ContinuousLinearMap.id ℂ ℂ) =
      (ψ * q ^ (-(τ + 1))) • ContinuousLinearMap.id ℂ ℂ := by
  rw [ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id, neg_add,
    Real.rpow_add hq, Real.rpow_neg_one]
  ext
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.id_comp, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

/-- Transporting classical symbols to an equal order does not change their chart quantization
read in `L²`. -/
private theorem chartSobolevToLp_comp_chartSobolevQuantization_inclusion {a a' : ℝ}
    (ha' : a' ≤ 0) (hk : a = a' - ((0 : ℕ) : ℝ)) {c : ι → ClassicalSymbol n ℂ ℂ a}
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport)
    (hc' : ∀ i, (ClassicalSymbol.inclusion 0 hk (c i)).toSymbol.HasCompactSpatialSupport) :
    chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ φ
        (fun i ↦ (ClassicalSymbol.inclusion 0 hk (c i)).toSymbol) hc' 0 ∘L
          ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) =
      chartSobolevToLp μ he φ hμ hφ (by rw [hk]; push_cast; linarith) ∘L
        chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
          ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) := by
  have hle : a ≤ a' := by rw [hk]; simp
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have key := DFunLike.congr_fun (chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ
    hle (fun i ↦ (c i).toSymbol) hc (fun i ↦ (hc i).inclusion _) 0)
    ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm f)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ClassicalSymbol.toSymbol_inclusion] at key ⊢
  rw [← chartSobolevToLp_chartSobolevInclusion (h := sub_le_sub_left hle 0), key]

/-- **The principal symbol in one chart.** Let `p'` be the classical symbol of a differential
operator of order at most `2` whose summands of order `2` make up `q • id` with `q > 0` off the zero
frequency, and `q₀` the corresponding function for a second such symbol that agrees with `p'` at
the positions of the support of `ψ`. Then dividing `ψ q₀ ^ (-τ)` by the principal symbol of `p'`
gives `ψ q ^ (-(τ + 1))`. -/
private theorem coefficient_principal_inverse_comp_smul_id {κ κ' : Type*} {k : κ → ℕ}
    {s : Finset κ} {v : ∀ α, Fin (k α) → CoordinateSpace n}
    {b : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ α ∈ s, ContDiff ℝ ∞ (b α))
    (hk : ∀ α ∈ s, k α ≤ 2) {k' : κ' → ℕ} {s' : Finset κ'}
    {v' : ∀ α, Fin (k' α) → CoordinateSpace n} {b' : κ' → CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α)) (hk' : ∀ α ∈ s', k' α ≤ 2)
    {q₀ q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq₀ : ∀ x ξ, differentialSymbol {α ∈ s | k α = 2} v b (x, ξ) =
      (q₀ (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (hq : ∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) (hq0 : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    {ψ : CoordinateSpace n → ℝ} (heq : ∀ x ∈ tsupport ψ, ∀ η,
      differentialSymbol s v b (x, η) = differentialSymbol s' v' b' (x, η)) (τ : ℝ)
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').principal.coefficient
        (x, ξ)).inverse ∘L ((ψ x * q₀ (x, ξ) ^ (-τ)) • ContinuousLinearMap.id ℂ ℂ) =
      (ψ x * q (x, ξ) ^ (-(τ + 1))) • ContinuousLinearMap.id ℂ ℂ := by
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ, hq]
  by_cases hx : x ∈ tsupport ψ
  · rw [eq_of_differentialSymbol_eq hb hk hb' hk' hq₀ hq (heq x hx) hξ,
      inverse_smul_id_comp_smul_id (hq0 x ξ hξ)]
  · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    ext
    simp [hψx]

/-- The classical symbol of a differential operator of order at most `2` whose summands of order
`2` make up `q • id`, with `q (x, ξ) ≥ μ' ‖ξ‖²` for some `μ' > 0`, is elliptic. -/
private theorem isElliptic_principal_ofDifferentialSymbol {κ : Type*} {k : κ → ℕ}
    {s : Finset κ} {v : ∀ α, Fin (k α) → CoordinateSpace n}
    {b : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ α ∈ s, ContDiff ℝ ∞ (b α))
    (hk : ∀ α ∈ s, k α ≤ 2) {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ x ξ, differentialSymbol {α ∈ s | k α = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) (hq0 : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ)) :
    (ClassicalSymbol.ofDifferentialSymbol 2 s v b hb hk).principal.IsElliptic :=
  ClassicalSymbol.isElliptic_def.1
    ((ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff _ _ _ _ _ _).2 fun x ξ hξ ↦ by
      rw [hq x ξ, ContinuousLinearMap.isInvertible_smul_id_iff]
      exact Complex.ofReal_ne_zero.2 (hq0 x ξ hξ).ne')

/-- **The negative powers `1 < σ < 2` of an operator of Laplace type are chart quantizations of
classical symbols.** Let `D`, `P`, the charts `eᵢ` and the cutoffs `φᵢ`, `ψᵢ`, `θᵢ` be as in
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
and let `χᵢ` be cutoffs with `χᵢ = 1` on the support of `ψᵢ` and `θᵢ = 1` on the support of `χᵢ`.
Suppose that the realization `A` of `P` in `L²(M, μ)` with domain `H²(M)` is self-adjoint, strictly
positive and has compact resolvent, and let `1 < σ < 2`. Then, with `q i` the principal symbol of
`D` read in the chart `eᵢ`, there are classical symbols `cᵢ` of order `-2 σ`, vanishing at the
positions outside the support of `χᵢ`, with principal symbol `ψᵢ(x) q i (x, ξ) ^ (-σ)` at
frequencies `‖ξ‖ > 2`, such that for every `s ≥ 0` there is a bounded operator
`S : L²(M, μ) → H^{2 s}(M)` with

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`,

the chart quantization `H⁰(M) → H^{2 σ}(M)` of the `cᵢ` read in `L²(M, μ)`. The symbols `cᵢ` do not
depend on `s`, so `A^{-σ} - ∑ᵢ θᵢ Op(cᵢ) φᵢ` maps `L²(M, μ)` into every `H^{2 s}(M)`. -/
theorem
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub_of_one_lt
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    {χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hψχ : ∀ i, ∀ x ∈ tsupport (ψ i), χ i x = 1) (hθχ : ∀ i, ∀ x ∈ tsupport (χ i), θ i x = 1)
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
    {σ : ℝ≥0} (hσ : 1 < σ) (hσ2 : σ < 2) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (χ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (c : ι → ClassicalSymbol n ℂ ℂ (-2 - 2 * σ + 2))
        (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (χ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) ∧
        (∀ i x ξ, 2 < ‖ξ‖ → (c i).principal.coefficient (x, ξ) =
          (ψ i x * q i (x, ξ) ^ (-(σ : ℝ))) • ContinuousLinearMap.id ℂ ℂ) ∧
        ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ =
            chartSobolevToLp μ he φ hμ hφ (by linarith [σ.coe_nonneg]) ∘L
              chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
                ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
              chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S := by
  -- Write `σ = τ + 1` with `0 < τ < 1`.
  set τ : ℝ≥0 := σ - 1
  have hστ : σ = τ + 1 := (tsub_add_cancel_of_le hσ.le).symm
  have hτ : (τ : ℝ) = σ - 1 := by rw [NNReal.coe_sub hσ.le, NNReal.coe_one]
  have hτ0 : 0 < τ := tsub_pos_of_lt hσ
  have hτ1 : τ < 1 := by
    rw [← NNReal.coe_lt_coe, hτ, NNReal.coe_one]; linarith [show (σ : ℝ) < 2 by exact_mod_cast hσ2]
  have hsuppψχ (i : ι) : tsupport (ψ i) ⊆ tsupport (χ i) := fun x hx ↦
    subset_tsupport _ (by simp [hψχ i x hx])
  -- The symbols of `D` near the supports of the `χᵢ`.
  have hφχ (i : ι) : ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), χ i x = 1 := (hφψ i).mono fun x hx ↦
    hψχ i x (subset_tsupport _ (by simp [hx]))
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, -⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hφχ hθχ hA h hpos hker hτ0 hτ1
  -- Balakrishnan's description of `A^{-τ}`, with symbols in the supports of the `ψᵢ`.
  obtain ⟨-, -, k₀, s₀, v₀, b₀, hb₀, hk₀, q₀, -, hpq₀, heq₀, c₀, hc₀, hc₀ψ, hprin₀, hS₀⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hφψ (fun i x hx ↦ hθχ i x (hsuppψχ i hx)) hA h hpos hker hτ0 hτ1
  have hq0 (i : ι) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  obtain ⟨c', hc', hc'χ, hprin', hS'⟩ :=
    exists_negPow_add_one_chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hD hθχ
      hA h hpos hker hb' hk' heq
      (fun i ↦ isElliptic_principal_ofDifferentialSymbol (hb' i) (hk' i) (hpq i) (hq0 i))
      (fun i ↦ isClosed_tsupport (ψ i)) hψχ
      (by linarith [τ.coe_nonneg]) hc₀ hc₀ψ hS₀
  have hord : -2 - 2 * τ + 2 - 2 = -2 - 2 * σ + 2 - ((0 : ℕ) : ℝ) := by rw [hτ]; push_cast; ring
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq,
    fun i ↦ ClassicalSymbol.inclusion 0 hord (c' i),
    fun i ↦ by simpa only [ClassicalSymbol.toSymbol_inclusion] using (hc' i).inclusion _,
    fun i x hx ξ ↦ by simpa [Symbol.coefficient_inclusion] using hc'χ i x hx ξ,
    fun i x ξ hξ ↦ ?_, fun s ↦ ?_⟩
  · -- Near the support of `ψᵢ` the two descriptions of the symbol of `D` agree.
    simp only [ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal, hprin', hprin₀ i x ξ hξ, hστ, NNReal.coe_add,
      NNReal.coe_one, coefficient_principal_inverse_comp_smul_id (hb₀ i) (hk₀ i) (hb' i) (hk' i)
        (hpq₀ i) (hpq i) (hq0 i) (fun x hx η ↦ ((heq₀ i).self_of_nhdsSet x hx η).trans
          ((heq i).self_of_nhdsSet x (hsuppψχ i hx) η).symm) _
        (norm_pos_iff.1 (two_pos.trans hξ))]
  obtain ⟨S, hS⟩ := hS' s
  refine ⟨S, ?_⟩
  have h0 : -2 - 2 * (σ : ℝ) + 2 ≤ 0 := by linarith [σ.coe_nonneg]
  rw [show (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ = (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (τ + 1)
      from congrArg _ hστ, hS]
  beta_reduce
  rw [chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ h0]

end TauCeti
