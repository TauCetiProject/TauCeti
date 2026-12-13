/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# The full symbol of a composition in a chart

Let `M` be a manifold modelled on `ℝⁿ` and `e` a chart of its maximal atlas. A classical symbol `a`
is a full symbol of an operator `P` in `e` (`TauCeti.HasChartFullSymbol`) when every compression
`φ P ψ` by cutoffs in the chart agrees with the chart quantization `φ Op_e(a) ψ` modulo order
`-∞`. This file shows that if `a` and `b` are full symbols in `e` of classical pseudodifferential
operators `P` and `Q`, then every classical symbol `c ∼ ∑ₖ sharpTerm a b k`, an asymptotic sum of
the terms of the composition expansion of `a` and `b`, is a full symbol of `P ∘ Q` in `e`
(`TauCeti.HasChartFullSymbol.comp`). Since asymptotic sums are unique modulo smoothing symbols,
taking full symbols in a chart turns the composition of operators into the composition `#` of
symbols, modulo order `-∞` on both sides. Unlike
`TauCeti.classicalPrincipalSymbol_comp`, which only gives the product `σ(P) σ(Q)` of the leading
terms, this keeps all the lower order terms of the composition.

Applied to the two bracketings of a composition `P ∘ Q ∘ R` of three operators, this shows that the
composition of full symbols is associative modulo order `-∞`: the two bracketings
`(a # b) # c` and `a # (b # c)` of their full symbols are full symbols of the same operator, so they
are compatible (`TauCeti.HasChartFullSymbol.isChartSymbolCompatible_sharpTerm_assoc`).

## Proof outline

Fix cutoffs `φ`, `ψ` in the chart target, a cutoff `χ` equal to `1` near the support of `φ` and a
cutoff `χ₂` equal to `1` on the support of `χ`, all read on `M` through the chart. Since `χ₂ χ = χ`,
`φ P Q ψ = (φ P χ₂) (χ Q ψ) + φ P (1 - χ) Q ψ`, and the second term has order `-∞` by
pseudolocality
(`TauCeti.mulLeft_comp_comp_mulLeft_sub_comp_mem_smoothingPseudodifferentialOperators`). Up to
order `-∞` the factors of the first term are the chart quantizations of `a` by `φ`, `χ₂` and of `b`
by `χ`, `ψ`, whose composition is the chart quantization of `a # (χ b)` by
`φ`, `ψ` (`OpenPartialHomeomorph.chartQuantization_comp_chartQuantization`). For a smooth `θ` equal
to `1` on the support of `φ` and with `χ = 1` near the support of `θ`, the symbol `a # (χ b)` may be
replaced by `(θ a) # (χ b)` where `φ ≠ 0`, and this is `θ c` up to a smoothing symbol
(`TauCeti.Symbol.isSmoothing_smulLeft_sharp_sub_of_isAsymptoticSum`), since `χ b = b` near the
support of `θ`. Chart quantizations of smoothing symbols have order `-∞`
(`OpenPartialHomeomorph.chartQuantization_mem_smoothingPseudodifferentialOperators`).

## Main results

* `OpenPartialHomeomorph.chartQuantization_comp_chartQuantization`: the composition of the chart
  quantizations of `a` by `φ`, `χ₂` and of `b` by `χ`, `ψ` is the chart quantization of `a # (χ b)`
  by `φ`, `ψ`, when `χ₂ = 1` on the support of `χ`.
* `chartQuantization_sharp_smulLeft_sub_mem_smoothingPseudodifferentialOperators`, in the namespace
  `OpenPartialHomeomorph`: for `χ = 1` near the support of `φ` and `c ∼ ∑ₖ sharpTerm a b k`, the
  chart quantizations of `a # (χ b)` and of `c` by `φ`, `ψ` differ by an operator of order `-∞`.
* `TauCeti.HasChartFullSymbol.comp`: the full symbol of a composition in a chart is an asymptotic
  sum of the terms of the composition expansion of the full symbols of the factors.
* `TauCeti.HasChartFullSymbol.isChartSymbolCompatible_sharpTerm_assoc`: **associativity** of the
  composition of full symbols in a chart, modulo order `-∞`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  and Definition 18.1.20.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §2 and §8.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {m m' : ℝ}

include he

/-- **The composition of two chart quantizations.** Let `χ₂` be equal to `1` on the support of
`χ`. The composition of the chart quantization of `a` by `φ` and `χ₂` with that of `b` by `χ` and
`ψ` is the chart quantization by `φ` and `ψ` of the composition symbol `a # (χ b)`, the symbol of
`Op(a) χ Op(b)`. -/
theorem chartQuantization_comp_chartQuantization {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ₂ : ∀ y ∈ tsupport χ, χ₂ y = 1) (a : ClassicalSymbol n ℂ ℂ m')
    (b : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ χ₂ a ∘ₗ e.chartQuantization he χ ψ b =
      e.chartQuantization he φ ψ (a.sharp (ClassicalSymbol.smulLeft
          (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) := by
  ext u p
  by_cases hp : p ∈ e.source
  · -- Read in the chart, the input of `Op(a)` is `χ₂ · χ Op(b) w = χ Op(b) w = Op(χ b) w`, for the
    -- reading `w = ψ · (u ∘ e⁻¹)` of `u`.
    set w := e.cutoffPushforwardSchwartz he ψ u
    have hcs : (Symbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff)
        b.toSymbol).HasCompactSpatialSupport :=
      Symbol.hasCompactSpatialSupport_smulLeft _
        (χ.hasCompactSupport.comp_left Complex.ofReal_zero) _
    have hv (y : CoordinateSpace n) :
        (hcs.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
          ((Symbol.smulLeft _ b.toSymbol).contDiff_quantizeSchwartzValue w) y =
        χ₂ y • e.chartQuantization he χ ψ b u (e.symm y) := by
      rw [HasCompactSupport.toSchwartzMap_toFun, Symbol.quantizeSchwartzValue_smulLeft]
      by_cases hy : y ∈ e.target
      · rw [chartQuantization_apply_of_mem he χ ψ b u (cutoffPushforwardSchwartz_apply he ψ u)
          (e.map_target hy), e.right_inv hy, smul_smul]
        congr 1
        by_cases hχy : χ y = 0
        · simp [hχy]
        · simp [hχ₂ y (subset_tsupport _ hχy)]
      · rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport fun h ↦ hy (χ.tsupport_subset h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hy (χ₂.tsupport_subset h)]
        simp
    rw [LinearMap.comp_apply, chartQuantization_apply_of_mem he φ χ₂ a _ hv hp,
      chartQuantization_apply_of_mem he φ ψ _ u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      ClassicalSymbol.toSymbol_sharp, Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
    simp only [ClassicalSymbol.toSymbol_smulLeft, w]
  · rw [LinearMap.comp_apply, chartQuantization_apply_of_notMem he φ χ₂ a _ hp,
      chartQuantization_apply_of_notMem he φ ψ _ u hp]

/-- **Localized chart quantizations of a composition symbol.** Let `χ` be equal to `1` near the
support of `φ`, and let `c ∼ ∑ₖ sharpTerm a b k` be a classical symbol with the composition
expansion of `a` and `b`. Then the chart quantizations of `a # (χ b)` and of `c` by `φ` and `ψ`
differ by an operator of order `-∞`: where `φ ≠ 0`, the factor `χ` is invisible to the terms of the
expansion. -/
theorem chartQuantization_sharp_smulLeft_sub_mem_smoothingPseudodifferentialOperators
    {φ ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1)
    (a : ClassicalSymbol n ℂ ℂ m') (b : ClassicalSymbol n ℂ ℂ m)
    {c : ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) c.toSymbol) (a.toSymbol.sharpTerm b.toSymbol)) :
    e.chartQuantization he φ ψ (a.sharp (ClassicalSymbol.smulLeft
        (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) -
        e.chartQuantization he φ ψ c ∈
      smoothingPseudodifferentialOperators := by
  -- A smooth `θ` equal to `1` near the support of `φ`, with `χ = 1` near the support of `θ`.
  obtain ⟨N, hN, hφN, hNχ⟩ := mem_nhdsSet_iff_exists.1 hχφ
  obtain ⟨θ, hθ, -, hθφ, -, hθN⟩ :=
    IsCompact.exists_contDiff_cutoff_eventuallyEq_one φ.hasCompactSupport.isCompact hN hφN
  have hθc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hχc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ⇑χ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hcs := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hχc b
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
  set d := a.sharp (ClassicalSymbol.smulLeft hχc b) hcs
  -- Since `θ = 1` on the support of `φ`, the difference is the chart quantization of `θ (d - c)`.
  rw [show e.chartQuantization he φ ψ d - e.chartQuantization he φ ψ c =
      e.chartQuantization he φ ψ (ClassicalSymbol.smulLeft hθc (d - c)) by
    rw [e.chartQuantization_smulLeft he φ ψ hθc fun y hy ↦ by simp [(hθφ y hy).self_of_nhds],
      e.chartQuantization_eq_add he φ ψ (b := c) (c := d - c)
        (by rw [ClassicalSymbol.toSymbol_sub, Symbol.coefficient_sub, add_sub_cancel]),
      add_sub_cancel_left]]
  refine e.chartQuantization_mem_smoothingPseudodifferentialOperators he φ ψ ?_
  -- `θ (a # (χ b) - c)` is a smoothing symbol, since `χ = 1` near the support of `θ`.
  have hχθ : ∀ᶠ y in 𝓝ˢ (tsupport (Complex.ofRealCLM ∘ θ)), (Complex.ofRealCLM ∘ χ) y = 1 :=
    mem_nhdsSet_iff_exists.2 ⟨N, hN, (tsupport_comp_subset Complex.ofReal_zero _).trans hθN,
      fun y hy ↦ by simp [hNχ hy]⟩
  rw [ClassicalSymbol.toSymbol_smulLeft, ClassicalSymbol.toSymbol_sub,
    ClassicalSymbol.toSymbol_sharp]
  exact Symbol.isSmoothing_smulLeft_sharp_sub_of_isAsymptoticSum hc hθc hχθ hcs fun x ξ ↦ by
    rw [ClassicalSymbol.toSymbol_smulLeft, Symbol.coefficient_smulLeft]

end OpenPartialHomeomorph

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m m' μ μ' : ℝ}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}

/-- **The full symbol of a composition.** Let `P` and `Q` be classical pseudodifferential
operators with full symbols `a` and `b` in the chart `e`. Then every classical symbol `c` with
`c ∼ ∑ₖ sharpTerm a b k`, an asymptotic sum of the terms
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of the composition expansion of `a` and `b`, is a full
symbol of `P ∘ Q` in `e`. -/
theorem HasChartFullSymbol.comp (hP : P ∈ classicalPseudodifferentialOperators μ')
    (hQ : Q ∈ classicalPseudodifferentialOperators μ) {a : ClassicalSymbol n ℂ ℂ m'}
    {b : ClassicalSymbol n ℂ ℂ m} {c : ClassicalSymbol n ℂ ℂ (m' + m)}
    (ha : HasChartFullSymbol P he a) (hb : HasChartFullSymbol Q he b)
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) c.toSymbol) (a.toSymbol.sharpTerm b.toSymbol)) :
    HasChartFullSymbol (P ∘ₗ Q) he c := by
  refine (hasChartFullSymbol_iff he c).2 fun φ ψ ↦ ?_
  -- Cutoffs `χ` equal to `1` near the support of `φ` and `χ₂` equal to `1` on the support of `χ`.
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨χ₂, hχ₂, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) χ.hasCompactSupport.isCompact χ.tsupport_subset
  have hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1 := fun y hy ↦ hχ₂.self_of_nhdsSet y hy
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set A := e.chartQuantization he φ χ₂ a
  set B := e.chartQuantization he χ ψ b
  -- Up to order `-∞`, `φ P Q ψ` is `(φ P χ₂) (χ Q ψ)`, whose factors are `A` and `B` up to order
  -- `-∞`, and `A B` is the chart quantization of `a # (χ b)`.
  have hXQΨ := mulLeft_comp_mem_classicalPseudodifferentialOperators
    (comp_mulLeft_mem_classicalPseudodifferentialOperators hQ Ψ) (e.complexCutoffPullback he χ 1)
  have key : LinearMap.mulLeft ℂ Φ ∘ₗ (P ∘ₗ Q) ∘ₗ LinearMap.mulLeft ℂ Ψ -
        e.chartQuantization he φ ψ c =
      (LinearMap.mulLeft ℂ Φ ∘ₗ (P ∘ₗ Q) ∘ₗ LinearMap.mulLeft ℂ Ψ -
          (LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ₂ 1)) ∘ₗ
            (LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1) ∘ₗ Q ∘ₗ
              LinearMap.mulLeft ℂ Ψ)) +
        (LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ₂ 1) -
          A) ∘ₗ (LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1) ∘ₗ Q ∘ₗ
            LinearMap.mulLeft ℂ Ψ) +
        A ∘ₗ (LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1) ∘ₗ Q ∘ₗ
          LinearMap.mulLeft ℂ Ψ - B) +
        (A ∘ₗ B - e.chartQuantization he φ ψ c) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub]
    abel
  rw [key, e.chartQuantization_comp_chartQuantization he hχ₂χ a b]
  exact add_mem (add_mem (add_mem
    (mulLeft_comp_comp_mulLeft_sub_comp_mem_smoothingPseudodifferentialOperators hP hQ hχ hχ₂χ)
    (comp_mem_smoothingPseudodifferentialOperators_of_left
      ((hasChartFullSymbol_iff he a).1 ha φ χ₂) hXQΨ))
    (comp_mem_smoothingPseudodifferentialOperators_of_right
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ χ₂ a)
      ((hasChartFullSymbol_iff he b).1 hb χ ψ)))
    (e.chartQuantization_sharp_smulLeft_sub_mem_smoothingPseudodifferentialOperators he hχ a b hc)

/-- **Associativity of the composition of full symbols.** Let `P`, `Q` and `R` be classical
pseudodifferential operators with full symbols `a`, `b` and `c` in the chart `e`, and let
`d ∼ ∑ₖ sharpTerm a b k` and `d' ∼ ∑ₖ sharpTerm b c k` be asymptotic sums of the composition
expansions of `a` with `b` and of `b` with `c`. Then every asymptotic sum `f ∼ ∑ₖ sharpTerm d c k`,
a bracketing `(a # b) # c`, is compatible in `e` with every asymptotic sum
`f' ∼ ∑ₖ sharpTerm a d' k`, a bracketing `a # (b # c)`: their chart quantizations agree modulo order
`-∞`. Both are full symbols of `P ∘ Q ∘ R`. -/
theorem HasChartFullSymbol.isChartSymbolCompatible_sharpTerm_assoc {μ'' m'' : ℝ}
    {R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators μ'')
    (hQ : Q ∈ classicalPseudodifferentialOperators μ')
    (hR : R ∈ classicalPseudodifferentialOperators μ) {a : ClassicalSymbol n ℂ ℂ m''}
    {b : ClassicalSymbol n ℂ ℂ m'} {c : ClassicalSymbol n ℂ ℂ m}
    {d : ClassicalSymbol n ℂ ℂ (m'' + m')} {d' : ClassicalSymbol n ℂ ℂ (m' + m)}
    {f : ClassicalSymbol n ℂ ℂ (m'' + m' + m)} {f' : ClassicalSymbol n ℂ ℂ (m'' + (m' + m))}
    (ha : HasChartFullSymbol P he a) (hb : HasChartFullSymbol Q he b)
    (hc : HasChartFullSymbol R he c)
    (hd : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m'' + m' - k)
      (Symbol.inclusion (by simp) d.toSymbol) (a.toSymbol.sharpTerm b.toSymbol))
    (hd' : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) d'.toSymbol) (b.toSymbol.sharpTerm c.toSymbol))
    (hf : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m'' + m' + m - k)
      (Symbol.inclusion (by simp) f.toSymbol) (d.toSymbol.sharpTerm c.toSymbol))
    (hf' : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m'' + (m' + m) - k)
      (Symbol.inclusion (by simp) f'.toSymbol) (a.toSymbol.sharpTerm d'.toSymbol)) :
    IsChartSymbolCompatible he f he f' := by
  have hf₁ := (ha.comp hP hQ hb hd).comp (comp_mem_classicalPseudodifferentialOperators hP hQ)
    hR hc hf
  have hf₂ := ha.comp hP (comp_mem_classicalPseudodifferentialOperators hQ hR)
    (hb.comp hQ hR hc hd') hf'
  rw [LinearMap.comp_assoc] at hf₁
  exact hf₁.isChartSymbolCompatible hf₂

end TauCeti
