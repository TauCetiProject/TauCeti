/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Algebra.Module.LinearMap.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Composition.Localization
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# The full symbol of a composition in a chart

Let `M` be a manifold modelled on `ℝⁿ` and `e` a chart of its maximal atlas. A classical symbol `a`
is a full symbol of an operator `P` in `e` (`TauCeti.HasChartFullSymbol`) when every compression
`φ P ψ` by cutoffs in the chart agrees with the chart quantization `φ Op_e(a) ψ` modulo order
`-∞`. This file shows that full symbols are multiplicative: if `a` and `b` are full symbols in `e`
of classical pseudodifferential operators `P` and `Q`, then every classical symbol
`c ∼ ∑ₖ sharpTerm a b k`, an asymptotic sum of the terms of the composition expansion of `a` and
`b`, is a full symbol of `P ∘ Q` in `e` (`TauCeti.HasChartFullSymbol.comp`). Since asymptotic sums
are unique modulo smoothing symbols, taking full symbols in a chart turns the composition of
operators into the composition `#` of symbols, modulo order `-∞` on both sides. Unlike the
principal symbol, which is only multiplicative (`TauCeti.classicalPrincipalSymbol_comp`), the full
symbol keeps all the lower order terms of the composition.

## Proof outline

Fix cutoffs `φ`, `ψ` in the chart target, a cutoff `χ` equal to `1` near the support of `φ` and a
cutoff `χ₂` equal to `1` on the support of `χ`, all read on `M` through the chart. Since `χ₂ χ = χ`,
`φ P Q ψ = (φ P χ₂) (χ Q ψ) + φ P (1 - χ) Q ψ`, and the second term has order `-∞` by
pseudolocality. Up to order `-∞` the factors of the first term are the chart quantizations of `a`
by `φ`, `χ₂` and of `b` by `χ`, `ψ`, whose composition is the chart quantization of `a # (χ b)` by
`φ`, `ψ` (`OpenPartialHomeomorph.chartQuantization_comp_chartQuantization`). For a smooth `θ` equal
to `1` on the support of `φ` and with `χ = 1` near the support of `θ`, the symbol `a # (χ b)` may be
replaced by `(θ a) # (χ b)` where `φ ≠ 0`, and this is an asymptotic sum of the terms
`θ · sharpTerm a b k` (`TauCeti.Symbol.isAsymptoticSum_smulLeft_sharp_smulLeft`), as is `θ c`. So
the two differ by a smoothing symbol, whose chart quantizations have order `-∞`.

## Main results

* `OpenPartialHomeomorph.chartQuantization_comp_chartQuantization`: the composition of the chart
  quantizations of `a` by `φ`, `χ₂` and of `b` by `χ`, `ψ` is the chart quantization of `a # (χ b)`
  by `φ`, `ψ`, when `χ₂ = 1` on the support of `χ`.
* `chartQuantization_sharp_smulLeft_sub_mem_smoothingPseudodifferentialOperators`, in the namespace
  `OpenPartialHomeomorph`: for `χ = 1` near the support of `φ` and `c ∼ ∑ₖ sharpTerm a b k`, the
  chart quantizations of `a # (χ b)` and of `c` by `φ`, `ψ` differ by an operator of order `-∞`.
* `TauCeti.mulLeft_comp_comp_mulLeft_sub_comp_mem_smoothingPseudodifferentialOperators`: for `χ = 1`
  near the support of `φ` and `χ₂ = 1` on the support of `χ`, `φ P Q ψ` and `(φ P χ₂) (χ Q ψ)`
  differ by an operator of order `-∞`.
* `TauCeti.HasChartFullSymbol.comp`: the full symbol of a composition in a chart is an asymptotic
  sum of the terms of the composition expansion of the full symbols of the factors.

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

/-- **Chart quantizations of smoothing symbols have order `-∞`.** If the full symbol of the
classical symbol `a` is smoothing, then its chart quantization by cutoffs `φ`, `ψ` has order
`-∞`. -/
theorem chartQuantization_mem_smoothingPseudodifferentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {a : ClassicalSymbol n ℂ ℂ m}
    (ha : a.toSymbol.IsSmoothing) :
    e.chartQuantization he φ ψ a ∈ smoothingPseudodifferentialOperators := by
  refine mem_smoothingPseudodifferentialOperators_iff.2 fun μ ↦ ?_
  -- In order `μ`, `a` has the full symbol of a classical symbol `b` of order `μ`.
  obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 ha μ
  have hb' : b.IsSmoothing := Symbol.isSmoothing_iff.2 fun μ' ↦
    (Symbol.isSmoothing_iff.1 ha μ').imp fun _ h ↦ h.trans hb.symm
  rw [e.chartQuantization_congr he φ ψ (b := ClassicalSymbol.ofIsSmoothing b hb')
    (by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb])]
  exact e.chartQuantization_mem_classicalPseudodifferentialOperators he _ _ _

/-- **Localizing the symbol of a chart quantization.** If `θ` is equal to `1` on the support of
`φ`, the chart quantization of `θ a` by `φ` and `ψ` is that of `a`, since `Op(θ a) = θ Op(a)` and
`φ θ = φ`. -/
theorem chartQuantization_smulLeft (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {θ : CoordinateSpace n → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθφ : ∀ y ∈ tsupport φ, θ y = 1)
    (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (ClassicalSymbol.smulLeft hθ a) = e.chartQuantization he φ ψ a := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ _ u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      ClassicalSymbol.toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft]
    by_cases hφp : φ (e p) = 0
    · simp [hφp]
    · rw [hθφ _ (subset_tsupport _ hφp), one_smul]
  · rw [chartQuantization_apply_of_notMem he φ ψ _ u hp,
      chartQuantization_apply_of_notMem he φ ψ a u hp]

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
        (by
          rw [ClassicalSymbol.toSymbol_smulLeft]
          exact Symbol.hasCompactSpatialSupport_smulLeft _
            (χ.hasCompactSupport.comp_left Complex.ofReal_zero) _)) := by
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
        (by
          rw [ClassicalSymbol.toSymbol_smulLeft]
          exact Symbol.hasCompactSpatialSupport_smulLeft _
            (χ.hasCompactSupport.comp_left Complex.ofReal_zero) _)) -
        e.chartQuantization he φ ψ c ∈
      smoothingPseudodifferentialOperators := by
  -- A smooth `θ` equal to `1` near the support of `φ`, with `χ = 1` near the support of `θ`.
  obtain ⟨N, hN, hφN, hNχ⟩ := mem_nhdsSet_iff_exists.1 hχφ
  obtain ⟨θ, hθ, -, hθφ, -, hθN⟩ :=
    IsCompact.exists_contDiff_cutoff_eventuallyEq_one φ.hasCompactSupport.isCompact hN hφN
  have hθc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hχc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ⇑χ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  set d := a.sharp (ClassicalSymbol.smulLeft hχc b) (by
    rw [ClassicalSymbol.toSymbol_smulLeft]
    exact Symbol.hasCompactSpatialSupport_smulLeft _
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero) _)
  -- Since `θ = 1` on the support of `φ`, the difference is the chart quantization of `θ (d - c)`.
  rw [show e.chartQuantization he φ ψ d - e.chartQuantization he φ ψ c =
      e.chartQuantization he φ ψ (ClassicalSymbol.smulLeft hθc (d - c)) by
    rw [e.chartQuantization_smulLeft he φ ψ hθc fun y hy ↦ by simp [(hθφ y hy).self_of_nhds],
      e.chartQuantization_eq_add he φ ψ (b := c) (c := d - c)
        (by rw [ClassicalSymbol.toSymbol_sub, Symbol.coefficient_sub, add_sub_cancel]),
      add_sub_cancel_left]]
  refine chartQuantization_mem_smoothingPseudodifferentialOperators he φ ψ ?_
  -- Both `(θ a) # (χ b)` and `θ c` are asymptotic sums of the terms `θ · sharpTerm a b k`.
  have hm' : Tendsto (fun k : ℕ ↦ m' + m - k) atTop atBot :=
    tendsto_atBot_add_const_left atTop _ <|
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hθa := Symbol.isAsymptoticSum_smulLeft_sharp_smulLeft hθc hχc
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
    (mem_nhdsSet_iff_exists.2 ⟨N, hN, (tsupport_comp_subset Complex.ofReal_zero _).trans hθN,
      fun y hy ↦ by simp [hNχ hy]⟩) a.toSymbol b.toSymbol
  have hθc' := hc.smulLeft hθc
  rw [Symbol.smulLeft_inclusion] at hθc'
  have hs := (hθa.isAsymptoticSum_inclusion_iff_isSmoothing_sub hm' (by simp) (by simp) le_rfl).1
    hθc'
  refine Symbol.isSmoothing_iff.2 fun μ ↦ (Symbol.isSmoothing_iff.1 hs μ).imp fun _ h ↦
    h.trans (funext fun ⟨x, ξ⟩ ↦ ?_)
  rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.inclusion_self,
    Symbol.coefficient_sharp_of_coefficient_eq_smul (t := (Complex.ofRealCLM ∘ θ) x) _
      fun η ↦ Symbol.coefficient_smulLeft hθc a.toSymbol (x, η)]
  simp [d, ClassicalSymbol.toSymbol_sharp, smul_sub]

end OpenPartialHomeomorph

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m m' μ μ' : ℝ}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}

/-- **Localizing a composition.** Let `χ` be equal to `1` near the support of `φ` and `χ₂` equal to
`1` on the support of `χ`, all read on `M` through the chart. Then `φ P Q ψ` and
`(φ P χ₂) (χ Q ψ)` differ by an operator of order `-∞`: their difference is `φ P (1 - χ) Q ψ`, and
`φ P (1 - χ)` has order `-∞` by pseudolocality. -/
theorem mulLeft_comp_comp_mulLeft_sub_comp_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators μ')
    (hQ : Q ∈ classicalPseudodifferentialOperators μ) {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) (hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1) :
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ (P ∘ₗ Q) ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) -
      (LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ₂ 1)) ∘ₗ
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1) ∘ₗ Q ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1)) ∈
      smoothingPseudodifferentialOperators := by
  set X := e.complexCutoffPullback he χ 1
  -- Since `χ₂ χ = χ`, the difference is `φ P (1 - χ) Q ψ`.
  have hX (R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ₂ 1) ∘ₗ LinearMap.mulLeft ℂ X ∘ₗ R =
        LinearMap.mulLeft ℂ X ∘ₗ R := by
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_comm,
      e.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he hχ₂χ]
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  have hsplit : LinearMap.mulLeft ℂ Φ ∘ₗ (P ∘ₗ Q) ∘ₗ LinearMap.mulLeft ℂ Ψ =
      (LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ₂ 1)) ∘ₗ
          (LinearMap.mulLeft ℂ X ∘ₗ Q ∘ₗ LinearMap.mulLeft ℂ Ψ) +
        (LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (1 - X)) ∘ₗ
          (Q ∘ₗ LinearMap.mulLeft ℂ Ψ) := by
    simp only [LinearMap.comp_assoc]
    rw [LinearMap.comp_eq_comp_mulLeft_comp_add_comp_mulLeft_one_sub_comp P _ X, LinearMap.comp_add]
    simp only [hX]
  rw [hsplit, add_sub_cancel_left]
  exact comp_mem_smoothingPseudodifferentialOperators_of_left
    (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP
      (e.disjoint_tsupport_complexCutoffPullback_one_sub he hχφ))
    (comp_mulLeft_mem_classicalPseudodifferentialOperators hQ _)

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

end TauCeti
