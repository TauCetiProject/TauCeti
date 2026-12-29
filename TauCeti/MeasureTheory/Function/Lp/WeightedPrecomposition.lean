/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Weighted precomposition operators between `Lᵖ` spaces

Let `θ : α → β` be a map and `N : α → E →L[𝕜] F` a field of bounded operators vanishing off a set
`s`. The weighted precomposition `f ↦ (x ↦ N x (f (θ x)))` is a bounded operator
`Lᵖ(ν; E) → Lᵖ(μ; F)` as soon as `N` is essentially bounded and `θ` pushes the restriction of `μ` to
`s` forward to at most a finite multiple of `ν`. Nothing is asked of `θ` off `s`, where the values
of `f ∘ θ` do not matter.

These are the operators by which functions are moved between two domains that are identified along
an open subset only: `θ` is the identification, `N` contains the cutoff, and `s` its support.

## Main results

* `MeasureTheory.Lp.exists_weightedComp`: the bounded operator
  `f ↦ (x ↦ N x (f (θ x)))`, of norm at most `B C^(1/p)` for a bound `B` of `N` and the factor `C`
  of the pushforward.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {𝕜 α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Weighted precomposition.** Let `N : α → E →L[𝕜] F` be almost everywhere strongly measurable,
almost everywhere bounded by `B` and zero almost everywhere off a null-measurable set `s`, and let
`θ : α → β` push the restriction of `μ` to `s` forward to at most `C • ν`, with `C < ∞`. Then
`f ↦ (x ↦ N x (f (θ x)))` is a bounded operator `Lᵖ(ν; E) → Lᵖ(μ; F)` of norm at most
`B C^(1/p)`. -/
theorem exists_weightedComp {θ : α → β} {s : Set α} (hs : NullMeasurableSet s μ)
    (hθ : AEMeasurable θ (μ.restrict s)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : (μ.restrict s).map θ ≤ C • ν) {N : α → E →L[𝕜] F} (hN : AEStronglyMeasurable N μ)
    {B : ℝ} (hB : 0 ≤ B) (hNB : ∀ᵐ x ∂μ, ‖N x‖ ≤ B) (hNs : ∀ᵐ x ∂μ, x ∉ s → N x = 0) :
    ∃ T : Lp E p ν →L[𝕜] Lp F p μ, (∀ f, T f =ᵐ[μ] fun x ↦ N x (f (θ x))) ∧
      ‖T‖ ≤ B * (C ^ (1 / p).toReal).toReal := by
  have hN' : MemLp N ∞ μ := memLp_top_of_bound hN B hNB
  have hNn : ‖hN'.toLp N‖ ≤ B := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top hN]
    exact ENNReal.toReal_le_of_le_ofReal hB (eLpNormEssSup_le_of_ae_bound hNB)
  refine ⟨(operatorMultiplication p (hN'.toLp N)).comp
    ((TauCeti.extendByZeroRestrict 𝕜 μ hs).toContinuousLinearMap.comp
      (compOfMapLeSmul 𝕜 hθ hC hmap)), fun f ↦ ?_, ?_⟩
  · filter_upwards [operatorMultiplication_ae (hN'.toLp N)
        (TauCeti.extendByZeroRestrict 𝕜 μ hs (compOfMapLeSmul 𝕜 hθ hC hmap f)),
      hN'.coeFn_toLp, TauCeti.coeFn_extendByZeroRestrict 𝕜 hs (compOfMapLeSmul 𝕜 hθ hC hmap f),
      (ae_restrict_iff'₀ hs).1 (coeFn_compOfMapLeSmul (𝕜 := 𝕜) hθ hC hmap f), hNs]
      with x h₁ h₂ h₃ h₄ h₅
    refine h₁.trans ?_
    rw [h₂, h₃]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, h₄ hx, Function.comp_apply]
    · rw [h₅ hx, zero_apply, zero_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    calc _ ≤ ‖hN'.toLp N‖ * ‖TauCeti.extendByZeroRestrict 𝕜 μ hs
          (compOfMapLeSmul 𝕜 hθ hC hmap f)‖ := norm_operatorMultiplication_apply_le _ _
      _ ≤ B * ((C ^ (1 / p).toReal).toReal * ‖f‖) := by
          rw [LinearIsometry.norm_map]
          exact mul_le_mul hNn (norm_compOfMapLeSmul_le hθ hC hmap f) (norm_nonneg _) hB
      _ = _ := by ring

end MeasureTheory.Lp
