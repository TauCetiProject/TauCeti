/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Trace tests of weak operator integrals

Let `K` be a family of bounded operators and `g` an integrable function such that, for each
vector `v`, the bound `‖K x v‖ ≤ g x * ‖v‖` holds for almost every `x`. Then testing the
integral of `K` on matrix coefficients suffices to test it against any trace-class operator.
Neither the Hilbert spaces nor the range in operator norm need be separable, and the operator
norms `‖K x‖` need not be dominated by `g`.
-/

public section

open MeasureTheory InnerProductSpace TauCeti.OperatorIdealFamily
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : F →L[𝕜] E}

/-- **Trace testing of a weak integral.** Let `A` be the weak integral of a family `K` of bounded
operators, `⟪u, A v⟫ = ∫ ⟪u, K x v⟫ dμ(x)`, with a.e. strongly measurable matrix coefficients.
Suppose `g` is integrable and for each vector `v` the bound `‖K x v‖ ≤ g x * ‖v‖` holds for almost
every `x`, where the exceptional null set may depend on `v`. Then for a trace-class operator `T`
the function `x ↦ Tr (T K x)` is integrable with integral `Tr (T A)`. -/
theorem trace_comp_eq_integral_of_inner_eq_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : X → E →L[𝕜] F} {A : E →L[𝕜] F} {g : X → ℝ}
    (hT : T ∈ ((traceClass 𝕜).operatorGauge F E).finiteSubmodule)
    (hm : ∀ u v, AEStronglyMeasurable (fun x ↦ ⟪u, K x v⟫_𝕜) μ)
    (hg : Integrable g μ) (hb : ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ g x * ‖v‖)
    (hA : ∀ u v, ⟪u, A v⟫_𝕜 = ∫ x, ⟪u, K x v⟫_𝕜 ∂μ) :
    Integrable (fun x ↦ (T ∘L K x).trace) μ ∧
      (T ∘L A).trace = ∫ x, (T ∘L K x).trace ∂μ := by
  obtain ⟨ι, u, v, hs, -, ht⟩ := exists_hasSum_rankOne_of_mem_traceClass hT
  let s := Function.support fun i ↦ ‖u i‖ * ‖v i‖
  have : Countable s := hs.countable_support.to_subtype
  have ht' : HasSum (fun i : s ↦ rankOne 𝕜 (v i) (u i)) T := by
    refine (hasSum_subtype_iff_of_support_subset ?_).mpr ht
    intro i hi
    simp only [s, Function.mem_support, ne_eq, mul_eq_zero, norm_eq_zero]
    rintro (h | h) <;> exact hi (by simp [h])
  have htr (B : E →L[𝕜] F) := hasSum_inner_apply_trace_comp_of_hasSum_rankOne
    (hs.subtype (· ∈ s)) ht' B
  simp only [trace_comp_comm _ hT] at htr
  let b (i : s) (x : X) := ‖u i‖ * ‖v i‖ * g x
  have hbd (i : s) : ∀ᵐ x ∂μ, ‖⟪u i, K x (v i)⟫_𝕜‖ ≤ b i x := by
    filter_upwards [hb (v i)] with x hx
    unfold b
    rw [mul_assoc, mul_comm ‖v i‖]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hbs (x : X) : Summable fun i ↦ b i x := (hs.subtype (· ∈ s)).mul_right (g x)
  have hbi : Integrable (fun x ↦ ∑' i, b i x) μ := by
    simp only [b, tsum_mul_right]
    exact hg.const_mul _
  have hmeas (i : s) := hm (u i) (v i)
  constructor
  · refine hbi.mono' ?_ ?_
    · simp_rw [← fun x ↦ (htr (K x)).tsum_eq]
      exact AEStronglyMeasurable.tsum hmeas
    · filter_upwards [ae_all_iff.mpr hbd] with x hx
      rw [← (htr (K x)).tsum_eq]
      exact (norm_tsum_le_tsum_norm (htr (K x)).summable.norm).trans
        ((htr (K x)).summable.norm.tsum_le_tsum hx (hbs x))
  · have h := htr A
    simp only [hA] at h
    exact h.unique (hasSum_integral_of_dominated_convergence b hmeas hbd
      (.of_forall hbs) hbi (.of_forall fun x ↦ htr (K x)))

end ContinuousLinearMap
