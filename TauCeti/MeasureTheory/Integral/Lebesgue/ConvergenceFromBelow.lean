/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Convergence of Lebesgue integrals from below

If the functions `f i` converge almost everywhere to `g` and are eventually at most `g`, then
their integrals converge to the integral of `g`. This is Fatou's lemma for the lower bound and
monotonicity for the upper bound. No integrability is needed, and the family need not be monotone,
so the statement complements both the dominated and the monotone convergence theorem. On a countable
space `TauCeti.tendsto_lintegral_countable_of_eventually_le` gives the same conclusion along an
arbitrary filter.

## Main statements

* `TauCeti.tendsto_lintegral_of_eventually_le_of_tendsto`: convergence of the integrals of
  functions bounded by their almost everywhere limit.
* `TauCeti.tendsto_lintegral_ofReal_prod_mul`: the case of product weights `∏ i, w N (x i)` on
  `ι → X` whose one-variable factors are bounded by their pointwise limit.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology
open scoped ENNReal

/-- If the almost everywhere measurable functions `f i` tend to `g` almost everywhere and are
eventually bounded by `g` almost everywhere, then `∫⁻ x, f i x ∂μ` tends to `∫⁻ x, g x ∂μ`, which
may be infinite. -/
theorem tendsto_lintegral_of_eventually_le_of_tendsto {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) (hle : ∀ᶠ i in l, ∀ᵐ x ∂μ, f i x ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ∂μ) l (𝓝 (∫⁻ x, g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ?_
    (limsup_le_of_le (by isBoundedDefault) (hle.mono fun i hi ↦ lintegral_mono_ae hi))
  calc ∫⁻ x, g x ∂μ = ∫⁻ x, liminf (fun i ↦ f i x) l ∂μ :=
        lintegral_congr_ae (hlim.mono fun x hx ↦ hx.liminf_eq.symm)
    _ ≤ liminf (fun i ↦ ∫⁻ x, f i x ∂μ) l := lintegral_liminf_le' hf

/-- **Passing to the limit in the factors of a product weight.** Let the measurable functions
`w N : X → ℝ` be nonnegative, bounded by `v` and pointwise convergent to `v`. Then, for any
nonnegative measurable `G`, the integrals of `(∏ i, w N (x i)) * G x` tend to the integral of
`(∏ i, v (x i)) * G x`, which may be infinite. -/
theorem tendsto_lintegral_ofReal_prod_mul {ι X κ : Type*} [Fintype ι] [MeasurableSpace X]
    {l : Filter κ} [l.IsCountablyGenerated] (μ : Measure (ι → X)) {w : κ → X → ℝ} {v : X → ℝ}
    {G : (ι → X) → ℝ} (hw : ∀ N, Measurable (w N)) (h0 : ∀ N t, 0 ≤ w N t)
    (hle : ∀ N t, w N t ≤ v t) (hlim : ∀ t, Tendsto (fun N ↦ w N t) l (𝓝 (v t)))
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) :
    Tendsto (fun N ↦ ∫⁻ x, ENNReal.ofReal ((∏ i, w N (x i)) * G x) ∂μ) l
      (𝓝 (∫⁻ x, ENNReal.ofReal ((∏ i, v (x i)) * G x) ∂μ)) := by
  refine tendsto_lintegral_of_eventually_le_of_tendsto (fun N ↦ ?_)
    (.of_forall fun N ↦ .of_forall fun x ↦ ENNReal.ofReal_le_ofReal ?_) (.of_forall fun x ↦ ?_)
  · have hw := hw N
    exact Measurable.aemeasurable (by fun_prop)
  · exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ ↦ h0 N (x i)) fun i _ ↦ hle N (x i)) (hG0 x)
  · exact ENNReal.tendsto_ofReal ((tendsto_finsetProd _ fun i _ ↦ hlim (x i)).mul_const _)

end TauCeti
