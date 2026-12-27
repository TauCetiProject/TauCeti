/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Convergence of primitives of uniformly bounded functions

Suppose each `gₙ : ℝ → E` is a.e. strongly measurable and bounded almost everywhere by `C`,
and the sequence converges Lebesgue-almost everywhere to `g₀`.
By dominated convergence with a constant bound, the primitives `t ↦ ∫ₐᵗ gₙ` converge pointwise
to `t ↦ ∫ₐᵗ g₀`. When `g₀ = 0`, the
compositions `ω ↦ ∫₀^{f ω} gₙ` with a function `f ∈ Lᵖ`, `p < ∞`, tend to `0` in `Lᵖ`: they are
dominated by `C |f|`.

## Main results

* `TauCeti.intervalIntegral.tendsto_primitive_of_ae_tendsto`: pointwise convergence of the
  primitives of uniformly bounded, a.e. strongly measurable functions converging a.e.
* `TauCeti.intervalIntegral.tendsto_eLpNorm_primitive_comp`: the compositions of an `Lᵖ`
  function with the primitives of a.e. strongly measurable functions bounded a.e. by a common
  constant and tending to `0` a.e. tend to `0` in `Lᵖ`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pointwise convergence of primitives.** If each `gₙ` is a.e. strongly measurable and
bounded almost everywhere by a common constant `C`, and `gₙ → g₀` Lebesgue-almost everywhere,
then `∫ₐᵗ gₙ → ∫ₐᵗ g₀` for all `a` and `t`. -/
theorem tendsto_primitive_of_ae_tendsto {g : ℕ → ℝ → E} {g₀ : ℝ → E}
    (hg : ∀ n, AEStronglyMeasurable (g n)) {C : ℝ} (hC : ∀ n, ∀ᵐ x, ‖g n x‖ ≤ C)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) (a t : ℝ) :
    Tendsto (fun n ↦ ∫ s in a..t, g n s) atTop (𝓝 (∫ s in a..t, g₀ s)) :=
  _root_.intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (.of_forall fun n ↦ (hg n).restrict) (.of_forall fun n ↦ (hC n).mono fun _ hx _ ↦ hx)
    intervalIntegrable_const (hlim.mono fun _ hx _ ↦ hx)

/-- **Primitives composed with an `Lᵖ` function.** For `p < ∞` and `f ∈ Lᵖ`, if each `gₙ` is
a.e. strongly measurable and bounded almost everywhere by a common constant `C`, and
`gₙ → 0` Lebesgue-almost everywhere, then the
compositions `ω ↦ ∫₀^{f ω} gₙ` tend to `0` in `Lᵖ`. -/
theorem tendsto_eLpNorm_primitive_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → ℝ} (hf : MemLp f p P) {g : ℕ → ℝ → E}
    (hg : ∀ n, AEStronglyMeasurable (g n)) {C : ℝ} (hC : ∀ n, ∀ᵐ x, ‖g n x‖ ≤ C)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s in 0..f ω, g n s) p P) atTop (𝓝 0) := by
  have hψ (n : ℕ) : Continuous fun t ↦ ∫ s in 0..t, g n s :=
    _root_.intervalIntegral.continuous_primitive
      (fun _ _ ↦ intervalIntegrable_const.mono_fun' (hg n).restrict (ae_restrict_of_ae (hC n))) 0
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) hp
    (.of_forall fun n ↦ (hψ n).comp_aestronglyMeasurable hf.aestronglyMeasurable) hf
    (C := C.toNNReal)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ by
      simpa using tendsto_primitive_of_ae_tendsto (g₀ := 0) hg hC hlim 0 (f ω))
  · simpa using h
  · -- `‖∫₀^{f ω} gₙ‖ ≤ C |f ω|`
    obtain ⟨x, hx⟩ := (hC n).exists
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hx
    have h := _root_.intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := f ω)
      ((hC n).mono fun _ hx _ ↦ hx)
    rw [Pi.zero_apply, sub_zero, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ hC0, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using h)

end TauCeti.intervalIntegral
