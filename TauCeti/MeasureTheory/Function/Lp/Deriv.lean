/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Derivatives of `Lᵖ`-valued functions and pointwise derivatives

Let `F s ∈ Lᵖ` be represented by `f s` for `s` near `t`. If `F` has derivative `F'` at `t` in
`Lᵖ`, and almost every `s ↦ f s r` has derivative `f' t r` at `t`, then `F'` is represented by
`f' t`: the `Lᵖ` difference quotients converge in measure, so a subsequence converges almost
everywhere, and its pointwise limit is the classical derivative. This is the converse direction
of `TauCeti.hasDerivAt_Lp_top_of_ae_eq`, and needs no uniformity.

## Main results

* `TauCeti.ae_eq_of_hasDerivAt_Lp`: the derivative of `F` in `Lᵖ` is represented by the
  pointwise derivative of its representatives.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure α} {f f' : ℝ → α → E} {t : ℝ} {F : ℝ → Lp E p ν}
  {F' : Lp E p ν}

/-- **The `Lᵖ` derivative is the pointwise derivative.** Let the classes `F s ∈ Lᵖ` be
represented by `f s` for `s` near `t`, and let almost every `s ↦ f s r` have derivative `f' t r`
at `t`. If `F` has derivative `F'` at `t`, then `F'` is represented by `f' t`. -/
theorem ae_eq_of_hasDerivAt_Lp (hF : HasDerivAt F F' t) (hFf : ∀ᶠ s in 𝓝 t, F s =ᵐ[ν] f s)
    (hf : ∀ᵐ r ∂ν, HasDerivAt (f · r) (f' t r) t) : F' =ᵐ[ν] f' t := by
  -- The difference quotients along `s n = t + 1 / (n + 1)` converge to `F'` in `Lᵖ`.
  set s : ℕ → ℝ := fun n ↦ t + 1 / ((n : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ ?_⟩
    · simpa [s] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
    · simp only [s, mem_compl_iff, mem_singleton_iff, add_eq_left, one_div, inv_eq_zero]
      positivity
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hF).comp hs
  -- A subsequence of them converges almost everywhere.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hslope).exists_seq_tendsto_ae
  -- From some index on, the difference quotients are represented by those of `f`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hs.mono_right nhdsWithin_le_nhds).eventually hFf)
  have hall : ∀ᵐ r ∂ν, ∀ k, N ≤ k →
      ((slope F t ∘ s) (ns k) : α → E) r = slope (f · r) t (s (ns k)) := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : N ≤ k
    · have h₃ := hN (ns k) (hk.trans (hns.id_le k))
      filter_upwards [Lp.coeFn_smul (s (ns k) - t)⁻¹ (F (s (ns k)) - F t),
        Lp.coeFn_sub (F (s (ns k))) (F t), h₃, hFf.self_of_nhds] with r h₁ h₂ h₃ h₄ _
      simp only [Function.comp_apply, slope_def_module, h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃,
        h₄]
    · exact .of_forall fun _ h ↦ absurd h hk
  filter_upwards [hae, hall, hf] with r hr hrall hrf
  refine tendsto_nhds_unique hr (((hasDerivAt_iff_tendsto_slope.1 hrf).comp
    (hs.comp hns.tendsto_atTop)).congr' (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩))
  exact (hrall k hk).symm

end TauCeti
