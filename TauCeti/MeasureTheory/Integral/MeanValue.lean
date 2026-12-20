/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean value theorem for integrals of functions with a pointwise mean value representation

Let `W ≥ 0` be integrable, and let `F` be an integrable function which at almost every point is
the product of `W` with some element of an interval `S ⊆ ℝ`. Then `∫ F dμ` is the product of
`∫ W dμ` with an element of `S`. The element of `S` that represents `F` at a point need not depend
measurably on the point. This is how remainder formulas `f(x) - p(x) = D(ξ_x) W(x)`, with an
unspecified intermediate point `ξ_x`, are integrated. Mathlib's
`exists_eq_const_mul_setIntegral_of_ae_nonneg` is the case `F = f W` with `f` continuous on a
connected set.

## Main results

* `Set.OrdConnected.exists_integral_eq_mul_integral`: the mean value theorem for a weight that is
  nonnegative almost everywhere.
* `Set.OrdConnected.exists_integral_eq_mul_integral_of_nonpos`: the same for a weight that is
  nonpositive almost everywhere.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace Set.OrdConnected

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {F W : α → ℝ} {S : Set ℝ}

/-- If `F` is almost everywhere a multiple of `W ≥ 0` by an element of a nonempty set `S`, then
`c ∫ W dμ ≤ ∫ F dμ` for some `c ∈ S`. -/
private theorem exists_mul_integral_le_integral (hS : S.Nonempty) (hF : Integrable F μ)
    (hW : Integrable W μ) (hW0 : 0 ≤ᵐ[μ] W) (hFW : ∀ᵐ x ∂μ, ∃ c ∈ S, F x = c * W x) :
    ∃ c ∈ S, c * ∫ x, W x ∂μ ≤ ∫ x, F x ∂μ := by
  by_contra! h
  -- it suffices that `W` vanishes almost everywhere, since then so does `F`
  suffices hW' : W =ᵐ[μ] 0 by
    have hF' : F =ᵐ[μ] 0 := by
      filter_upwards [hW', hFW] with x hx ⟨c, _, hc⟩
      simpa [hx] using hc
    obtain ⟨c, hc⟩ := hS
    simpa [integral_congr_ae hW', integral_congr_ae hF'] using h c hc
  rcases (integral_nonneg_of_ae hW0).eq_or_lt with h0 | h0
  · exact (integral_eq_zero_iff_of_nonneg_ae hW0 hW).1 h0.symm
  -- every element of `S` exceeds the weighted mean `m`, so `F - m W` is nonnegative of integral `0`
  set m := (∫ x, F x ∂μ) / ∫ x, W x ∂μ
  have hm (c : ℝ) (hc : c ∈ S) : m < c := (div_lt_iff₀ h0).2 (h c hc)
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ F x - m * W x := by
    filter_upwards [hW0, hFW] with x hx ⟨c, hcS, hc⟩
    rw [Pi.zero_apply, hc, ← sub_mul]
    exact mul_nonneg (sub_pos.2 (hm c hcS)).le hx
  have hint : ∫ x, F x - m * W x ∂μ = 0 := by
    rw [integral_sub hF (hW.const_mul m), integral_const_mul, div_mul_cancel₀ _ h0.ne', sub_self]
  filter_upwards [hFW, (integral_eq_zero_iff_of_nonneg_ae hnonneg (hF.sub (hW.const_mul m))).1 hint]
    with x ⟨c, hcS, hc⟩ hx
  rw [Pi.zero_apply, hc, ← sub_mul] at hx
  exact (mul_eq_zero.1 hx).resolve_left (sub_pos.2 (hm c hcS)).ne'

/-- **Mean value theorem for integrals, pointwise form.** If `S` is a nonempty interval of `ℝ`,
`W` is integrable and nonnegative almost everywhere, and `F` is integrable and at almost every `x`
of the form `F x = c * W x` with `c ∈ S`, then `∫ F dμ = c * ∫ W dμ` for some `c ∈ S`. -/
theorem exists_integral_eq_mul_integral (hS : S.OrdConnected) (hne : S.Nonempty)
    (hF : Integrable F μ) (hW : Integrable W μ) (hW0 : 0 ≤ᵐ[μ] W)
    (hFW : ∀ᵐ x ∂μ, ∃ c ∈ S, F x = c * W x) :
    ∃ c ∈ S, ∫ x, F x ∂μ = c * ∫ x, W x ∂μ := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_mul_integral_le_integral hne hF hW hW0 hFW
  -- the upper bound is the lower bound for `-F` and `-S`
  obtain ⟨c₂, hc₂, h₂⟩ := exists_mul_integral_le_integral (S := -S) hne.neg hF.neg hW hW0 <| by
    filter_upwards [hFW] with x ⟨c, hcS, hc⟩
    exact ⟨-c, by simpa using hcS, by simp [hc]⟩
  simp only [Pi.neg_apply, integral_neg] at h₂
  obtain ⟨c, hc, h⟩ := intermediate_value_uIcc (a := c₁) (b := -c₂)
    (f := fun c ↦ c * ∫ x, W x ∂μ) (by fun_prop)
    (mem_uIcc_of_le h₁ (by linarith : ∫ x, F x ∂μ ≤ -c₂ * ∫ x, W x ∂μ))
  exact ⟨c, hS.uIcc_subset hc₁ hc₂ hc, h.symm⟩

/-- The mean value theorem `Set.OrdConnected.exists_integral_eq_mul_integral` for a weight that is
nonpositive almost everywhere. -/
theorem exists_integral_eq_mul_integral_of_nonpos (hS : S.OrdConnected) (hne : S.Nonempty)
    (hF : Integrable F μ) (hW : Integrable W μ) (hW0 : W ≤ᵐ[μ] 0)
    (hFW : ∀ᵐ x ∂μ, ∃ c ∈ S, F x = c * W x) :
    ∃ c ∈ S, ∫ x, F x ∂μ = c * ∫ x, W x ∂μ := by
  obtain ⟨c, hc, h⟩ := hS.exists_integral_eq_mul_integral hne hF.neg hW.neg
    (hW0.mono fun x hx ↦ by simpa using hx)
    (hFW.mono fun x ⟨c, hcS, hc⟩ ↦ ⟨c, hcS, by simp [hc]⟩)
  exact ⟨c, hc, by simpa [integral_neg] using h⟩

end Set.OrdConnected
