/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# An interior mean value theorem for weighted integrals

`TauCeti.exists_mem_Ioo_eq_integral_div_integral` gives an interior point even when the measure
has atoms at the endpoints. Strict integral comparison uses the mass outside the endpoints
and the finitely many possible zeros of the weight.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ : Measure ℝ}

/-- An interval carrying a measure is nondegenerate if the measure is not concentrated at
its left endpoint. -/
theorem lt_of_ae_mem_Icc {a b : ℝ} (hμ : ¬ ∀ᵐ x ∂μ, x = a)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) : a < b := by
  by_contra h
  exact hμ (hab.mono fun _ hx ↦ le_antisymm (hx.2.trans (not_lt.1 h)) hx.1)

/-- If `F = D(ξ_t) W` with `ξ_t ∈ [a, b]`, interior when `t` is, `W ≥ 0` vanishing only on a finite
set, and `D < c` on `(a, b)` with `D` continuous on `[a, b]`, then `∫ F dμ < c ∫ W dμ`. -/
private theorem integral_lt_mul_integral
    (hμ : ∀ S : Finset ℝ, ¬ ∀ᵐ x ∂μ, x ∈ S) {a b : ℝ} (hab' : a < b)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {F W D : ℝ → ℝ} (hF : Integrable F μ) (hW : Integrable W μ)
    {S : Finset ℝ} (hW0 : ∀ t, 0 ≤ W t) (hWp : ∀ t ∉ S, 0 < W t)
    (hD : ContinuousOn D (Icc a b))
    (hrep : ∀ t ∈ Icc a b, ∃ ξ ∈ Icc a b, (t ∈ Ioo a b → ξ ∈ Ioo a b) ∧ F t = D ξ * W t)
    {c : ℝ} (hlt : ∀ z ∈ Ioo a b, D z < c) : ∫ t, F t ∂μ < c * ∫ t, W t ∂μ := by
  have hle (z : ℝ) (hz : z ∈ Icc a b) : D z ≤ c :=
    ContinuousWithinAt.closure_le (by rwa [closure_Ioo hab'.ne])
      ((hD z hz).mono Ioo_subset_Icc_self) continuousWithinAt_const fun y hy ↦ (hlt y hy).le
  have hnonneg : 0 ≤ᵐ[μ] fun t ↦ c * W t - F t := hab.mono fun t ht ↦ by
    obtain ⟨ξ, hξ, -, he⟩ := hrep t ht
    simp only [Pi.zero_apply, he, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (hle ξ hξ) (hW0 t)
  rw [← integral_const_mul, ← sub_pos, ← integral_sub (hW.const_mul c) hF]
  refine (integral_nonneg_of_ae hnonneg).lt_of_ne fun h ↦
    hμ (insert a (insert b S)) ?_
  filter_upwards [hab, (integral_eq_zero_iff_of_nonneg_ae hnonneg
    ((hW.const_mul c).sub hF)).1 h.symm] with t ht h0
  by_contra hS
  simp only [Finset.mem_insert, not_or] at hS
  obtain ⟨ξ, -, hξ, he⟩ := hrep t ht
  have hlt' : F t < c * W t := by
    rw [he]
    exact mul_lt_mul_of_pos_right (hlt ξ (hξ ⟨ht.1.lt_of_ne (Ne.symm hS.1),
      ht.2.lt_of_ne hS.2.1⟩)) (hWp t hS.2.2)
  simp only [Pi.zero_apply] at h0
  linarith

/-- **Interior mean value theorem for weighted integrals.** Suppose `μ` is carried by `[a, b]`
but by no finite set, and `W` is nonnegative and positive outside a finite set. If
`F t = D ξ * W t` for some `ξ ∈ [a, b]` that is interior whenever `t` is, and `D` is continuous
on the closed interval, then `D` attains `∫ F dμ / ∫ W dμ` in the open interval. -/
theorem exists_mem_Ioo_eq_integral_div_integral
    (hμ : ∀ S : Finset ℝ, ¬ ∀ᵐ x ∂μ, x ∈ S) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {F W D : ℝ → ℝ} (hF : Integrable F μ) (hW : Integrable W μ)
    {S : Finset ℝ} (hW0 : ∀ t, 0 ≤ W t) (hWp : ∀ t ∉ S, 0 < W t)
    (hD : ContinuousOn D (Icc a b))
    (hrep : ∀ t ∈ Icc a b, ∃ ξ ∈ Icc a b, (t ∈ Ioo a b → ξ ∈ Ioo a b) ∧ F t = D ξ * W t) :
    ∃ ξ ∈ Ioo a b, D ξ = (∫ t, F t ∂μ) / ∫ t, W t ∂μ := by
  have hab' := lt_of_ae_mem_Icc (by simpa using hμ {a}) hab
  have hWpos : 0 < ∫ t, W t ∂μ := by
    refine (integral_nonneg hW0).lt_of_ne fun h ↦ hμ S ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg hW0 hW).1 h.symm] with t ht
    exact Classical.byContradiction fun htS ↦ (hWp t htS).ne' ht
  set c₀ := (∫ t, F t ∂μ) / ∫ t, W t ∂μ
  have hc₀ : c₀ * ∫ t, W t ∂μ = ∫ t, F t ∂μ := div_mul_cancel₀ _ hWpos.ne'
  by_contra! hnone
  obtain ⟨z₀, hz₀⟩ := nonempty_Ioo.2 hab'
  have hDo := hD.mono Ioo_subset_Icc_self
  rcases (hnone z₀ hz₀).lt_or_gt with hlt | hgt
  · have h (z : ℝ) (hz : z ∈ Ioo a b) : D z < c₀ := by
      by_contra! h
      obtain ⟨w, hw, hw'⟩ := isPreconnected_Ioo.intermediate_value₂ hz₀ hz hDo
        continuousOn_const hlt.le h
      exact hnone w hw hw'
    exact (integral_lt_mul_integral hμ hab' hab hF hW hW0 hWp hD hrep h).ne hc₀.symm
  · have h (z : ℝ) (hz : z ∈ Ioo a b) : -D z < -c₀ := by
      by_contra! h
      obtain ⟨w, hw, hw'⟩ := isPreconnected_Ioo.intermediate_value₂ hz hz₀ hDo
        continuousOn_const (neg_le_neg_iff.1 h) hgt.le
      exact hnone w hw hw'
    have hlt := integral_lt_mul_integral hμ hab' hab hF.neg hW (D := fun z ↦ -D z)
      hW0 hWp hD.neg (fun t ht ↦ by
        obtain ⟨ξ, hξ, hξo, he⟩ := hrep t ht
        exact ⟨ξ, hξ, hξo, by simp only [Pi.neg_apply, he, neg_mul]⟩) h
    simp only [Pi.neg_apply, integral_neg] at hlt
    linarith

end TauCeti
