/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.InformationTheory.RenyiDivergence.Event
import TauCeti.InformationTheory.RenyiDivergence.Limit

/-!
# Monotonicity of Rényi divergence in the order

For a finite measure `P ≠ 0` and any measure `Q`, the Rényi divergence `D_α(P ‖ Q)` is nondecreasing
in the order `α` on `[0, ∞)`. At the order `1` it is the Kullback–Leibler divergence of the
normalized measures. So for probability measures the divergences of order at most one are at most
the Kullback–Leibler divergence, and those of order at least one are at least that divergence.

Write `H α` for the Hellinger integral of order `α`. Unless `P` and `Q` are mutually singular,
`log (H α)` is a convex function of the order on the set of real orders where `H α` is finite
(`TauCeti.convexOn_log_toReal_hellingerIntegral`). For a probability measure `P` one has `H 1 = 1`,
so the quotient `log (H α) / (α - 1)` is the slope of the secant of this function between `1` and
`α`, and the slopes of the secants of a convex function through a fixed point are nondecreasing.
This treats orders on the same side of one and on different sides alike. The orders `0` and `1` are
limits of the orders between them.

## Main results

* `TauCeti.renyiDiv_le_renyiDiv_of_le`: `D_α(P ‖ Q) ≤ D_β(P ‖ Q)` for `0 ≤ α ≤ β`, for a finite
  measure `P ≠ 0`.
* `TauCeti.renyiDiv_le_klDiv`, `TauCeti.klDiv_le_renyiDiv`: for probability measures,
  `D_α(P ‖ Q) ≤ KL(P ‖ Q)` for `0 ≤ α ≤ 1` and `KL(P ‖ Q) ≤ D_β(P ‖ Q)` for `β ≥ 1`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459v2, Theorem 3 and its proof, p. 6. The
  source takes both measures to be probability measures. It applies Jensen's inequality to a power
  of `dQ/dP` for two orders on the same side of `1` and compares orders across `1` through the
  Kullback–Leibler divergence; the convexity argument here replaces both steps.
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- Monotonicity of the Rényi divergence of probability measures for orders different from `0` and
`1`, which may lie on different sides of `1`. -/
private theorem renyiDiv_le_renyiDiv_of_ne_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hβ₁ : β ≠ 1) (h : α ≤ β) :
    renyiDiv α P Q ≤ renyiDiv β P Q := by
  have hβ₀ := hα₀.trans_le h
  by_cases htop : renyiDiv β P Q = ∞
  · exact htop ▸ le_top
  obtain ⟨hβne, hβtop⟩ := (renyiDiv_ne_top_iff hβ₀.ne' hβ₁).mp htop
  have hPQ : ¬P ⟂ₘ Q := fun hsing ↦ htop (renyiDiv_eq_top_of_mutuallySingular β hsing)
  have hconv := convexOn_log_toReal_hellingerIntegral hPQ
  -- `H 0 = Q univ` and `H β` are finite, hence so is `H α`.
  have hαtop := hconv.1.ordConnected.out (by simp) hβtop ⟨hα₀.le, h⟩
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀.ne' hα₁
      (hellingerIntegral_ne_zero_of_not_mutuallySingular hPQ α) hαtop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hβ₀.ne' hβ₁ hβne hβtop]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using hconv.secant_mono (a := 1) (by simp) hαtop hβtop hα₁ hβ₁ h

/-- Monotonicity of the Rényi divergence of probability measures for positive orders. -/
private theorem renyiDiv_le_renyiDiv_of_pos [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α β : ℝ} (hα : 0 < α) (h : α ≤ β) : renyiDiv α P Q ≤ renyiDiv β P Q := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  rcases eq_or_ne α 1 with rfl | hα₁
  · -- Let the smaller order increase to `1`.
    refine le_of_tendsto (P.tendsto_renyiDiv_nhdsLT_one Q) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ hγ
    exact renyiDiv_le_renyiDiv_of_ne_one hγ.1 hγ.2.ne h.ne' (hγ.2.trans h).le
  rcases eq_or_ne β 1 with rfl | hβ₁
  · -- Let the larger order increase to `1`.
    refine ge_of_tendsto (P.tendsto_renyiDiv_nhdsLT_one Q) ?_
    filter_upwards [Ioo_mem_nhdsLT h] with γ hγ
    exact renyiDiv_le_renyiDiv_of_ne_one hα hα₁ hγ.2.ne hγ.1.le
  · exact renyiDiv_le_renyiDiv_of_ne_one hα hα₁ hβ₁ h.le

/-- **Monotonicity of the Rényi divergence in the order.** For a finite measure `P ≠ 0` and orders
`0 ≤ α ≤ β`, `D_α(P ‖ Q) ≤ D_β(P ‖ Q)`. For `P = 0` the divergence is `∞` at the order `0`, but not
at the order `1`. -/
theorem renyiDiv_le_renyiDiv_of_le [IsFiniteMeasure P] [NeZero P] {α β : ℝ} (hα : 0 ≤ α)
    (h : α ≤ β) : renyiDiv α P Q ≤ renyiDiv β P Q := by
  by_cases hQtop : Q univ = ∞
  · rw [renyiDiv_eq_top_of_measure_univ_eq_top β P hQtop]
    exact le_top
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  rcases eq_zero_or_neZero Q with rfl | hQ
  · simp
  rw [← renyiDiv_inv_measure_univ_smul α, ← renyiDiv_inv_measure_univ_smul β]
  rcases hα.eq_or_lt with rfl | hα
  · rcases h.eq_or_lt with rfl | hβ
    · rfl
    -- Let the smaller order decrease to `0`.
    refine le_of_tendsto (Measure.tendsto_renyiDiv_nhdsGT_zero _ _) ?_
    filter_upwards [Ioo_mem_nhdsGT hβ] with γ hγ
    exact renyiDiv_le_renyiDiv_of_pos hγ.1 hγ.2.le
  · exact renyiDiv_le_renyiDiv_of_pos hα h

/-- For probability measures, the Rényi divergence of order `α` with `0 ≤ α ≤ 1` is at most the
Kullback–Leibler divergence, including when the latter is infinite. -/
theorem renyiDiv_le_klDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : renyiDiv α P Q ≤ klDiv P Q :=
  (renyiDiv_le_renyiDiv_of_le hα₀ hα₁).trans_eq (renyiDiv_one P Q)

/-- For probability measures, relative entropy is at most the Rényi divergence of every order
`α ≥ 1`, even when relative entropy is infinite. -/
theorem klDiv_le_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) :
    klDiv P Q ≤ renyiDiv α P Q :=
  (renyiDiv_one P Q).symm.trans_le (renyiDiv_le_renyiDiv_of_le zero_le_one hα)

/-- The inequality need not be strict: the divergence of a conditional law `Q[|A]` from `Q` is the
same at all orders `α ≥ 0`. -/
example [IsFiniteMeasure Q] {A : Set X} (hA : MeasurableSet A) (hQA : Q A ≠ 0) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : renyiDiv α Q[|A] Q = renyiDiv β Q[|A] Q := by
  rw [renyiDiv_cond hA hQA hα, renyiDiv_cond hA hQA hβ]

/-- For the laws on two points with masses `1/2` and `1/4` at the first, the divergences of orders
`2` and `3` are `log (4/3) = 0.28768…` and `log (20/9) / 2 = 0.39925…`. -/
example {μ ν : Measure Bool} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ b, μ {b} = 2⁻¹) (hν₁ : ν {true} = 4⁻¹) (hν₀ : ν {false} = 3 / 4) :
    (renyiDiv 2 μ ν).toReal = Real.log (4 / 3) ∧
      (renyiDiv 3 μ ν).toReal = Real.log (20 / 9) / 2 := by
  have hdens (ρ : Measure Bool) : ρ = Measure.count.withDensity fun b ↦ ρ {b} := by
    rw [count_withDensity, ρ.sum_smul_dirac]
  have hfin {x y : ℝ≥0∞} (hx : x ≠ 0 ∧ x ≠ ∞) (hy : y ≠ 0 ∧ y ≠ ∞) (r s : ℝ) :
      x ^ r * y ^ s ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hx.1 hx.2)
      (ENNReal.rpow_ne_top_of_ne_zero hy.1 hy.2)
  have hH (α : ℝ) : (hellingerIntegral α μ ν).toReal =
      2⁻¹ ^ α * 4⁻¹ ^ (1 - α) + 2⁻¹ ^ α * (3 / 4) ^ (1 - α) := by
    rw [hellingerIntegral_eq_lintegral_of_eq_withDensity (hdens μ) (hdens ν)
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable,
      lintegral_count, tsum_fintype, Fintype.sum_bool, hμ, hμ, hν₁, hν₀,
      ENNReal.toReal_add (hfin (by simp) (by simp) _ _) (hfin (by simp) (by simp) _ _)]
    simp [← ENNReal.toReal_rpow]
  constructor
  · rw [toReal_renyiDiv zero_lt_two (by norm_num), hH]
    norm_num
  · rw [toReal_renyiDiv zero_lt_three (by norm_num), hH]
    norm_num

end TauCeti
