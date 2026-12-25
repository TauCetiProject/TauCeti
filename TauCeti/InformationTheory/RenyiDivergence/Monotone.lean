/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.RenyiDivergence.Limit

/-!
# Monotonicity of Rényi divergence in the order

For a probability measure `P` and a finite measure `Q`, the Rényi divergence `D_α(P ‖ Q)` is
nondecreasing in the order `α` on `(0, 1) ∪ (1, ∞)`. If `Q` is a probability measure too, the
divergences of order below one are at most the Kullback–Leibler divergence.

Write `H α` for the Hellinger integral of order `α`. Unless `P` and `Q` are mutually singular,
`log (H α)` is a convex function of the order on the set of real orders where `H α` is finite
(`TauCeti.convexOn_log_toReal_hellingerIntegral`). Since `H 1 = 1`, the quotient
`log (H α) / (α - 1)` is the slope of the secant of this function between `1` and `α`, and the
slopes of the secants of a convex function through a fixed point are nondecreasing. This treats
orders on the same side of one and on different sides alike.

## Main results

* `TauCeti.renyiDiv_le_renyiDiv_of_le`: `D_α(P ‖ Q) ≤ D_β(P ‖ Q)` for `0 ≤ α ≤ β` and `β ≠ 1`, for
  a probability measure `P` and a finite measure `Q`.
* `TauCeti.renyiDiv_le_klDiv`: `D_α(P ‖ Q) ≤ KL(P ‖ Q)` for `0 ≤ α ≤ 1` and probability measures.
  The bound `KL(P ‖ Q) ≤ D_β(P ‖ Q)` for `β > 1` is `TauCeti.klDiv_le_renyiDiv`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459v2, Theorem 3 and its proof, p. 6. The
  source takes both measures to be probability measures. It applies Jensen's inequality to a power
  of `dQ/dP` for two orders on the same side of `1` and compares orders across `1` through the
  Kullback–Leibler divergence; the convexity argument here replaces both steps.
-/

public section

open InformationTheory MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- **Monotonicity of the Rényi divergence in the order.** For a probability measure `P`, a finite
measure `Q` and orders `0 ≤ α ≤ β` with `β ≠ 1`, `D_α(P ‖ Q) ≤ D_β(P ‖ Q)`; the two orders may lie
on different sides of `1`. The order `β = 1` is excluded because `renyiDiv 1 P Q` is `0`, not the
Kullback–Leibler divergence; for the same reason the inequality is trivial for `α = 1`. -/
theorem renyiDiv_le_renyiDiv_of_le [IsProbabilityMeasure P] [IsFiniteMeasure Q] {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≠ 1) (h : α ≤ β) : renyiDiv α P Q ≤ renyiDiv β P Q := by
  rcases (hα.trans h).eq_or_lt with rfl | hβ₀
  · rw [le_antisymm h hα]
  by_cases htop : renyiDiv β P Q = ∞
  · exact htop ▸ le_top
  obtain ⟨hβne, hβtop⟩ := renyiDiv_ne_top_iff.mp htop
  have hPQ : ¬P ⟂ₘ Q := fun hsing ↦ htop (renyiDiv_eq_top_of_mutuallySingular hβ₀ hβ hsing)
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  have hconv := convexOn_log_toReal_hellingerIntegral hPQ
  -- `H 0 = Q univ` and `H β` are finite, hence so is `H α`.
  have hαtop := hconv.1.ordConnected.out (by simp) hβtop ⟨hα, h⟩
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      (hellingerIntegral_ne_zero_of_not_mutuallySingular hPQ α) hαtop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hβne hβtop]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using hconv.secant_mono (a := 1) (by simp) hαtop hβtop hα₁ hβ h

/-- For probability measures, the Rényi divergence of order `α` with `0 ≤ α ≤ 1` is at most the
Kullback–Leibler divergence, including when the latter is infinite. At the two endpoints
`renyiDiv α P Q` is `0`, so the content is in the orders `0 < α < 1`. -/
theorem renyiDiv_le_klDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : renyiDiv α P Q ≤ klDiv P Q := by
  rcases hα₁.eq_or_lt with rfl | hα₁
  · simp
  refine ge_of_tendsto tendsto_renyiDiv_nhdsLT_one ?_
  filter_upwards [Ioo_mem_nhdsLT hα₁] with β hβ
  exact renyiDiv_le_renyiDiv_of_le hα₀ hβ.2.ne hβ.1.le

/-- The inequality need not be strict: the divergence of a conditional law `Q[|A]` from `Q` is the
same at all orders `α > 0` with `α ≠ 1`. -/
example [IsFiniteMeasure Q] {A : Set X} (hA : MeasurableSet A) (hQA : Q A ≠ 0) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hβ₀ : 0 < β) (hβ₁ : β ≠ 1) :
    renyiDiv α Q[|A] Q = renyiDiv β Q[|A] Q := by
  rw [renyiDiv_cond hA hQA hα₀ hα₁, renyiDiv_cond hA hQA hβ₀ hβ₁]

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
  · rw [toReal_renyiDiv zero_le_two, hH]
    norm_num
  · rw [toReal_renyiDiv zero_le_three, hH]
    norm_num

end TauCeti
