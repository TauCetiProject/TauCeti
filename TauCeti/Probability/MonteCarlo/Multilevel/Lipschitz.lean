/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.MonteCarlo.Multilevel.Budget

import TauCeti.MeasureTheory.Integral.Lipschitz

/-!
# Lipschitz functionals of strong approximations

Let the level outputs `Sl l` approximate a random variable `S` in mean square,
`E ‖S - Sl l‖² ≤ c h l`, and let `φ` be a `K`-Lipschitz functional. Then the bias of `φ (Sl l)`
and the second moments of the differences `φ (Sl l) - φ (Sl k)` are controlled by the mean square
errors, which is how a strong order of convergence of a discretization gives the bias and variance
rates of the multilevel Monte Carlo complexity theorem. With `h l = 2⁻ˡ` the rates are `α = 1/2`
and `β = 1`.

## Main results

* `TauCeti.lipschitz_level_bias_and_variance`: the bias is at most `K √(c h l)`, and
  `E (φ (Sl l) - φ (Sl k))² ≤ K² (√(c h l) + √(c h k))²`.
* `TauCeti.integral_lipschitz_succ_sub_sq_le`: for `h l = 2⁻ˡ`, the second moment of the level
  correction is at most `K² (√c)² (1 + √2)² 2^(-(l + 1))`.
* `TauCeti.exists_multilevel_sampleBudget_of_meanSquare_halving`: with level costs at most
  `c₃ 2ˡ`, mean square error `ε²` at cost `O(ε⁻² (log ε)²)`.

## References

* M. B. Giles, *Multilevel Monte Carlo methods*, Acta Numerica 24 (2015), 259–328, Section 5.1,
  p. 287.
* G. J. Lord, C. E. Powell and T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Lemma 8.46 and (8.93), p. 355, and Lemma 8.47, p. 356.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E]

/-- **Bias and coupled second moments of a Lipschitz functional.** If `φ` is `K`-Lipschitz and
the level outputs `Sl l` approximate `S` with `E ‖S - Sl l‖² ≤ c h l`, then the bias of `φ (Sl l)`
is at most `K √(c h l)`, and `E (φ (Sl l) - φ (Sl k))² ≤ K² (√(c h l) + √(c h k))²`. The levels are
indexed by an arbitrary type. -/
theorem lipschitz_level_bias_and_variance {ι : Type*}
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : E → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (S : Ω → E) (Sl : ι → Ω → E) (hS : AEStronglyMeasurable S P)
    (hSl : ∀ l, AEStronglyMeasurable (Sl l) P) (h : ι → ℝ) (c : ℝ)
    (herr : ∀ l, ∫⁻ ω, ‖S ω - Sl l ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (c * h l)) :
    (∀ l, |∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P| ≤ K * √(c * h l)) ∧
      ∀ l k, ∫ ω, (φ (Sl l ω) - φ (Sl k ω)) ^ 2 ∂P ≤
        (K : ℝ) ^ 2 * (√(c * h l) + √(c * h k)) ^ 2 :=
  ⟨fun l ↦ hφ.abs_integral_sub_le (herr l), fun l k ↦ hφ.integral_sub_sq_le
    ((hφ.continuous.comp_aestronglyMeasurable hS).sub
      (hφ.continuous.comp_aestronglyMeasurable (hSl k))) (herr l) (herr k)⟩

/-- The root of the mean square bound `c 2⁻ˡ` is `√c 2^(-l/2)`. -/
private theorem sqrt_mul_two_rpow_neg (c : ℝ) (l : ℕ) :
    √(c * (2 : ℝ) ^ (-(l : ℝ))) = √c * (2 : ℝ) ^ (-(1 / 2 : ℝ) * l) := by
  rw [Real.sqrt_mul' c (by positivity), Real.sqrt_eq_rpow ((2 : ℝ) ^ (-(l : ℝ))),
    ← Real.rpow_mul zero_le_two]
  congr 2
  ring

/-- The second moment of a level correction at mean square strong order one-half: if
`E ‖S - Sl l‖² ≤ c 2⁻ˡ`, then `E (φ (Sl (l + 1)) - φ (Sl l))² ≤ K² (√c)² (1 + √2)² 2^(-(l + 1))`
for a `K`-Lipschitz functional `φ`, provided `φ S - φ (Sl l)` is almost everywhere strongly
measurable. The constant is written with `(√c)²`, which is `max c 0`. -/
theorem integral_lipschitz_succ_sub_sq_le {P : Measure Ω} {φ : E → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {S : Ω → E} {Sl : ℕ → Ω → E} {l : ℕ}
    (hl : AEStronglyMeasurable (fun ω ↦ φ (S ω) - φ (Sl l ω)) P) {c : ℝ}
    (herr : ∀ l : ℕ, ∫⁻ ω, ‖S ω - Sl l ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (c * (2 : ℝ) ^ (-(l : ℝ)))) :
    ∫ ω, (φ (Sl (l + 1) ω) - φ (Sl l ω)) ^ 2 ∂P ≤
      (K : ℝ) ^ 2 * √c ^ 2 * (1 + √2) ^ 2 * (2 : ℝ) ^ (-1 * ((l + 1 : ℕ) : ℝ)) := by
  have h := hφ.integral_sub_sq_le hl (herr (l + 1)) (herr l)
  simp only [sqrt_mul_two_rpow_neg] at h
  refine h.trans_eq ?_
  set t := (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((l + 1 : ℕ) : ℝ)) with ht
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (l : ℝ)) = √2 * t := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℝ) ^ (-1 * ((l + 1 : ℕ) : ℝ)) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  ring

/-- **Multilevel complexity at mean square strong order one-half.** If `E ‖S - Sl l‖² ≤ c 2⁻ˡ`
and the level costs are at most `c₃ 2ˡ`, then for a Lipschitz functional `φ` the rates `α = 1/2`,
`β = γ = 1` of the multilevel complexity theorem hold, and mean square error `ε²` is reached at
cost `O(ε⁻² (log ε)²)`. No measurability is assumed: at a level `L` where `φ (Sl L) - φ S` is not
almost everywhere strongly measurable the bias integral is `0`, and that level alone gives the
cost `O(ε⁻²)`. -/
theorem exists_multilevel_sampleBudget_of_meanSquare_halving
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : E → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (S : Ω → E) (Sl : ℕ → Ω → E)
    (c c₃ : ℝ) (herr : ∀ l : ℕ, ∫⁻ ω, ‖S ω - Sl l ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (c * (2 : ℝ) ^ (-(l : ℝ))))
    (C : ℕ → ℝ) (hC : ∀ l : ℕ, C l ≤ c₃ * (2 : ℝ) ^ (l : ℝ)) :
    let V : ℕ → ℝ := fun l =>
      Var[fun ω => φ (Sl l ω) - (if l = 0 then 0 else φ (Sl (l - 1) ω)); P]
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        (∫ ω, (φ (Sl L ω) - φ (S ω)) ∂P) ^ 2 + ∑ l ∈ Finset.range (L + 1), V l / N l < ε ^ 2 ∧
        ∑ l ∈ Finset.range (L + 1), (N l : ℝ) * C l ≤ c₄ * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) := by
  intro V
  by_cases hG : ∀ l, AEStronglyMeasurable (fun ω ↦ φ (S ω) - φ (Sl l ω)) P
  · have hbias (l : ℕ) : |∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P| ≤
        K * √c * (2 : ℝ) ^ (-(1 / 2 : ℝ) * l) := by
      have h := hφ.abs_integral_sub_le (herr l)
      rwa [sqrt_mul_two_rpow_neg, ← mul_assoc] at h
    have hV (l : ℕ) : V l ≤
        max ((K : ℝ) ^ 2 * √c ^ 2 * (1 + √2) ^ 2) (V 0) * (2 : ℝ) ^ (-1 * (l : ℝ)) := by
      rcases l with _ | l
      · simp
      · have hm : AEStronglyMeasurable (fun ω ↦ φ (Sl (l + 1) ω) - φ (Sl l ω)) P :=
          ((hG l).sub (hG (l + 1))).congr (ae_of_all _ fun ω ↦ sub_sub_sub_cancel_left _ _ _)
        have hvar : V (l + 1) ≤ ∫ ω, (φ (Sl (l + 1) ω) - φ (Sl l ω)) ^ 2 ∂P := by
          simpa only [V, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Pi.pow_apply] using
            variance_le_expectation_sq hm
        exact (hvar.trans (integral_lipschitz_succ_sub_sq_le hφ (hG l) herr)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget
      (fun l ↦ ∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P) V C (α := 1 / 2) (β := 1) (γ := 1)
      one_pos one_pos (by norm_num) hbias hV (fun l ↦ by simpa only [one_mul] using hC l)
    exact ⟨c₄, hc₄, fun ε hε hεe ↦ by simpa only [lt_irrefl, ↓reduceIte] using h ε hε hεe⟩
  · rw [not_forall] at hG
    obtain ⟨L, hL⟩ := hG
    have h0 : ∫ ω, (φ (Sl L ω) - φ (S ω)) ∂P = 0 :=
      integral_non_aestronglyMeasurable fun h ↦
        hL (h.neg.congr (ae_of_all _ fun ω ↦ neg_sub _ _))
    obtain ⟨c₄, hc₄, h⟩ := exists_multilevel_sampleBudget_of_bias_eq_zero
      (fun l ↦ ∫ ω, (φ (Sl l ω) - φ (S ω)) ∂P) V C h0
    refine ⟨c₄, hc₄, fun ε hε hεe ↦ ?_⟩
    obtain ⟨N, hN, hmse, hcost⟩ :=
      h ε hε (hεe.le.trans (Real.exp_le_one_iff.mpr (by norm_num)))
    refine ⟨L, N, hN, hmse, hcost.trans (mul_le_mul_of_nonneg_left ?_ hc₄.le)⟩
    have hlog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε).mpr hεe
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)

end TauCeti
