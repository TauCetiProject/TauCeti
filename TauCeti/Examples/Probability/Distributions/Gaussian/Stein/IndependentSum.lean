/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.IndependentSum
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Checks for the `W₁` bound for sums of independent variables

Let `γ = gaussianReal 0 1`. The bound
`W₁(law of ∑ Xᵢ, γ) ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³` of
`TauCeti.Probability.wassersteinEDist_map_sum_le` is evaluated in two cases.

* `n ≥ 1` independent Rademacher signs scaled by `1/√n`: each summand has `E Xᵢ² = 1/n`,
  `E|Xᵢ| = 1/√n` and `E|Xᵢ|³ = 1/(n √n)`, so the bound is `3/√n`. One sign gives `3`, and nine
  signs scaled by `1/3` give `1`.
* A single standard normal variable: the distance is `0`, but the bound is
  `2 E|Z| + E|Z|³ = 4 √(2/π) > 3`, since `E|Z| = √(2/π)` and `E|Z|³ = 2 √(2/π)`. The bound does
  not vanish at the normal law.
-/

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SteinIndependentSum

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι]

/-- **Independent Rademacher signs.** For `n ≥ 1` independent signs `εᵢ`, the law of
`∑ εᵢ / √n` is within `3 / √n` of the standard normal law in `W₁`. -/
example [Nonempty ι] {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, ε i ω / √(Fintype.card ι)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(Fintype.card ι)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn : 0 < n := by simpa [hn_def] using Fintype.card_pos
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hint (g : ℝ → ℝ) (i : ι) : ∫ ω, g (ε i ω) ∂P = (g (-1) + g 1) / 2 := by
    rw [(hε i).integral_comp_rademacherMeasure]
    simp only [smul_eq_mul]
    ring
  have hs3 : √n ^ 3 = n * √n := by rw [pow_succ, Real.sq_sqrt hn.le]
  have h1 (i : ι) : ∫ ω, ε i ω / √n ∂P = 0 := by
    rw [hint (fun x => x / √n) i]
    ring
  have h2 (i : ι) : ∫ ω, (ε i ω / √n) ^ 2 ∂P = 1 / n := by
    rw [hint (fun x => (x / √n) ^ 2) i, div_pow, div_pow, neg_sq, Real.sq_sqrt hn.le]
    ring
  have h3 (i : ι) : ∫ ω, |ε i ω / √n| ∂P = 1 / √n := by
    rw [hint (fun x => |x / √n|) i]
    simp only [abs_div, abs_neg, abs_one, abs_of_pos hs]
    ring
  have h4 (i : ι) : ∫ ω, |ε i ω / √n| ^ 3 ∂P = 1 / (n * √n) := by
    rw [hint (fun x => |x / √n| ^ 3) i]
    simp only [abs_div, abs_neg, abs_one, abs_of_pos hs, div_pow, one_pow, hs3]
    ring
  have hX : ∀ i, MemLp (fun ω => ε i ω / √n) 3 P := fun i =>
    .of_bound ((hε i).aemeasurable.div_const _).aestronglyMeasurable (1 / √n)
      ((hε i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω => by
        rw [norm_div, hω, Real.norm_of_nonneg hs.le])
  have hvar : ∑ i, ∫ ω, (ε i ω / √n) ^ 2 ∂P = 1 := by
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
    field_simp
  refine (wassersteinEDist_map_sum_le (X := fun i ω => ε i ω / √n)
    (hindep.comp (fun _ x => x / √n) fun _ => measurable_id.div_const _) hX h1 hvar).trans_eq ?_
  simp only [h2, h3, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
  congr 1
  field_simp
  ring

/-- **The bound at the normal law.** For a single variable `Z` with law `γ`, the right side of
the bound is `4 √(2/π)`, which exceeds `3`, although `Z` has law `γ` and the distance is `0`. -/
example {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    2 * ∑ _i : Fin 1, (∫ ω, Z ω ^ 2 ∂P) * (∫ ω, |Z ω| ∂P) + ∑ _i : Fin 1, ∫ ω, |Z ω| ^ 3 ∂P =
      4 * √(2 / π) ∧ 3 < 4 * √(2 / π) := by
  have hint (g : ℝ → ℝ) (hg : Continuous g) : ∫ ω, g (Z ω) ∂P = ∫ x, g x ∂gaussianReal 0 1 := by
    simpa [Function.comp_def] using hZ.integral_comp hg.aestronglyMeasurable
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at this
    simpa [integral_id_gaussianReal] using this
  have h3 := integral_abs_pow_three_gaussianReal 1
  have h1 := integral_abs_gaussianReal 1
  simp only [NNReal.coe_one, mul_one] at h1 h3
  rw [hint _ (continuous_pow 2), hint _ continuous_abs, hint (fun x => |x| ^ 3) (by fun_prop), h1,
    h2, h3]
  refine ⟨by simp only [Finset.univ_unique, Finset.sum_singleton]; ring, ?_⟩
  -- `3 < 4 √(2/π)` amounts to `9/16 < 2/π`, that is `π < 32/9`
  have hπ : 9 / 16 < 2 / π := by
    rw [lt_div_iff₀ pi_pos]
    linarith [pi_lt_d2]
  have h34 : 3 / 4 < √(2 / π) := by
    rw [show (3 : ℝ) / 4 = √((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

end TauCeti.Examples.SteinIndependentSum
