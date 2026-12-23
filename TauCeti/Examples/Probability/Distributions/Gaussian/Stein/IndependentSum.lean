/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.IndependentSum
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.PoissonBinomial.NormalApproximation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Checks for the `W₁` bound for sums of independent variables

Let `γ = gaussianReal 0 1`. The bound
`W₁(law of ∑ Xᵢ, γ) ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³` of
`TauCeti.Probability.wassersteinEDist_map_sum_le` is evaluated in three cases.

* `n ≥ 1` independent Rademacher signs scaled by `1/√n`: each summand has `E Xᵢ² = 1/n`,
  `E|Xᵢ| = 1/√n` and `E|Xᵢ|³ = 1/(n √n)`, so the bound is `3/√n`. One sign gives `3`, and nine
  signs scaled by `1/3` give `1`.
* Independent Bernoulli variables `Bᵢ` with a common success probability `p` and `q = 1 - p`,
  centred and scaled by `√(n p q)`: the bound is `(1 + 2 p q) / √(n p q)`
  (`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_const_le`). For `n = 4` and
  `p = 1/5` it is `33/20 = 1.65`, where the cruder bound
  `3 ∑ E|Xᵢ|³ = 3 (1 - 2 p q) / √(n p q)` of
  `TauCeti.Probability.wassersteinEDist_map_sum_le_three_mul` is `51/20 = 2.55`.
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
  have hs3 : √n ^ 3 = n * √n := by rw [pow_succ, Real.sq_sqrt hn.le]
  have h1 (i : ι) : ∫ ω, ε i ω / √n ∂P = 0 := by
    rw [integral_div, (hε i).integral_rademacherMeasure, zero_div]
  have h2 (i : ι) : ∫ ω, (ε i ω / √n) ^ 2 ∂P = 1 / n := by
    simp_rw [div_pow]
    rw [integral_div, (hε i).integral_pow_rademacherMeasure 2, Real.sq_sqrt hn.le]
    simp
  -- each scaled sign has absolute value `1 / √n` almost surely
  have habs (i : ι) : ∀ᵐ ω ∂P, |ε i ω / √n| = 1 / √n :=
    (hε i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω => by
      rw [abs_div, ← Real.norm_eq_abs, hω, abs_of_pos hs]
  have h3 (i : ι) : ∫ ω, |ε i ω / √n| ∂P = 1 / √n := integral_eq_const (habs i)
  have h4 (i : ι) : ∫ ω, |ε i ω / √n| ^ 3 ∂P = 1 / (n * √n) := by
    rw [integral_eq_const ((habs i).mono fun ω hω => congrArg (· ^ 3) hω), div_pow, one_pow,
      hs3]
  have hX : ∀ i, MemLp (fun ω => ε i ω / √n) 3 P := fun i =>
    .of_bound ((hε i).aemeasurable.div_const _).aestronglyMeasurable (1 / √n)
      ((habs i).mono fun ω hω => ((Real.norm_eq_abs _).trans hω).le)
  have hvar : ∑ i, ∫ ω, (ε i ω / √n) ^ 2 ∂P = 1 := by
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
    field_simp
  refine (wassersteinEDist_map_sum_le (X := fun i ω => ε i ω / √n)
    (hindep.comp (fun _ x => x / √n) fun _ => measurable_id.div_const _) hX h1 hvar).trans_eq ?_
  simp only [h2, h3, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
  congr 1
  field_simp
  ring

omit [IsProbabilityMeasure P] in
/-- **Four centred Bernoulli variables with `p = 1/5`.** Here `n p q = 16/25`, so the
standardised sum is `(∑ Bᵢ - 4/5) · 5/4`, and its law is within `33/20 = 1.65` of the standard
normal law in `W₁`. -/
example {B : Fin 4 → Ω → ℝ} (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, ⟨1 / 5, by norm_num, by norm_num⟩) P) :
    wassersteinEDist 1 (P.map fun ω => (∑ i, B i ω - 4 / 5) * (5 / 4)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (33 / 20) := by
  have h := wassersteinEDist_map_sum_bernoulli_const_le (by norm_num) (by norm_num)
    hindep hB
  have hs : √(((4 : ℕ) : ℝ) * (1 / 5 * (1 - 1 / 5))) = 4 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [Fintype.card_fin, hs] at h
  convert h using 2
  · congr 1
    ext ω
    norm_num
    ring
  · norm_num

/-- **The bound at the normal law.** For a single variable `Z` with law `γ`, the right side of
the bound is `4 √(2/π)`, which exceeds `3`, although `Z` has law `γ` and the distance is `0`. -/
example {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    2 * ∑ _i : Fin 1, (∫ ω, Z ω ^ 2 ∂P) * (∫ ω, |Z ω| ∂P) + ∑ _i : Fin 1, ∫ ω, |Z ω| ^ 3 ∂P =
      4 * √(2 / π) ∧ 3 < 4 * √(2 / π) := by
  have h1 : ∫ ω, |Z ω| ∂P = √(2 / π) := by simpa using hZ.integral_abs_sub_gaussianReal
  have h2 : ∫ ω, Z ω ^ 2 ∂P = 1 := by simpa using hZ.integral_sq_gaussianReal
  have h3 : ∫ ω, |Z ω| ^ 3 ∂P = 2 * √(2 / π) := by
    rw [← Function.comp_def (f := fun x : ℝ => |x| ^ 3), hZ.integral_comp (by fun_prop),
      integral_abs_pow_three_gaussianReal]
    simp
  rw [h1, h2, h3]
  refine ⟨by simp only [Finset.univ_unique, Finset.sum_singleton]; ring, ?_⟩
  -- `3 < 4 √(2/π)` amounts to `9/16 < 2/π`, that is `π < 32/9`
  have hπ : 9 / 16 < 2 / π := by
    rw [lt_div_iff₀ pi_pos]
    linarith [pi_lt_d2]
  have h34 : 3 / 4 < √(2 / π) := Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

end TauCeti.Examples.SteinIndependentSum
