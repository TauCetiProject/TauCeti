/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.PoissonBinomial.NormalApproximation
public import TauCeti.Probability.Distributions.Poisson.NormalApproximation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Checks for the size-bias normal approximation

The `W₁` bounds obtained from size-bias couplings are evaluated for two laws.

* Four independent Bernoulli variables with success probability `1/2`: the bound is
  `√(2/π) / 2 + 1`, below `7/5`. The bound `(1 + 2 p q) / √(n p q)` from the independence of the
  summands is `3/2` there.
* The Poisson law with rate `100`: the bound is `1/10`.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal

public section

namespace TauCeti.Examples.SteinSizeBias

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Four fair coins.** The standardised number of heads `∑ Bᵢ - 2` in four fair coin tosses is
within `7/5` of the standard normal law in `W₁`. -/
example {p : unitInterval} (hp : (p : ℝ) = 1 / 2) {B : Fin 4 → Ω → ℝ} (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, B i ω - 2) (gaussianReal 0 1) ≤
      ENNReal.ofReal (7 / 5) := by
  have h := wassersteinEDist_map_sum_bernoulli_const_le_sqrt_add (by rw [hp]; norm_num)
    (by rw [hp]; norm_num) hindep hB
  have h1 : (Fintype.card (Fin 4) : ℝ) * (p * (1 - p)) = 1 := by rw [hp]; norm_num
  have h2 : (p : ℝ) / (Fintype.card (Fin 4) * (1 - p)) = (1 / 2) ^ 2 := by rw [hp]; norm_num
  have h3 : (Fintype.card (Fin 4) : ℝ) * p = 2 := by rw [hp]; norm_num
  have hπ : √(2 / Real.pi) ≤ 4 / 5 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  simp only [h1, h2, h3, Real.sqrt_one, div_one, Real.sqrt_sq one_half_pos.le] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- **The Poisson law with rate `100`.** The law of `(X - 100) / 10` is within `1/10` of the
standard normal law in `W₁`. -/
example {r : ℝ≥0} (hr : (r : ℝ) = 100) {X : Ω → ℝ}
    (hX : HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) :
    wassersteinEDist 1 (P.map fun ω => (X ω - 100) / 10) (gaussianReal 0 1) ≤
      ENNReal.ofReal (1 / 10) := by
  have hr₀ : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  have h10 : √(r : ℝ) = 10 := by
    rw [hr, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := hX.wassersteinEDist_map_sub_div_sqrt_poissonMeasure_le hr₀
  rwa [h10, hr] at h

end TauCeti.Examples.SteinSizeBias
