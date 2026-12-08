/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.MonteCarlo

/-!
# Checks for Monte Carlo certification

An empty sample returns no certificate. A constant classifier has only hits for its own class,
and the all-successes lower bound gives a true certificate. At confidence level zero every
sample is rejected. A two-point sample on opposite sides of a halfspace checks that the hit
count counts the requested class, including the convention at the decision boundary.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

example {k : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin 0 → E)
    {α : ℝ} (hα : α < 1) :
    hitCount σ C x A ω = 0 ∧ cpLower α 0 (hitCount σ C x A ω) = 0 ∧
      certifyFailure α σ C x A 0 = ∅ := by
  simp [hα]

example {k N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (x : E) (A : Fin k) (ω : Fin N → E)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    hitCount σ (fun _ => A) x A ω = N ∧
      cpLower α N (hitCount σ (fun _ => A) x A ω) = α ^ ((1 : ℝ) / N) ∧
      SmoothCertified σ (fun _ => A) x A
        (σ * (gaussianReal 0 1).quantile (α ^ ((1 : ℝ) / N))) := by
  simp [cpLower_self hα₀ hα₁ hN, smoothCertified_const]

example {k N : ℕ} (σ : ℝ) (C : E → Fin k) (x : E) (A : Fin k) (ω : Fin N → E) :
    cpLower 0 N (hitCount σ C x A ω) = 0 ∧ certifyFailure 0 σ C x A N = ∅ := by
  simp [cpLower_eq_zero_of_nonpos le_rfl (hitCount_le σ C x A ω)]

end General

example : hitCount 1 (fun t : ℝ => if t ≤ 0 then (0 : Fin 2) else 1) 0 0
    ![-1, 1] = 1 := by
  rw [hitCount_eq_sum, Fin.sum_univ_two]
  norm_num [Set.indicator]

example : hitCount 1 (fun t : ℝ => if t ≤ 0 then (0 : Fin 2) else 1) 0 0
    ![-1, 0] = 2 := by
  rw [hitCount_eq_sum, Fin.sum_univ_two]
  norm_num [Set.indicator]

example : hitCount 1 (fun t : ℝ => if t ≤ 0 then (0 : Fin 2) else 1) 0 1
    ![-1, 0] = 0 := by
  rw [hitCount_eq_sum, Fin.sum_univ_two]
  norm_num [Set.indicator]
