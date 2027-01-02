/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.HeightMaximum
import TauCeti.Examples.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.ProductMeasure.AlmostEverywhere

/-!
# Examples: the maximum of the height process of a critical forest

Checks for `TauCeti.Probability.GaltonWatson.HeightMaximum`.

* For geometric offspring of parameter `½`, of mean `1` and variance `2`, the height process reaches
  `h` within `m` steps with probability at most `exp (1 - c h / √m)` for some `c > 0`.
* The hypotheses are needed. When every vertex has a child almost surely, the vertex `k` has height
  `k`, so the height process reaches `m` within `m` steps with probability `1` and no bound
  `exp (1 - c h / √m)` holds. This covers `δ₁`, of mean `1` and variance `0`, and
  `½ δ₁ + ½ δ₂`, of mean `3 / 2` and variance `1 / 4`.
* For geometric offspring of parameter `½`, the height rarely rises quickly at the scale `√n`.
* The submultiplicative inequality is an equality for `b = 0`.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti
open unitInterval (half)

namespace TauCeti.Examples.GaltonWatsonHeightMaximum

open KestenTree (oneOrTwo offspringMean_oneOrTwo)
open GaltonWatsonLocalLimit

example : ∃ c > (0 : ℝ), ∀ m h : ℕ,
    (infinitePi fun _ : ℕ ↦ geometricMeasure half).real {x | ∃ k ≤ m, h ≤ forestHeight x k} ≤
      Real.exp (1 - c * (h / √m)) :=
  exists_infinitePi_real_exists_le_forestHeight_le offspringMean_geometricMeasure_half
    (by rw [variance_geometricMeasure_half]; exact two_pos)

example {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > (0 : ℝ), ∀ n : ℕ, 0 < n →
    (infinitePi fun _ : ℕ ↦ geometricMeasure half).real {x | ∃ i k : ℕ, i ≤ (1 : ℝ) * n ∧
      k ≤ η * n ∧ forestHeight x i + ε * √n ≤ forestHeight x (i + k)} ≤ δ :=
  exists_infinitePi_real_exists_add_mul_sqrt_le_forestHeight_add_le
    offspringMean_geometricMeasure_half (by rw [variance_geometricMeasure_half]; exact two_pos) 1
    hε hδ

/-! ### The hypotheses are needed -/

variable {ν : Measure ℕ}

/-- If almost surely every vertex has a child, the height process reaches `m` within `m` steps with
probability `1`. -/
theorem infinitePi_real_exists_le_forestHeight_eq_one [IsProbabilityMeasure ν] (h0 : ν {0} = 0)
    (m : ℕ) :
    (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k ≤ m, m ≤ forestHeight x k} = 1 := by
  have hpos : ∀ᵐ x ∂infinitePi fun _ : ℕ ↦ ν, ∀ i, x i ≠ 0 :=
    TauCeti.MeasureTheory.Measure.ae_forall_eval_infinitePi fun _ ↦
      measure_eq_zero_iff_ae_notMem.1 h0
  have hone : ∀ᵐ x ∂infinitePi fun _ : ℕ ↦ ν, ∃ k ≤ m, m ≤ forestHeight x k :=
    hpos.mono fun x hx ↦ ⟨m, le_rfl, (forestHeight_eq_self_iff.2 fun i _ ↦ hx i).ge⟩
  rw [measureReal_congr (Filter.eventuallyEqSet_univ.2 hone), probReal_univ]

/-- If almost surely every vertex has a child, the exponential tail at the scale `√m` fails. -/
theorem not_exists_infinitePi_real_exists_le_forestHeight_le [IsProbabilityMeasure ν]
    (h0 : ν {0} = 0) :
    ¬∃ c > (0 : ℝ), ∀ m h : ℕ,
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k ≤ m, h ≤ forestHeight x k} ≤
        Real.exp (1 - c * (h / √m)) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 / c) ^ 2)
  have h1 := h m m
  rw [infinitePi_real_exists_le_forestHeight_eq_one h0, Real.div_sqrt, Real.one_le_exp_iff,
    sub_nonneg, ← le_div_iff₀' hc] at h1
  exact (Real.lt_sqrt (by positivity)).2 hm |>.not_ge h1

/-- For `δ₁`, of mean `1`, only the hypothesis on the variance fails. -/
example : (dirac 1 : Measure ℕ).offspringMean = 1 ∧ Var[fun k : ℕ ↦ (k : ℝ); dirac 1] = 0 ∧
    (dirac 1 : Measure ℕ) {0} = 0 := by
  simp [variance_dirac]

/-- For `½ δ₁ + ½ δ₂`, of variance `1 / 4`, only the hypothesis on the mean fails. -/
example : oneOrTwo.offspringMean = 3 / 2 ∧ Var[fun k : ℕ ↦ (k : ℝ); oneOrTwo] = 1 / 4 ∧
    oneOrTwo {0} = 0 := by
  refine ⟨offspringMean_oneOrTwo, ?_, ?_⟩
  · rw [TauCeti.Probability.variance_bernoulliMeasure]
    norm_num
  · simp [bernoulliMeasure_def]

/-! ### The submultiplicative inequality -/

example (m a : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, a + 0 ≤ forestHeight x k} =
      infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, a ≤ forestHeight x k} *
        infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k ≤ m, 0 ≤ forestHeight x k} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  have h : {x : ℕ → ℕ | ∃ k ≤ m, 0 ≤ forestHeight x k} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ ⟨0, m.zero_le, Nat.zero_le _⟩
  rw [h, measure_univ, mul_one, add_zero]

end TauCeti.Examples.GaltonWatsonHeightMaximum
