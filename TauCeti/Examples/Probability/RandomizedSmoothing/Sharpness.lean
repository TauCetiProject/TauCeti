/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.Sharpness

/-!
# Checks for the sharpness of the certified radius

For `pA = 3 / 4` and `pB = 1 / 4` two classes suffice: the slab classifier has these class
probabilities at `x`, the one-sided radius `σ Φ⁻¹ (3 / 4)` is certified, and beyond it the
second class is strictly more probable along the chosen direction. For `pA = 1 / 2` and
`pB = 1 / 4` three classes are needed, and for `pA = 2 / 5` and `pB = 1 / 10` seven, five of them
in the slab: the construction succeeds with that many classes and no classifier with one class
fewer meets the bounds.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- `pA = 3 / 4`, `pB = 1 / 4`: with two classes, the radius `σ Φ⁻¹ (3 / 4)` is certified, and
every point `x + s • u` with `s > σ Φ⁻¹ (3 / 4)` prefers the second class. -/
example {σ : ℝ} (hσ : 0 < σ) (x : E) {u : E} (hu : ‖u‖ = 1) :
    ∃ C : E → Fin 2, Measurable C ∧ classProb σ C 0 x = 3 / 4 ∧ classProb σ C 1 x = 1 / 4 ∧
      SmoothCertified σ C x 0 (σ * (gaussianReal 0 1).quantile (3 / 4)) ∧
      ∀ s : ℝ, σ * (gaussianReal 0 1).quantile (3 / 4) < s →
        classProb σ C 0 (x + s • u) < classProb σ C 1 (x + s • u) := by
  obtain ⟨C, hC, -, hs⟩ := exists_classifier_classProb_add_smul (ι := Fin 2) hσ.ne'
    (pA := 3 / 4) (pB := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (A := 0) (B := 1) (by decide) x hu
  have hq : (gaussianReal 0 1).quantile (1 / 4) = -(gaussianReal 0 1).quantile (3 / 4) := by
    rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num,
      quantile_gaussianReal_one_sub 0 1 ⟨by norm_num, by norm_num⟩]
    ring
  have h0 := hs 0
  simp only [zero_smul, add_zero, zero_div, sub_zero] at h0
  rw [cdf_quantile_gaussianReal 0 one_ne_zero ⟨by norm_num, by norm_num⟩,
    cdf_quantile_gaussianReal 0 one_ne_zero ⟨by norm_num, by norm_num⟩] at h0
  refine ⟨C, hC, h0.1, h0.2,
    smoothCertified_of_lower_bound hσ.le hC ⟨by norm_num, by norm_num⟩ h0.1.ge, fun s hs' => ?_⟩
  rw [(hs s).1, (hs s).2, hq]
  refine strictMono_cdf_gaussianReal 0 one_ne_zero ?_
  have : (gaussianReal 0 1).quantile (3 / 4) < s / σ := by
    rw [lt_div_iff₀ hσ]
    linarith
  linarith

/- `pA = 1 / 2`, `pB = 1 / 4`: three classes suffice, with Cohen's radius exact. -/
example [Nontrivial E] {σ : ℝ} (hσ : 0 < σ) (x : E) :
    ∃ C : E → Fin 3, Measurable C ∧ classProb σ C 0 x = 1 / 2 ∧ classProb σ C 1 x = 1 / 4 ∧
      (∀ c, c ≠ 0 → classProb σ C c x ≤ 1 / 4) ∧
      IsGreatest {R | SmoothCertified σ C x 0 R}
        (σ / 2 * ((gaussianReal 0 1).quantile (1 / 2) - (gaussianReal 0 1).quantile (1 / 4))) :=
  exists_classifier_isGreatest_smoothCertified hσ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) x

/- `pA = 1 / 2`, `pB = 1 / 4`: two classes cannot meet the bounds. -/
example {σ : ℝ} (x : E) :
    ¬ ∃ C : E → Fin 2, Measurable C ∧ classProb σ C 0 x = 1 / 2 ∧
      ∀ c, c ≠ 0 → classProb σ C c x ≤ 1 / 4 := by
  rintro ⟨C, hC, hA, hB⟩
  have := two_add_ceil_le_card_of_classProb_le hC (by norm_num) hA.le hB
  norm_num at this

/- `pA = 2 / 5`, `pB = 1 / 10`: the slab has `⌈(1 - 2 / 5 - 1 / 10) / (1 / 10)⌉₊ = 5`
pieces. -/
example : ⌈(1 - 2 / 5 - 1 / 10 : ℝ) / (1 / 10)⌉₊ = 5 := by
  norm_num

/- `pA = 2 / 5`, `pB = 1 / 10`: seven classes suffice, with Cohen's radius exact. -/
example [Nontrivial E] {σ : ℝ} (hσ : 0 < σ) (x : E) :
    ∃ C : E → Fin 7, Measurable C ∧ classProb σ C 0 x = 2 / 5 ∧ classProb σ C 1 x = 1 / 10 ∧
      (∀ c, c ≠ 0 → classProb σ C c x ≤ 1 / 10) ∧
      IsGreatest {R | SmoothCertified σ C x 0 R}
        (σ / 2 * ((gaussianReal 0 1).quantile (2 / 5) - (gaussianReal 0 1).quantile (1 / 10))) :=
  exists_classifier_isGreatest_smoothCertified hσ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) x

/- `pA = 2 / 5`, `pB = 1 / 10`: six classes cannot meet the bounds. -/
example {σ : ℝ} (x : E) :
    ¬ ∃ C : E → Fin 6, Measurable C ∧ classProb σ C 0 x = 2 / 5 ∧
      ∀ c, c ≠ 0 → classProb σ C c x ≤ 1 / 10 := by
  rintro ⟨C, hC, hA, hB⟩
  have := two_add_ceil_le_card_of_classProb_le hC (by norm_num) hA.le hB
  norm_num at this
