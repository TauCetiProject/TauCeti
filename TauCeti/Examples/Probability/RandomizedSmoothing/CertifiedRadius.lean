/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.CertifiedRadius

/-!
# Checks for the certified radius

A constant classifier has class probabilities one and zero and is certified at every radius, as
is every classifier with a single class. At a tie between two classes no positive radius is
certified. Equal bounds `pA = pB` give radius zero, and the bounds `pA = 9 / 10`, `pB = 1 / 10`
give the one-sided radius `σ Φ⁻¹ (9 / 10)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- A constant classifier: `P_A ≡ 1`, `P_c ≡ 0` for `c ≠ A`, and certification at every radius. -/
example {k : ℕ} (σ : ℝ) (A c : Fin k) (hc : c ≠ A) (x : E) (R : ℝ) :
    classProb σ (fun _ => A) A x = 1 ∧ classProb σ (fun _ => A) c x = 0 ∧
      SmoothCertified σ (fun _ => A) x A R :=
  ⟨by simp, by simp [Ne.symm hc], smoothCertified_const⟩

/- With a single class there is no competing class, so every radius is certified. -/
example (σ : ℝ) (C : E → Fin 1) (x : E) (A : Fin 1) (R : ℝ) : SmoothCertified σ C x A R :=
  smoothCertified_of_subsingleton

/- At a tie `P_A(x) = P_B(x) = 1 / 2` no positive radius is certified. -/
example {k : ℕ} {σ : ℝ} {C : E → Fin k} {x : E} {A B : Fin k} (hAB : B ≠ A)
    (hA : classProb σ C A x = 1 / 2) (hB : classProb σ C B x = 1 / 2) {R : ℝ} (hR : 0 < R) :
    ¬ SmoothCertified σ C x A R := fun h => by
  have := h.classProb_lt hR hAB
  linarith

/- Over two classes the class probabilities are complementary. -/
example {σ : ℝ} {C : E → Fin 2} (hC : Measurable C) (x : E) :
    classProb σ C 0 x + classProb σ C 1 x = 1 := by
  simpa using sum_classProb hC σ x

/- Equal bounds `pA = pB` give the radius zero. -/
example (σ p : ℝ) : σ / 2 * ((gaussianReal 0 1).quantile p - (gaussianReal 0 1).quantile p) = 0 :=
  by simp

/- The bounds `pA = 9 / 10` and `pB = 1 / 10` give the one-sided radius `σ Φ⁻¹ (9 / 10)`. -/
example (σ : ℝ) :
    σ / 2 * ((gaussianReal 0 1).quantile (9 / 10) - (gaussianReal 0 1).quantile (1 / 10)) =
      σ * (gaussianReal 0 1).quantile (9 / 10) := by
  rw [show (1 / 10 : ℝ) = 1 - 9 / 10 by norm_num,
    quantile_gaussianReal_one_sub 0 1 ⟨by norm_num, by norm_num⟩]
  ring

/- Cohen's theorem with the bounds `9 / 10` and `1 / 10` certifies the radius `σ Φ⁻¹ (9 / 10)`. -/
example {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {C : E → Fin k} (hC : Measurable C) {x : E} {A : Fin k}
    (hA : 9 / 10 ≤ classProb σ C A x) (hB : ∀ c, c ≠ A → classProb σ C c x ≤ 1 / 10) :
    SmoothCertified σ C x A (σ * (gaussianReal 0 1).quantile (9 / 10)) := by
  have h := smoothCertified_of_bounds hσ hC ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    hA hB
  rwa [show (1 / 10 : ℝ) = 1 - 9 / 10 by norm_num,
    quantile_gaussianReal_one_sub 0 1 ⟨by norm_num, by norm_num⟩,
    show σ / 2 * ((gaussianReal 0 1).quantile (9 / 10) -
        (2 * 0 - (gaussianReal 0 1).quantile (9 / 10))) =
      σ * (gaussianReal 0 1).quantile (9 / 10) by ring] at h
