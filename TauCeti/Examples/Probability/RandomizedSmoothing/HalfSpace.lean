/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.HalfSpace

/-!
# Checks for half-space classifiers

On `EuclideanSpace ℝ (Fin 1)`, the classifier returning `A` exactly when `x 0 ≤ 0` is certified
at a point with `x 0 < 0` exactly up to the radius `-x 0`, at every noise scale. On the decision
boundary the first class has probability `1 / 2` at every noise scale `σ ≠ 0`, and no positive
radius is certified there at any noise scale. Reflecting the normal and the threshold of a
half-space classifier swaps its two classes and leaves the certified radius unchanged, and the
second class is certified exactly up to the distance to the boundary on its own side.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

namespace TauCeti.Examples.RandomizedSmoothingHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/- On `EuclideanSpace ℝ (Fin 1)`, the classifier returning `A` exactly when `x 0 ≤ 0` is certified
at `x` with `x 0 < 0` exactly up to the radius `-x 0`, for every `σ`. -/
example {k : ℕ} {A B : Fin k} (hAB : A ≠ B) (σ : ℝ) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 < 0) (R : ℝ) :
    SmoothCertified σ (fun y : EuclideanSpace ℝ (Fin 1) => if y 0 ≤ 0 then A else B) x A R ↔
      R ≤ -x 0 := by
  have hC : (fun y : EuclideanSpace ℝ (Fin 1) => if y 0 ≤ 0 then A else B) =
      halfSpaceClassifier (EuclideanSpace.single 0 1) 0 A B := by
    ext y
    simp [halfSpaceClassifier_apply]
  rw [hC, smoothCertified_halfSpaceClassifier_left_iff (by simp) hAB,
    EuclideanSpace.inner_single_right, max_eq_left (by simp; linarith)]
  simp

/- On the decision boundary the first class has probability `1 / 2` at every noise scale
`σ ≠ 0`. -/
example {u : E} (hu : ‖u‖ = 1) {b σ : ℝ} (hσ : σ ≠ 0) {A B : ι} (hAB : A ≠ B) {x : E}
    (hx : ⟪x, u⟫ = b) :
    classProb σ (halfSpaceClassifier u b A B) A x = 1 / 2 := by
  rw [classProb_halfSpaceClassifier_left hu hσ hAB, hx, sub_self, zero_div]
  exact cdf_gaussianReal_self 0 one_ne_zero

/- On the decision boundary no positive radius is certified, at any noise scale. -/
example {u : E} (hu : ‖u‖ = 1) {b σ : ℝ} {A B : ι} (hAB : A ≠ B) {x : E}
    (hx : ⟪x, u⟫ = b) {R : ℝ} (hR : 0 < R) :
    ¬ SmoothCertified σ (halfSpaceClassifier u b A B) x A R := by
  rw [smoothCertified_halfSpaceClassifier_left_iff hu hAB, hx, sub_self, max_self]
  exact hR.not_ge

/- Reflecting the normal and the threshold swaps the two classes and leaves the radius unchanged:
at every noise scale, the reflected classifier certifies its first class `A` exactly where the
original certifies its second class `B`, with the same radii. -/
example {u : E} (hu : ‖u‖ = 1) {b σ : ℝ} {A B : ι} (hAB : A ≠ B) {x : E} (R : ℝ) :
    SmoothCertified σ (halfSpaceClassifier (-u) (-b) A B) x A R ↔
      SmoothCertified σ (halfSpaceClassifier u b A B) x B R := by
  rw [smoothCertified_halfSpaceClassifier_left_iff (by rwa [norm_neg]) hAB,
    smoothCertified_halfSpaceClassifier_right_iff hu hAB, inner_neg_right, neg_sub_neg]

/- Reflecting the normal and the threshold and also swapping the two classes leaves every class
probability unchanged at every noise scale `σ ≠ 0`. -/
example {u : E} (hu : ‖u‖ = 1) {b σ : ℝ} (hσ : σ ≠ 0) {A B c : ι} {x : E} :
    classProb σ (halfSpaceClassifier (-u) (-b) B A) c x =
      classProb σ (halfSpaceClassifier u b A B) c x :=
  classProb_halfSpaceClassifier_neg_neg hu hσ A B c x

/- The second class is certified at a point on its side exactly up to the distance `⟪x, u⟫ - b`
to the boundary. -/
example {u : E} (hu : ‖u‖ = 1) {b σ : ℝ} {A B : ι} (hAB : A ≠ B) {x : E}
    (hx : b ≤ ⟪x, u⟫) (R : ℝ) :
    SmoothCertified σ (halfSpaceClassifier u b A B) x B R ↔ R ≤ ⟪x, u⟫ - b := by
  rw [smoothCertified_halfSpaceClassifier_right_iff hu hAB, max_eq_left (sub_nonneg.2 hx)]

end TauCeti.Examples.RandomizedSmoothingHalfSpace
