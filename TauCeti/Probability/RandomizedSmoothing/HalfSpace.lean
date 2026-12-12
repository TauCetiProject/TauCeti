/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.CertifiedRadius

/-!
# Half-space classifiers

The *half-space classifier* with unit normal `u`, threshold `b` and classes `A ≠ B` returns `A`
on the closed half-space `{y | ⟪y, u⟫ ≤ b}` and `B` elsewhere. It is the model case of
randomized smoothing, where everything can be computed exactly. Write `Φ` for the standard
Gaussian cdf and `Φ⁻¹` for its quantile. At noise scale `σ ≠ 0` its class probabilities are

* `classProb σ C A x = Φ ((b - ⟪x, u⟫) / |σ|)`, the smoothing of the half-space indicator;
* `classProb σ C B x = Φ ((⟪x, u⟫ - b) / |σ|)`;
* zero for every other class.

So the probit of `P_A(x)` is `(b - ⟪x, u⟫) / |σ|`, and for `σ > 0` the one-sided certified radius
`σ Φ⁻¹ (P_A(x))`, computed from the exact class probability, is `b - ⟪x, u⟫`: the distance from
`x` to the decision boundary when `x` lies on the side of `A`. At every noise scale the smoothed
classifier is certified at `x` with class `A` and radius `R` exactly when
`R ≤ max (b - ⟪x, u⟫) 0`. Hence, for `σ > 0` and `⟪x, u⟫ ≤ b`, the one-sided radius of Cohen,
Rosenfeld and Kolter is the greatest certified radius, and it cannot be enlarged for half-space
classifiers.

## Main definitions

* `TauCeti.Probability.RandomizedSmoothing.halfSpaceClassifier`: the half-space classifier.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.classProb_halfSpaceClassifier_left` and
  `TauCeti.Probability.RandomizedSmoothing.classProb_halfSpaceClassifier_right`: the class
  probabilities in closed form.
* `TauCeti.Probability.RandomizedSmoothing.smoothCertified_halfSpaceClassifier_left_iff` and
  `TauCeti.Probability.RandomizedSmoothing.smoothCertified_halfSpaceClassifier_right_iff`: the
  exact certified radius of either class is the distance from `x` to the decision boundary when
  `x` lies on that class's side, and zero otherwise.
* `TauCeti.Probability.RandomizedSmoothing.isGreatest_smoothCertified_halfSpaceClassifier`: for
  `σ > 0` and `⟪x, u⟫ ≤ b`, the one-sided certified radius computed from the exact class
  probability is the greatest certified radius.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Appendix B, Propositions 3–5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The *half-space classifier* with normal `u` and threshold `b` returns the class `A` on the
closed half-space `{y | ⟪y, u⟫ ≤ b}` and the class `B` elsewhere. -/
def halfSpaceClassifier (u : E) (b : ℝ) (A B : ι) (y : E) : ι :=
  if ⟪y, u⟫ ≤ b then A else B

variable {u : E} {b : ℝ} {A B c : ι} {σ R : ℝ}

/-- The value of a half-space classifier. -/
theorem halfSpaceClassifier_apply (u : E) (b : ℝ) (A B : ι) (y : E) :
    halfSpaceClassifier u b A B y = if ⟪y, u⟫ ≤ b then A else B := (rfl)

/-- On the closed half-space, the half-space classifier returns its first class. -/
@[simp]
theorem halfSpaceClassifier_of_inner_le {y : E} (hy : ⟪y, u⟫ ≤ b) :
    halfSpaceClassifier u b A B y = A := by
  simp [halfSpaceClassifier_apply, hy]

/-- Off the closed half-space, the half-space classifier returns its second class. -/
@[simp]
theorem halfSpaceClassifier_of_lt_inner {y : E} (hy : b < ⟪y, u⟫) :
    halfSpaceClassifier u b A B y = B := by
  simp [halfSpaceClassifier_apply, hy.not_ge]

/-- A half-space classifier with distinct classes returns its first class exactly on the closed
half-space. -/
@[simp]
theorem halfSpaceClassifier_eq_left_iff (hAB : A ≠ B) {y : E} :
    halfSpaceClassifier u b A B y = A ↔ ⟪y, u⟫ ≤ b := by
  by_cases h : ⟪y, u⟫ ≤ b <;> simp [halfSpaceClassifier_apply, h, Ne.symm hAB]

/-- A half-space classifier with distinct classes returns its second class exactly off the closed
half-space. -/
@[simp]
theorem halfSpaceClassifier_eq_right_iff (hAB : A ≠ B) {y : E} :
    halfSpaceClassifier u b A B y = B ↔ b < ⟪y, u⟫ := by
  rcases le_or_gt ⟪y, u⟫ b with h | h
  · simp [h, h.not_gt, hAB]
  · simp [h]

/-- A half-space classifier is measurable. -/
@[fun_prop]
theorem measurable_halfSpaceClassifier [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] :
    Measurable (halfSpaceClassifier u b A B) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    measurable_const

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- A half-space classifier returns no class other than its two classes. -/
@[simp]
theorem classProb_halfSpaceClassifier_of_ne (hA : c ≠ A) (hB : c ≠ B) (σ : ℝ) (x : E) :
    classProb σ (halfSpaceClassifier u b A B) c x = 0 := by
  have : {z : E | halfSpaceClassifier u b A B (x + σ • z) = c} = ∅ := by
    ext z
    simp only [halfSpaceClassifier_apply, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    split_ifs
    exacts [Ne.symm hA, Ne.symm hB]
  rw [classProb_def, this, measureReal_empty]

/-- The exact radius of a classifier separated by a half-space: if every class other than `A`
and `B` has probability zero, `A` is strictly more probable than `B` strictly inside the closed
half-space `{y | ⟪y, u⟫ ≤ b}` with unit normal `u`, and `B` is strictly more probable than `A`
strictly outside it, then `A` is certified at `x` with radius `R` exactly when
`R ≤ max (b - ⟪x, u⟫) 0`. -/
private theorem smoothCertified_iff_of_classProb_lt {f : E → ι} (hu : ‖u‖ = 1) (hAB : A ≠ B)
    (hother : ∀ c, c ≠ A → c ≠ B → ∀ y, classProb σ f c y = 0)
    (hin : ∀ y : E, ⟪y, u⟫ < b → classProb σ f B y < classProb σ f A y)
    (hout : ∀ y : E, b < ⟪y, u⟫ → classProb σ f A y < classProb σ f B y) {x : E} :
    SmoothCertified σ f x A R ↔ R ≤ max (b - ⟪x, u⟫) 0 := by
  constructor
  · -- Beyond the radius, a point `x + s • u` strictly across the boundary lies in the ball.
    intro h
    by_contra! hR
    obtain ⟨s, hs, hsR⟩ := exists_between hR
    have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
    have hnorm : ‖s • u‖ < R := by rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg hs0.le]
    have hcross : b < ⟪x + s • u, u⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      linarith [le_max_left (b - ⟪x, u⟫) 0]
    exact (hout _ hcross).asymm (smoothCertified_iff.1 h _ hnorm B (Ne.symm hAB))
  · -- Inside the radius, every point of the ball lies strictly inside the half-space.
    intro hR
    refine smoothCertified_iff.2 fun δ hδ c hc => ?_
    have hδ' : ‖δ‖ < b - ⟪x, u⟫ := by
      rcases lt_max_iff.1 (hδ.trans_le hR) with h | h
      · exact h
      · exact absurd h (norm_nonneg δ).not_gt
    have hy : ⟪x + δ, u⟫ < b := by
      have := real_inner_le_norm δ u
      rw [hu, mul_one] at this
      rw [inner_add_left]
      linarith
    by_cases hcB : c = B
    · rw [hcB]
      exact hin _ hy
    · rw [hother c hc hcB]
      exact (classProb_nonneg σ _ B _).trans_lt (hin _ hy)

variable [BorelSpace E]

/-- At noise scale `σ ≠ 0`, a half-space classifier with unit normal returns its first class
`A` with probability `Φ ((b - ⟪x, u⟫) / |σ|)`. -/
theorem classProb_halfSpaceClassifier_left (hu : ‖u‖ = 1) (hσ : σ ≠ 0) (hAB : A ≠ B) (x : E) :
    classProb σ (halfSpaceClassifier u b A B) A x =
      cdf (gaussianReal 0 1) ((b - ⟪x, u⟫) / |σ|) := by
  have : {z : E | halfSpaceClassifier u b A B (x + σ • z) = A} = {z | ⟪x + σ • z, u⟫ ≤ b} :=
    Set.ext fun _ => halfSpaceClassifier_eq_left_iff hAB
  rw [classProb_def, this, measureReal_stdGaussian_setOf_inner_add_smul_le hu b hσ]

/-- At noise scale `σ ≠ 0`, a half-space classifier with unit normal returns its second class
`B` with probability `Φ ((⟪x, u⟫ - b) / |σ|)`. -/
theorem classProb_halfSpaceClassifier_right (hu : ‖u‖ = 1) (hσ : σ ≠ 0) (hAB : A ≠ B) (x : E) :
    classProb σ (halfSpaceClassifier u b A B) B x =
      cdf (gaussianReal 0 1) ((⟪x, u⟫ - b) / |σ|) := by
  have : {z : E | halfSpaceClassifier u b A B (x + σ • z) = B} = {z | ⟪x + σ • z, u⟫ ≤ b}ᶜ := by
    ext z
    simp [halfSpaceClassifier_eq_right_iff hAB]
  rw [classProb_def, this, probReal_compl_eq_one_sub (measurableSet_le (by fun_prop)
    measurable_const), measureReal_stdGaussian_setOf_inner_add_smul_le hu b hσ,
    ← cdf_gaussianReal_zero_one_neg, ← neg_div, neg_sub]

/-- At noise scale `σ ≠ 0`, the probit of the probability of the first class of a half-space
classifier with unit normal is the affine function `x ↦ (b - ⟪x, u⟫) / |σ|`. -/
theorem quantile_gaussianReal_classProb_halfSpaceClassifier_left (hu : ‖u‖ = 1) (hσ : σ ≠ 0)
    (hAB : A ≠ B) (x : E) :
    (gaussianReal 0 1).quantile (classProb σ (halfSpaceClassifier u b A B) A x) =
      (b - ⟪x, u⟫) / |σ| := by
  rw [classProb_halfSpaceClassifier_left hu hσ hAB, quantile_cdf_gaussianReal 0 one_ne_zero]

/-- At every noise scale, strictly inside the closed half-space the first class of a half-space
classifier with unit normal is strictly more probable than the second. -/
theorem classProb_halfSpaceClassifier_right_lt_left (hu : ‖u‖ = 1) (hAB : A ≠ B) {y : E}
    (hy : ⟪y, u⟫ < b) (σ : ℝ) :
    classProb σ (halfSpaceClassifier u b A B) B y <
      classProb σ (halfSpaceClassifier u b A B) A y := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [classProb_def, hy.le, hAB]
  rw [classProb_halfSpaceClassifier_left hu hσ hAB, classProb_halfSpaceClassifier_right hu hσ hAB]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (by linarith) (abs_pos.2 hσ))

/-- At every noise scale, off the closed half-space the second class of a half-space classifier
with unit normal is strictly more probable than the first. -/
theorem classProb_halfSpaceClassifier_left_lt_right (hu : ‖u‖ = 1) (hAB : A ≠ B) {y : E}
    (hy : b < ⟪y, u⟫) (σ : ℝ) :
    classProb σ (halfSpaceClassifier u b A B) A y <
      classProb σ (halfSpaceClassifier u b A B) B y := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [classProb_def, hy, Ne.symm hAB]
  rw [classProb_halfSpaceClassifier_left hu hσ hAB, classProb_halfSpaceClassifier_right hu hσ hAB]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (by linarith) (abs_pos.2 hσ))

/-- At noise scale `σ ≠ 0`, reflecting the unit normal and the threshold of a half-space
classifier and swapping its two classes leaves every class probability unchanged. -/
theorem classProb_halfSpaceClassifier_neg_neg (hu : ‖u‖ = 1) (hσ : σ ≠ 0) (A B c : ι) (x : E) :
    classProb σ (halfSpaceClassifier (-u) (-b) B A) c x =
      classProb σ (halfSpaceClassifier u b A B) c x := by
  rcases eq_or_ne A B with rfl | hAB
  · -- With a single class both classifiers are constant.
    simp only [classProb_def, halfSpaceClassifier_apply, ite_self]
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  by_cases hcA : c = A
  · subst hcA
    rw [classProb_halfSpaceClassifier_right hu' hσ (Ne.symm hAB),
      classProb_halfSpaceClassifier_left hu hσ hAB, inner_neg_right]
    ring_nf
  by_cases hcB : c = B
  · subst hcB
    rw [classProb_halfSpaceClassifier_left hu' hσ (Ne.symm hAB),
      classProb_halfSpaceClassifier_right hu hσ hAB, inner_neg_right]
    ring_nf
  rw [classProb_halfSpaceClassifier_of_ne hcB hcA, classProb_halfSpaceClassifier_of_ne hcA hcB]

/-- **The exact certified radius of a half-space classifier.** At every noise scale, the
smoothed half-space classifier with unit normal `u` is certified at `x` with its first class and
radius `R` exactly when `R ≤ max (b - ⟪x, u⟫) 0`: the largest certified radius is the distance
from `x` to the decision boundary when `x` lies in the closed half-space, and zero otherwise. -/
theorem smoothCertified_halfSpaceClassifier_left_iff (hu : ‖u‖ = 1) (hAB : A ≠ B) {x : E} :
    SmoothCertified σ (halfSpaceClassifier u b A B) x A R ↔ R ≤ max (b - ⟪x, u⟫) 0 :=
  smoothCertified_iff_of_classProb_lt hu hAB
    (fun _ hcA hcB y => classProb_halfSpaceClassifier_of_ne hcA hcB σ y)
    (fun _ hy => classProb_halfSpaceClassifier_right_lt_left hu hAB hy σ)
    (fun _ hy => classProb_halfSpaceClassifier_left_lt_right hu hAB hy σ)

/-- **The exact certified radius of the second class.** At every noise scale, the smoothed
half-space classifier with unit normal `u` is certified at `x` with its second class and radius
`R` exactly when `R ≤ max (⟪x, u⟫ - b) 0`: the largest certified radius is the distance from `x`
to the decision boundary when `x` lies off the closed half-space, and zero otherwise. -/
theorem smoothCertified_halfSpaceClassifier_right_iff (hu : ‖u‖ = 1) (hAB : A ≠ B) {x : E} :
    SmoothCertified σ (halfSpaceClassifier u b A B) x B R ↔ R ≤ max (⟪x, u⟫ - b) 0 := by
  -- The second class is the first class of the half-space with normal `-u` and threshold `-b`.
  have h := smoothCertified_iff_of_classProb_lt (u := -u) (b := -b) (σ := σ) (R := R) (x := x)
    (f := halfSpaceClassifier u b A B) (by rwa [norm_neg]) (Ne.symm hAB)
    (fun _ hcB hcA y => classProb_halfSpaceClassifier_of_ne hcA hcB σ y)
    (fun _ hy => classProb_halfSpaceClassifier_left_lt_right hu hAB
      (by rw [inner_neg_right] at hy; linarith) σ)
    (fun _ hy => classProb_halfSpaceClassifier_right_lt_left hu hAB
      (by rw [inner_neg_right] at hy; linarith) σ)
  rwa [inner_neg_right, neg_sub_neg] at h

/-- **The one-sided radius is sharp for half-space classifiers.** For `σ > 0` and `x` in the
closed half-space `{y | ⟪y, u⟫ ≤ b}` with unit normal `u`, the one-sided certified radius
`σ Φ⁻¹ (P_A(x))` of `smoothCertified_of_lower_bound`, computed from the exact probability `P_A(x)`
of the first class, is the greatest radius at which the smoothed half-space classifier is
certified at `x` with that class. This radius is `b - ⟪x, u⟫`. -/
theorem isGreatest_smoothCertified_halfSpaceClassifier (hu : ‖u‖ = 1) (hAB : A ≠ B)
    (hσ : 0 < σ) {x : E} (hx : ⟪x, u⟫ ≤ b) :
    IsGreatest {R | SmoothCertified σ (halfSpaceClassifier u b A B) x A R}
      (σ * (gaussianReal 0 1).quantile (classProb σ (halfSpaceClassifier u b A B) A x)) := by
  rw [quantile_gaussianReal_classProb_halfSpaceClassifier_left hu hσ.ne' hAB, abs_of_pos hσ,
    mul_div_cancel₀ _ hσ.ne']
  simp only [IsGreatest, upperBounds, mem_ofPred_eq,
    smoothCertified_halfSpaceClassifier_left_iff hu hAB, max_eq_left (sub_nonneg.2 hx)]
  exact ⟨le_rfl, fun _ h => h⟩

end TauCeti.Probability.RandomizedSmoothing
