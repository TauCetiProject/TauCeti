/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Subadditive
import Mathlib.Analysis.Subadditive
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Group.Convolution.Integrable

/-!
# The speed of a random walk

Let `μ` be a probability measure on a monoid `M`, the step law of the random walk that multiplies
its position on the right by independent steps of law `μ`. Started at the identity, its position
at time `n` has law the convolution power `μ^{*n} = μ.mconvolutionPower n`. A *length* is a
measurable function `ℓ : M → ℝ` with `ℓ ≥ 0` and `ℓ (x * y) ≤ ℓ x + ℓ y`, such as the word length
of a generating family of a group. The **speed** (rate of escape, drift) of the walk for `ℓ` is

`l(μ, ℓ) = inf_{n ≥ 1} E ℓ(X_n) / n = inf_{n ≥ 1} (∫ ℓ ∂μ^{*n}) / n`.

If `ℓ` is `μ`-integrable then, since `μ^{*(m+n)} = μ^{*m} ∗ₘ μ^{*n}`, the expected lengths
`E ℓ(X_n)` are finite and subadditive in `n`, so by Fekete's lemma `E ℓ(X_n) / n` converges to
`l(μ, ℓ)`, and `0 ≤ l(μ, ℓ) ≤ ∫ ℓ ∂μ`.

The subadditivity of the expected lengths comes from
`TauCeti.MeasureTheory.Group.Convolution.Subadditive`, and their integrability from
`TauCeti.MeasureTheory.Group.Convolution.Integrable`.

## Main definitions and results

* `MeasureTheory.Measure.walkSpeed`: the speed `l(μ, ℓ) = ⨅ n, E ℓ(X_{n+1}) / (n + 1)`.
* `MeasureTheory.Measure.tendsto_integral_div_walkSpeed`: `E ℓ(X_n) / n → l(μ, ℓ)`.
* `MeasureTheory.Measure.walkSpeed_le_div`, `MeasureTheory.Measure.le_walkSpeed_iff`: the speed is
  the greatest lower bound of `E ℓ(X_n) / n` over `n ≠ 0`.
* `MeasureTheory.Measure.walkSpeed_mul_le_integral`,
  `MeasureTheory.Measure.exists_integral_mconvolutionPower_le_mul_add`: linear bounds at every time
  `n`, namely `l(μ, ℓ) n ≤ E ℓ(X_n)`, and `E ℓ(X_n) ≤ η n + C` for each `η > l(μ, ℓ)`.
* `MeasureTheory.Measure.walkSpeed_nonneg`, `MeasureTheory.Measure.walkSpeed_le_integral`:
  `0 ≤ l(μ, ℓ) ≤ ∫ ℓ ∂μ`.
* `MeasureTheory.Measure.abs_integral_le_walkSpeed`: `|∫ φ ∂μ| ≤ l(μ, ℓ)` for every additive `φ`
  with `|φ| ≤ ℓ`, so a walk that drifts along an additive function has positive speed.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, p. 475, the paragraph before Theorem 14.9.
* PaperLib, `PaperLib/Probability/Ergodic/SublinearTracking.lean` in google-deepmind/formal-papers
  (commit `7f2553086`, Apache-2.0), is a prior formalization of these results:
  `MeasureTheory.subadditiveConstant_mulRandomWalk_nonneg`,
  `MeasureTheory.subadditiveConstant_mulRandomWalk_le_integral` and
  `MeasureTheory.tendsto_integral_abs_len_mulRandomWalk_div`. It works on the space of steps and
  proves convergence in `L¹`; here the limit of the expected lengths is proved directly on the
  convolution powers with Fekete's lemma.
-/

public section

open Filter Topology

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The **speed** `l(μ, ℓ) = inf_{n ≥ 1} (∫ ℓ ∂μ^{*n}) / n` of the random walk with step law `μ`
for a length `ℓ`, the expected value of `ℓ` at time `n` divided by `n`, minimized over `n ≥ 1`.
It is meant for a measurable, nonnegative, subadditive, `μ`-integrable `ℓ`, for which it is the
limit of `(∫ ℓ ∂μ^{*n}) / n` (`MeasureTheory.Measure.tendsto_integral_div_walkSpeed`); otherwise
the integrals may take the junk value `0` of a non-integrable function. -/
noncomputable def walkSpeed (μ : Measure M) (ℓ : M → ℝ) : ℝ :=
  ⨅ n : ℕ, (∫ x, ℓ x ∂μ.mconvolutionPower (n + 1)) / (n + 1)

theorem walkSpeed_def (μ : Measure M) (ℓ : M → ℝ) :
    μ.walkSpeed ℓ = ⨅ n : ℕ, (∫ x, ℓ x ∂μ.mconvolutionPower (n + 1)) / (n + 1) :=
  (rfl)

section Nonneg

variable {μ : Measure M} {ℓ : M → ℝ}

/-- For a nonnegative length the averaged expected lengths `(∫ ℓ ∂μ^{*n}) / n` are bounded
below. -/
private theorem bddBelow_range_integral_div (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    BddBelow (Set.range fun n : ℕ ↦ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (integral_nonneg hℓ0) n.cast_nonneg⟩

/-- For a nonnegative length, the speed is at most the expected length at every time `n ≠ 0`
divided by `n`. -/
theorem walkSpeed_le_div (hℓ0 : ∀ x, 0 ≤ ℓ x) {n : ℕ} (hn : n ≠ 0) :
    μ.walkSpeed ℓ ≤ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ]
  exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (integral_nonneg hℓ0) (by positivity)⟩ m

/-- For a nonnegative length, the expected length at every time `n` is at least `n` times the
speed. -/
theorem walkSpeed_mul_le_integral (hℓ0 : ∀ x, 0 ≤ ℓ x) (n : ℕ) :
    μ.walkSpeed ℓ * n ≤ ∫ x, ℓ x ∂μ.mconvolutionPower n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using integral_nonneg (μ := μ.mconvolutionPower 0) hℓ0
  · exact (le_div_iff₀ (Nat.cast_pos.2 hn)).1 (walkSpeed_le_div hℓ0 hn.ne')

/-- For a nonnegative length, `c` is at most the speed exactly when it is at most the expected
length at every time `n ≠ 0` divided by `n`. -/
theorem le_walkSpeed_iff (hℓ0 : ∀ x, 0 ≤ ℓ x) {c : ℝ} :
    c ≤ μ.walkSpeed ℓ ↔ ∀ n : ℕ, n ≠ 0 → c ≤ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n :=
  ⟨fun h _ hn ↦ h.trans (walkSpeed_le_div hℓ0 hn),
    fun h ↦ le_ciInf fun n ↦ by simpa only [Nat.cast_succ] using h (n + 1) n.succ_ne_zero⟩

/-- The speed for a nonnegative length is nonnegative. -/
theorem walkSpeed_nonneg (hℓ0 : ∀ x, 0 ≤ ℓ x) : 0 ≤ μ.walkSpeed ℓ :=
  (le_walkSpeed_iff hℓ0).2 fun n _ ↦ div_nonneg (integral_nonneg hℓ0) n.cast_nonneg

/-- For a nonnegative length, the speed is at most the expected length of one step. -/
theorem walkSpeed_le_integral [MeasurableMul₂ M] (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    μ.walkSpeed ℓ ≤ ∫ x, ℓ x ∂μ := by
  by_cases hμ : SFinite μ
  · simpa only [mconvolutionPower_one, Nat.cast_one, div_one] using
      walkSpeed_le_div (μ := μ) hℓ0 one_ne_zero
  · -- Otherwise `μ^{*1} = 0`, so the speed is at most `0`.
    refine (walkSpeed_le_div hℓ0 one_ne_zero).trans ?_
    rw [show μ.mconvolutionPower 1 = 0 from mconvolutionPower_succ_of_not_sfinite hμ 0,
      integral_zero_measure, zero_div]
    exact integral_nonneg hℓ0

/-- **The drift of an additive function bounds the speed from below.** Let `φ` be a measurable
function with `φ (x * y) = φ x + φ y` and `|φ| ≤ ℓ`, for a length `ℓ` integrable for the probability
measure (or zero measure) `μ`. Then the speed for `ℓ` is at least the absolute value of the mean
`∫ φ ∂μ`. -/
theorem abs_integral_le_walkSpeed [MeasurableMul₂ M] [IsZeroOrProbabilityMeasure μ]
    {φ : M → ℝ} (hℓm : Measurable ℓ) (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ)
    (hφm : Measurable φ) (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hφℓ : ∀ x, |φ x| ≤ ℓ x) :
    |∫ x, φ x ∂μ| ≤ μ.walkSpeed ℓ := by
  have hℓ0 (x : M) : 0 ≤ ℓ x := (abs_nonneg _).trans (hφℓ x)
  refine (le_walkSpeed_iff hℓ0).2 fun n hn ↦ ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [le_div_iff₀ hn', mul_comm]
  calc n * |∫ x, φ x ∂μ| = |∫ x, φ x ∂μ.mconvolutionPower n| := by
        rw [integral_mconvolutionPower_eq_mul hφm hφ
          (hint.mono' hφm.aestronglyMeasurable (ae_of_all _ hφℓ)), abs_mul, Nat.abs_cast]
    _ ≤ ∫ x, ℓ x ∂μ.mconvolutionPower n := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le
          (integrable_mconvolutionPower_of_le_add hℓm hℓ0 hℓ hint n) (ae_of_all _ hφℓ)

/-- **The speed of a random walk is a limit.** For a probability measure `μ` (or the zero
measure) and a measurable, nonnegative, subadditive, `μ`-integrable length `ℓ`, the expected length
at time `n` divided by `n` converges to the speed: `(∫ ℓ ∂μ^{*n}) / n → l(μ, ℓ)`. -/
theorem tendsto_integral_div_walkSpeed [MeasurableMul₂ M] [IsZeroOrProbabilityMeasure μ]
    (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hint : Integrable ℓ μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n) atTop
      (𝓝 (μ.walkSpeed ℓ)) := by
  -- Fekete's lemma for the subadditive expected lengths; its limit is the infimum over `n ≥ 1`.
  have hu : Subadditive fun n ↦ ∫ x, ℓ x ∂μ.mconvolutionPower n :=
    integral_mconvolutionPower_add_le hℓm hℓ0 hℓ hint
  have hbdd := bddBelow_range_integral_div (μ := μ) hℓ0
  have hlim := hu.tendsto_lim hbdd
  suffices hu.lim = μ.walkSpeed ℓ by rwa [this] at hlim
  refine le_antisymm ((le_walkSpeed_iff hℓ0).2 fun n hn ↦ hu.lim_le_div hbdd hn)
    (ge_of_tendsto hlim ?_)
  exact (eventually_ne_atTop 0).mono fun n hn ↦ walkSpeed_le_div hℓ0 hn

/-- For a probability measure `μ` (or the zero measure), a measurable, nonnegative, subadditive,
`μ`-integrable length `ℓ` and any rate `η` above the speed, the expected length at time `n` is at
most `η n` up to an additive constant: `∫ ℓ ∂μ^{*n} ≤ η n + C` for some `C` and every `n`. -/
theorem exists_integral_mconvolutionPower_le_mul_add [MeasurableMul₂ M]
    [IsZeroOrProbabilityMeasure μ] (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) {η : ℝ}
    (hη : μ.walkSpeed ℓ < η) :
    ∃ C, ∀ n : ℕ, ∫ x, ℓ x ∂μ.mconvolutionPower n ≤ η * n + C :=
  TauCeti.exists_le_mul_add_of_tendsto_div (tendsto_integral_div_walkSpeed hℓm hℓ0 hℓ hint) hη

end Nonneg

end MeasureTheory.Measure
