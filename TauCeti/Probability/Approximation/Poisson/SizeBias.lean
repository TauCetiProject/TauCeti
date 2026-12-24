/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Stein.Basic

/-!
# Poisson approximation by size-bias couplings

A random variable `Wˢ` is a *size-bias coupling* of a count `W` with mean `λ` when
`E[W f(W)] = λ E[f(Wˢ)]` for every bounded `f : ℕ → ℝ`. When `λ > 0` this says exactly that the
law of `Wˢ` is the size-biased law of `W`, and the Poisson law is the law whose size-biased law is
that of `W + 1`. This file proves that the law of `W` is close to
the Poisson law `Po(λ)` when a size-bias coupling can be built close to `W + 1`:

  `tvDist (law of W) Po(λ) ≤ 2 (1 - e^(-λ)) E|W + 1 - Wˢ|`.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`; hence the factor `2`. Ross states the bound for half this distance with `min(1, λ)` in
place of `1 - e^(-λ)`; the sharper factor comes from the increment bound
`TauCeti.Probability.abs_poissonSteinSolution_succ_sub_le`. The mean `λ` is not a separate
hypothesis: the coupling identity for `f = 1` says that it is the integral of `W`, and at `λ = 0`
the identity for `f(k) = 1 / k` forces `W = 0` almost surely, where both sides vanish.

## Main statements

* `TauCeti.Probability.tvDist_le_of_sizeBias`: the size-bias bound for Poisson approximation.

## Implementation notes

For `A ⊆ ℕ` and the Stein solution `f = TauCeti.Probability.poissonSteinSolution λ A`, the
difference `P(W ∈ A) - Po(λ)(A)` is `E[λ f(W + 1) - W f(W)]`, which the coupling identity turns
into `λ E[f(W + 1) - f(Wˢ)]`. The Lipschitz bound
`TauCeti.Probability.abs_poissonSteinSolution_sub_le` bounds it by `(1 - e^(-λ)) E|W + 1 - Wˢ|`.
The coupling identity applies to `f` because the Stein solution is bounded
(`TauCeti.Probability.exists_abs_poissonSteinSolution_le`).

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Definition 3.7 and Theorem 4.10.
* A. D. Barbour, L. Holst and S. Janson, *Poisson Approximation*, Oxford University Press, 1992.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W Ws : Ω → ℕ} {r : ℝ≥0}

/-- Under a size-bias coupling of rate `0`, the count vanishes almost surely: the coupling
identity for `f(k) = 1 / k` says that `P(W ≠ 0) = 0`. -/
private theorem ae_eq_zero_of_sizeBias [IsFiniteMeasure P] (hW : AEMeasurable W P)
    (hbias : ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
      ∫ ω, (W ω : ℝ) * f (W ω) ∂P = (0 : ℝ≥0) * ∫ ω, f (Ws ω) ∂P) :
    ∀ᵐ ω ∂P, W ω = 0 := by
  have hb : ∃ C, ∀ k : ℕ, |((k : ℝ))⁻¹| ≤ C := ⟨1, fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [abs_inv, Nat.abs_cast]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hk)⟩
  have hpt : ∀ ω, (W ω : ℝ) * ((W ω : ℝ))⁻¹ = if W ω = 0 then 0 else 1 := fun ω ↦ by
    split_ifs with h
    · simp [h]
    · exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 h)
  have hint : Integrable (fun ω ↦ (W ω : ℝ) * ((W ω : ℝ))⁻¹) P :=
    .of_bound ((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ) * (k : ℝ)⁻¹)).comp_aemeasurable
      hW).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, hpt]
        split_ifs <;> norm_num)
  have h0 := hbias (fun k ↦ (k : ℝ)⁻¹) hb
  rw [NNReal.coe_zero, zero_mul] at h0
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ by rw [hpt]; split_ifs <;> norm_num)
    hint).1 h0] with ω hω
  by_contra h
  simp only [Pi.zero_apply, hpt, h, ↓reduceIte] at hω
  exact one_ne_zero hω

/-- Under a size-bias coupling of positive rate `λ`, the count is integrable: by the coupling
identity for `f = 1` its integral is `λ ≠ 0`. -/
private theorem integrable_of_sizeBias [IsProbabilityMeasure P] (hr : 0 < r)
    (hbias : ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
      ∫ ω, (W ω : ℝ) * f (W ω) ∂P = r * ∫ ω, f (Ws ω) ∂P) :
    Integrable (fun ω ↦ (W ω : ℝ)) P := by
  refine .of_integral_ne_zero ?_
  have h1 := hbias (fun _ ↦ 1) ⟨1, fun _ ↦ by simp⟩
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
  rw [h1]
  exact_mod_cast hr.ne'

/-- The Stein estimate behind the size-bias bound: for every `A ⊆ ℕ`,
`P(W ∈ A) ≤ Po(λ)(A) + (1 - e^(-λ)) E|W + 1 - Wˢ|` at positive rate `λ`. -/
private theorem map_real_le_of_sizeBias [IsProbabilityMeasure P] (hW : AEMeasurable W P)
    (hWs : AEMeasurable Ws P) (hr : 0 < r)
    (hbias : ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
      ∫ ω, (W ω : ℝ) * f (W ω) ∂P = r * ∫ ω, f (Ws ω) ∂P)
    (hint : Integrable (fun ω ↦ (W ω : ℝ) + 1 - Ws ω) P) (A : Set ℕ) :
    (P.map W).real A ≤ (poissonMeasure r).real A +
      (1 - Real.exp (-(r : ℝ))) * ∫ ω, |(W ω : ℝ) + 1 - Ws ω| ∂P := by
  set f := poissonSteinSolution r A
  have hfb := exists_abs_poissonSteinSolution_le r A
  obtain ⟨C, hC⟩ := id hfb
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hWi := integrable_of_sizeBias hr hbias
  have hf1 : Integrable (fun ω ↦ f (W ω + 1)) P :=
    .of_bound ((measurable_from_nat (f := fun k ↦ f (k + 1))).comp_aemeasurable
      hW).aestronglyMeasurable C (.of_forall fun ω ↦ hC (W ω + 1))
  have hfs : Integrable (fun ω ↦ f (Ws ω)) P :=
    .of_bound (measurable_from_nat.comp_aemeasurable hWs).aestronglyMeasurable C
      (.of_forall fun ω ↦ hC (Ws ω))
  have hWf : Integrable (fun ω ↦ (W ω : ℝ) * f (W ω)) P := by
    refine (hWi.mul_const C).mono'
      ((measurable_from_nat (f := fun k ↦ (k : ℝ) * f k)).comp_aemeasurable hW).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC (W ω)) (Nat.cast_nonneg _)
  -- `P(W ∈ A) - Po(λ)(A) = E[λ f(W + 1) - W f(W)] = λ E[f(W + 1) - f(Wˢ)]`.
  have hlaw : (P.map W).real A - (poissonMeasure r).real A =
      r * ∫ ω, (f (W ω + 1) - f (Ws ω)) ∂P := by
    have hind : (P.map W).real A = ∫ ω, A.indicator (1 : ℕ → ℝ) (W ω) ∂P := by
      rw [← integral_map hW (measurable_from_nat.aestronglyMeasurable),
        integral_indicator_one .of_discrete]
    have hstein : ∀ ω, A.indicator (1 : ℕ → ℝ) (W ω) =
        r * f (W ω + 1) - W ω * f (W ω) + (poissonMeasure r).real A := fun ω ↦ by
      rw [poissonSteinSolution_stein hr]
      ring
    have hsub : Integrable (fun ω ↦ r * f (W ω + 1) - W ω * f (W ω)) P :=
      (hf1.const_mul _).sub hWf
    rw [hind, integral_congr_ae (.of_forall hstein), integral_add hsub
      (integrable_const _), integral_sub (hf1.const_mul _) hWf, integral_const_mul, hbias f hfb,
      integral_sub hf1 hfs, integral_const, probReal_univ, one_smul]
    ring
  have hbound : r * ∫ ω, (f (W ω + 1) - f (Ws ω)) ∂P ≤
      (1 - Real.exp (-(r : ℝ))) * ∫ ω, |(W ω : ℝ) + 1 - Ws ω| ∂P := by
    calc r * ∫ ω, (f (W ω + 1) - f (Ws ω)) ∂P
        ≤ r * ∫ ω, (1 - Real.exp (-(r : ℝ))) / r * |(W ω : ℝ) + 1 - Ws ω| ∂P := by
          refine mul_le_mul_of_nonneg_left ((integral_mono (hf1.sub hfs)
            (hint.abs.const_mul _) fun ω ↦ ?_)) r.coe_nonneg
          have h := abs_poissonSteinSolution_sub_le r A (W ω + 1) (Ws ω)
          push_cast at h
          exact (le_abs_self _).trans h
      _ = (1 - Real.exp (-(r : ℝ))) * ∫ ω, |(W ω : ℝ) + 1 - Ws ω| ∂P := by
          rw [integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ hr']
  linarith

/-- **Poisson approximation by a size-bias coupling.** Let `W` and `Wˢ` be counts on a probability
space, `W` almost everywhere measurable, such that `E[W f(W)] = λ E[f(Wˢ)]` for every bounded
`f : ℕ → ℝ` and such that `W + 1 - Wˢ` is integrable. Then the law of `W` is within
`2 (1 - e^(-λ)) E|W + 1 - Wˢ|` of the Poisson law `Po(λ)` in total variation. (The identity
for `f = 1` makes `λ` the mean of `W`.) -/
theorem tvDist_le_of_sizeBias [IsProbabilityMeasure P] (hW : AEMeasurable W P)
    (hbias : ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
      ∫ ω, (W ω : ℝ) * f (W ω) ∂P = r * ∫ ω, f (Ws ω) ∂P)
    (hint : Integrable (fun ω ↦ (W ω : ℝ) + 1 - Ws ω) P) :
    tvDist (P.map W) (poissonMeasure r) ≤
      2 * (1 - Real.exp (-(r : ℝ))) * ∫ ω, |(W ω : ℝ) + 1 - Ws ω| ∂P := by
  rcases eq_zero_or_pos r with rfl | hr
  · have hmap : P.map W = poissonMeasure 0 := by
      rw [Measure.map_congr (g := fun _ ↦ 0) (ae_eq_zero_of_sizeBias hW hbias), Measure.map_const,
        measure_univ, one_smul, poissonMeasure_zero]
    simp [hmap]
  -- `Wˢ` is measurable, as the difference of `W + 1` and the integrable `W + 1 - Wˢ`.
  have hWs : AEMeasurable Ws P := by
    refine (MeasurableEmbedding.natCast (α := ℝ)).aemeasurable_comp_iff.1 ?_
    have h := ((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ) + 1)).comp_aemeasurable hW).sub
      hint.aemeasurable
    convert h using 1
    funext ω
    simp
  rw [mul_assoc]
  exact (tvDist_le_two_mul_iff (by simp)).2 fun A _ ↦
    map_real_le_of_sizeBias hW hWs hr hbias hint A

end TauCeti.Probability
