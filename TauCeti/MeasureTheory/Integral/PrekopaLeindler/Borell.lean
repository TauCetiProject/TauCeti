/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Borell's lemma

A measure `μ` with the Prékopa–Leindler property at a weight `θ ∈ [0, 1]` satisfies Borell's
inequality `μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)` for nonempty null-measurable sets
`A`, `B`: apply the Prékopa–Leindler property to their indicator functions. This covers every
measure with a log-concave density relative to a Haar measure, such as the uniform measure of a
convex body (`MeasureTheory.Measure.HasLogConcaveDensity.hasPrekopaLeindler`), and also every
multivariate Gaussian measure, including degenerate ones
(`TauCeti.Probability.hasPrekopaLeindler_multivariateGaussian`).

Borell's inequality controls how fast the mass of such a measure escapes from dilates of a
symmetric convex set. *Borell's lemma* says that if `A` is convex and symmetric with
`0 < μ A < ∞`, then for `t ≥ 1`

  `μ (t • A)ᶜ ≤ μ A * (μ Aᶜ / μ A) ^ ((t + 1) / 2)`,

because `(2 / (t + 1)) • (t • A)ᶜ + ((t - 1) / (t + 1)) • A` does not meet `A`. For a probability
measure and `μ A > 1/2` the right side decays exponentially in `t`. Applied to the sublevel sets of
a seminorm `p`, with the Chebyshev inequality to choose the level, it gives the uniform tail bound
`μ {p > t ‖p‖_{L^q(μ)}} ≤ exp (1 - t / 9 ^ (1 / q))` for every exponent `q ≠ 0`. For `q = 2` the
right side is `exp (1 - t / 3)`, and for a linear functional this is its `ψ₁` bound in terms of its
`L²` norm. These tail bounds are the input to the reverse Hölder inequalities for seminorms
and to uniform moment estimates for log-concave probability measures.

## Main results

* `MeasureTheory.Measure.HasPrekopaLeindler.measure_rpow_mul_measure_rpow_le`: Borell's
  inequality for sets.
* `MeasureTheory.Measure.HasPrekopaLeindler.measure_compl_smul_le`: Borell's lemma.
* `Seminorm.measure_setOf_mul_eLpNorm_lt_le`: the exponential tail of a seminorm, relative to its
  `L^q` norm.
* `LinearMap.measure_setOf_mul_eLpNorm_lt_le`: the same for a linear functional.

## References

* C. Borell, *Convex measures on locally convex spaces*, Ark. Mat. 12 (1974), 239–252.
* S. Brazitikos, A. Giannopoulos, P. Valettas, B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, AMS, 2014, Chapter 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Borell's inequality.** A measure with the Prékopa–Leindler property at a weight
`θ ∈ [0, 1]` satisfies `μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)` for nonempty
null-measurable sets `A` and `B`. The combination `(1 - θ) • A + θ • B` need not be measurable;
its outer measure appears on the right. -/
theorem HasPrekopaLeindler.measure_rpow_mul_measure_rpow_le {θ : ℝ}
    (hμ : μ.HasPrekopaLeindler θ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {A B : Set E}
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) (hAne : A.Nonempty)
    (hBne : B.Nonempty) :
    μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B) := by
  rcases hθ₀.eq_or_lt with rfl | hθ₀
  · simp [zero_smul_set hBne]
  rcases hθ₁.eq_or_lt with rfl | hθ₁
  · simp [zero_smul_set hAne]
  set C := (1 - θ) • A + θ • B
  have hC := measurableSet_toMeasurable μ C
  have key := hμ.lintegral hθ₀.le hθ₁.le (f := A.indicator 1) (g := B.indicator 1)
    (measurable_one.indicator hC).aemeasurable fun x y ↦ ?_
  · rwa [lintegral_indicator_one₀ hA, lintegral_indicator_one₀ hB, lintegral_indicator_one hC,
      measure_toMeasurable] at key
  by_cases hxy : x ∈ A ∧ y ∈ B
  · have hmem : (1 - θ) • x + θ • y ∈ toMeasurable μ C :=
      subset_toMeasurable μ C
        (add_mem_add (smul_mem_smul_set hxy.1) (smul_mem_smul_set hxy.2))
    simp [hxy.1, hxy.2, hmem]
  · have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
    rcases not_and_or.1 hxy with hx | hy
    · simp [hx, ENNReal.zero_rpow_of_pos h1θ]
    · simp [hy, ENNReal.zero_rpow_of_pos hθ₀]

/-- **Borell's lemma.** Let `μ` have the Prékopa–Leindler property at the weight
`(t - 1) / (t + 1)`, where `t ≥ 1`. If `A` is convex and symmetric with `0 < μ A < ∞`, then
`μ (t • A)ᶜ ≤ μ A * (μ Aᶜ / μ A) ^ ((t + 1) / 2)`. For a probability measure with `μ A > 1/2`,
the mass outside `t • A` thus decays exponentially in `t`. -/
theorem HasPrekopaLeindler.measure_compl_smul_le {t : ℝ} (ht : 1 ≤ t)
    (hμ : μ.HasPrekopaLeindler ((t - 1) / (t + 1))) {A : Set E} (hA : NullMeasurableSet A μ)
    (htA : NullMeasurableSet (t • A) μ) (hconv : Convex ℝ A) (hneg : ∀ x ∈ A, -x ∈ A)
    (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ∞) :
    μ (t • A)ᶜ ≤ μ A * (μ Aᶜ / μ A) ^ ((t + 1) / 2) := by
  rcases (t • A)ᶜ.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hθ : (t - 1) / (t + 1) = 1 - 2 / (t + 1) := by field_simp; ring
  have hexp : (t + 1) / 2 = 1 / (2 / (t + 1)) := by simp
  set c : ℝ := 2 / (t + 1)
  have hc : 0 < c := by positivity
  rw [hθ] at hμ
  have key : μ (t • A)ᶜ ^ c * μ A ^ (1 - c) ≤ μ Aᶜ := by
    have h := hμ.measure_rpow_mul_measure_rpow_le (by rw [← hθ]; positivity)
      (by linarith) htA.compl hA hne (nonempty_of_measure_ne_zero hA0)
    rw [sub_sub_cancel] at h
    refine h.trans (measure_mono ?_)
    -- If `c • x + (1 - c) • a ∈ A` with `a ∈ A`, then `x ∈ t • A` by convexity and symmetry.
    rw [← hθ]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩ hz
    refine hx ⟨((t + 1) / (2 * t)) • ((2 / (t + 1)) • x + ((t - 1) / (t + 1)) • a) +
      ((t - 1) / (2 * t)) • -a, hconv hz (hneg a ha) (by positivity)
        (div_nonneg (by linarith) (by positivity)) (by field_simp; ring), ?_⟩
    have ht0 : t ≠ 0 := by positivity
    match_scalars <;> field_simp
    ring
  rw [hexp, ← ENNReal.rpow_le_rpow_iff hc, ENNReal.mul_rpow_of_nonneg _ _ hc.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hc.ne', ENNReal.rpow_one, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (.inl hA0) (.inl hAtop)]
  calc μ (t • A)ᶜ ^ c * μ A = μ (t • A)ᶜ ^ c * μ A ^ (1 - c) * μ A ^ c := by
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hA0 hAtop, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ μ Aᶜ * μ A ^ c := by gcongr
    _ = μ A ^ c * μ Aᶜ := mul_comm _ _

end MeasureTheory.Measure

namespace Seminorm

open MeasureTheory.Measure

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- `(1 / 8) ^ ((u + 1) / 2) ≤ exp (1 - u)` for `u ≥ 1`, the numerical step behind
`Seminorm.measure_setOf_mul_eLpNorm_lt_le`. -/
private theorem rpow_le_exp {u : ℝ} (hu : 1 ≤ u) :
    (8⁻¹ : ℝ≥0∞) ^ ((u + 1) / 2) ≤ ENNReal.ofReal (Real.exp (1 - u)) := by
  rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : 2 < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  rw [Real.rpow_def_of_pos (by norm_num), Real.log_inv, Real.exp_le_exp]
  nlinarith

/-- Chebyshev's inequality for a seminorm: the mass outside the `p`-ball of radius `9 ^ (1 / q)`
times the `L^q` norm of `p` is at most `1 / 9`. For `q = ∞` the radius is the `L^∞` norm itself. -/
private theorem measure_compl_closedBall_le (p : Seminorm ℝ E) (hp : Measurable p) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hσ0 : eLpNorm p q μ ≠ 0) (hσ : eLpNorm p q μ ≠ ∞) :
    μ (p.closedBall 0 (9 ^ (1 / q.toReal) * (eLpNorm p q μ).toReal))ᶜ ≤ 9⁻¹ := by
  rcases eq_or_ne q ∞ with rfl | hq'
  · refine (measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (ae_le_eLpNormEssSup (f := p) (μ := μ)))).trans_le zero_le
    rw [eLpNorm_exponent_top hp.aestronglyMeasurable] at hx hσ
    simpa [Real.eNorm_eq_ofReal (apply_nonneg p x), ENNReal.lt_ofReal_iff_toReal_lt hσ] using hx
  set σ := eLpNorm p q μ
  set K : ℝ := 9 ^ (1 / q.toReal)
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq hq'
  have hK : 0 < K := by positivity
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  calc μ (p.closedBall 0 (K * σ.toReal))ᶜ ≤ μ {x | ENNReal.ofReal K * σ ≤ ‖p x‖ₑ} :=
        measure_mono fun x hx ↦ by
          simp only [mem_compl_iff, mem_closedBall_zero, not_le] at hx
          rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (apply_nonneg p x), ← ENNReal.ofReal_toReal hσ,
            ← ENNReal.ofReal_mul hK.le]
          exact ENNReal.ofReal_le_ofReal hx.le
    _ ≤ (ENNReal.ofReal K * σ)⁻¹ ^ q.toReal * σ ^ q.toReal :=
        meas_ge_le_mul_pow_eLpNorm_eNorm μ hq hq' (mul_ne_zero hK0 hσ0)
          fun h ↦ absurd h (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ)
    _ = 9⁻¹ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ENNReal.mul_inv (.inl hK0) (.inl ENNReal.ofReal_ne_top), mul_assoc,
          ENNReal.inv_mul_cancel hσ0 hσ, mul_one, ENNReal.inv_rpow,
          ENNReal.ofReal_rpow_of_nonneg hK.le hq0.le, ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel hq0.ne', Real.rpow_one, ENNReal.ofReal_ofNat]

omit [AddCommGroup E] [Module ℝ E] in
/-- A measurable set of probability at least `8 / 9` has positive measure, and its complement has
at most `1 / 8` of its measure. -/
private theorem measure_ne_zero_and_measure_compl_div_le [IsProbabilityMeasure μ] {A : Set E}
    (hA : MeasurableSet A) (hAc : μ Aᶜ ≤ 9⁻¹) : μ A ≠ 0 ∧ μ Aᶜ / μ A ≤ 8⁻¹ := by
  have hcompl := measureReal_add_measureReal_compl (μ := μ) hA
  rw [probReal_univ] at hcompl
  have hAc' : μ.real Aᶜ ≤ 9⁻¹ := by
    simpa [measureReal_def] using ENNReal.toReal_mono (by simp) hAc
  refine ⟨?_, ENNReal.div_le_of_le_mul ?_⟩
  · rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Exponential tails of seminorms.** Let `μ` be a probability measure with the
Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, let `p` be a measurable seminorm, and let `q ∈ (0, ∞]`. Then
`μ {x | t * ‖p‖_{L^q(μ)} < p x} ≤ exp (1 - t / 9 ^ (1 / q))` for every real `t`. The constant
`9 ^ (1 / q)` is `3` for `q = 2`, and `1` for `q = ∞`. -/
theorem measure_setOf_mul_eLpNorm_lt_le [IsProbabilityMeasure μ] (p : Seminorm ℝ E)
    (hp : Measurable p) (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞}
    (hq : q ≠ 0) (t : ℝ) :
    μ {x | ENNReal.ofReal t * eLpNorm p q μ < ENNReal.ofReal (p x)} ≤
      ENNReal.ofReal (Real.exp (1 - t / 9 ^ (1 / q.toReal))) := by
  set σ := eLpNorm p q μ
  set K : ℝ := 9 ^ (1 / q.toReal)
  have hK : 0 < K := by positivity
  rcases lt_or_ge t K with ht | ht
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (sub_nonneg.2 ((div_le_one hK).2 ht.le)))
  have ht0 : 0 < t := hK.trans_le ht
  rcases eq_or_ne σ ∞ with hσ | hσ
  · simp [hσ, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht0).ne']
  rcases eq_or_ne σ 0 with hσ0 | hσ0
  · have hae : (p : E → ℝ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hq).1 hσ0
    refine (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)).trans_le (by positivity)
    simp only [mem_ofPred_eq, hσ0, mul_zero, ENNReal.ofReal_pos] at hx
    simpa using hx.ne'
  have hball (r : ℝ) : MeasurableSet (p.closedBall 0 r) := by
    rw [closedBall_zero_eq]
    exact hp measurableSet_Iic
  set A := p.closedBall 0 (K * σ.toReal)
  obtain ⟨hA0, hratio⟩ :=
    measure_ne_zero_and_measure_compl_div_le (hball _) (measure_compl_closedBall_le p hp hq hσ0 hσ)
  -- Apply Borell's lemma to the dilate `(t / K) • A`, which is the `p`-ball of radius `t * σ`.
  have hu : 1 ≤ t / K := (one_le_div hK).2 ht
  have hsmul : (t / K) • A = p.closedBall 0 (t * σ.toReal) := by
    rw [smul_closedBall_zero (by rw [Real.norm_of_nonneg (by positivity)]; positivity),
      Real.norm_of_nonneg (by positivity), ← mul_assoc, div_mul_cancel₀ _ hK.ne']
  have hset : {x | ENNReal.ofReal t * σ < ENNReal.ofReal (p x)} = ((t / K) • A)ᶜ := by
    ext x
    rw [hsmul, mem_ofPred_eq, mem_compl_iff, mem_closedBall_zero, not_le,
      ← ENNReal.ofReal_toReal hσ, ← ENNReal.ofReal_mul ht0.le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hPL := hμ (θ := (t / K - 1) / (t / K + 1)) (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).2 (by linarith))
  calc μ {x | ENNReal.ofReal t * σ < ENNReal.ofReal (p x)} = μ ((t / K) • A)ᶜ := by rw [hset]
    _ ≤ μ A * (μ Aᶜ / μ A) ^ ((t / K + 1) / 2) :=
        hPL.measure_compl_smul_le hu (hball _).nullMeasurableSet
          (by rw [hsmul]; exact (hball _).nullMeasurableSet) (p.convex_closedBall 0 _)
          (fun x hx ↦ p.neg_mem_closedBall_zero.2 hx) hA0 (measure_ne_top μ A)
    _ ≤ 1 * 8⁻¹ ^ ((t / K + 1) / 2) := by
        gcongr
        exact prob_le_one
    _ ≤ ENNReal.ofReal (Real.exp (1 - t / K)) := by
        rw [one_mul]
        exact rpow_le_exp hu

end Seminorm

namespace LinearMap

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Exponential tails of linear functionals.** Let `μ` be a probability measure with the
Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, let `ℓ` be a measurable linear functional, and let `q ∈ (0, ∞]`. Then
`μ {x | t * ‖ℓ‖_{L^q(μ)} < |ℓ x|} ≤ exp (1 - t / 9 ^ (1 / q))` for every real `t`. For `q = 2` the
bound is `exp (1 - t / 3)`, the `ψ₁` tail estimate for `ℓ` in terms of its `L²` norm. -/
theorem measure_setOf_mul_eLpNorm_lt_le [IsProbabilityMeasure μ] (ℓ : E →ₗ[ℝ] ℝ)
    (hℓ : Measurable ℓ) (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ)
    {q : ℝ≥0∞} (hq : q ≠ 0) (t : ℝ) :
    μ {x | ENNReal.ofReal t * eLpNorm ℓ q μ < ‖ℓ x‖ₑ} ≤
      ENNReal.ofReal (Real.exp (1 - t / 9 ^ (1 / q.toReal))) := by
  have h := ((normSeminorm ℝ ℝ).comp ℓ).measure_setOf_mul_eLpNorm_lt_le hℓ.norm hμ hq t
  simpa only [Seminorm.coe_comp, coe_normSeminorm, Function.comp_def, ofReal_norm,
    eLpNorm_norm _ hℓ.aestronglyMeasurable] using h

end LinearMap
