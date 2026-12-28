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
`A`, `B`: apply the Prékopa–Leindler property to their indicator functions
(`MeasureTheory.Measure.HasPrekopaLeindler.measure_rpow_mul_measure_rpow_le`, proved in
`TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic`). This covers every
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
`L²` norm. Choosing the level `e² ‖p‖_{L^q(μ)}` instead, for `1 ≤ q < ∞`, gives the tail bound
`μ {p > t ‖p‖_{L^q(μ)}} ≤ exp (q (1 - t / e²) / 2)`, whose decay rate grows linearly with `q`.
This is the input to the reverse Hölder inequalities for seminorms
(`TauCeti.MeasureTheory.Integral.PrekopaLeindler.ReverseHolder`).

## Main results

* `MeasureTheory.Measure.HasPrekopaLeindler.measure_compl_smul_le`: Borell's lemma.
* `Seminorm.measure_setOf_mul_eLpNorm_lt_le`: the exponential tail of a seminorm, relative to its
  `L^q` norm.
* `Seminorm.measure_setOf_mul_eLpNorm_lt_le_exp_mul`: the same, at a rate proportional to `q`.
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
    ENNReal.ofReal 8⁻¹ ^ ((u + 1) / 2) ≤ ENNReal.ofReal (Real.exp (1 - u)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : 2 < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  rw [Real.rpow_def_of_pos (by norm_num), Real.log_inv, Real.exp_le_exp]
  nlinarith

/-- Chebyshev's inequality for a seminorm: for `q ∈ (0, ∞)` and `r > 0`, the mass outside the
`p`-ball of radius `r` times the `L^q` norm of `p` is at most `r ^ (-q)`. -/
private theorem measure_compl_closedBall_mul_le (p : Seminorm ℝ E) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hq' : q ≠ ∞) (hσ0 : eLpNorm p q μ ≠ 0) (hσ : eLpNorm p q μ ≠ ∞) {r : ℝ} (hr : 0 < r) :
    μ (p.closedBall 0 (r * (eLpNorm p q μ).toReal))ᶜ ≤ ENNReal.ofReal (r ^ (-q.toReal)) := by
  set σ := eLpNorm p q μ
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq hq'
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  calc μ (p.closedBall 0 (r * σ.toReal))ᶜ ≤ μ {x | ENNReal.ofReal r * σ ≤ ‖p x‖ₑ} :=
        measure_mono fun x hx ↦ by
          simp only [mem_compl_iff, mem_closedBall_zero, not_le] at hx
          rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (apply_nonneg p x), ← ENNReal.ofReal_toReal hσ,
            ← ENNReal.ofReal_mul hr.le]
          exact ENNReal.ofReal_le_ofReal hx.le
    _ ≤ (ENNReal.ofReal r * σ)⁻¹ ^ q.toReal * σ ^ q.toReal :=
        meas_ge_le_mul_pow_eLpNorm_eNorm μ hq hq' (mul_ne_zero hr0 hσ0)
          fun h ↦ absurd h (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ)
    _ = ENNReal.ofReal (r ^ (-q.toReal)) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ENNReal.mul_inv (.inl hr0) (.inl ENNReal.ofReal_ne_top), mul_assoc,
          ENNReal.inv_mul_cancel hσ0 hσ, mul_one, ← ENNReal.ofReal_inv_of_pos hr,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hr.le) hq0.le, Real.inv_rpow hr.le,
          Real.rpow_neg hr.le]

/-- Chebyshev's inequality for a seminorm: the mass outside the `p`-ball of radius `9 ^ (1 / q)`
times the `L^q` norm of `p` is at most `1 / 9`. For `q = ∞` the radius is the `L^∞` norm itself. -/
private theorem measure_compl_closedBall_le (p : Seminorm ℝ E) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hσ0 : eLpNorm p q μ ≠ 0) (hσ : eLpNorm p q μ ≠ ∞) :
    μ (p.closedBall 0 (9 ^ (1 / q.toReal) * (eLpNorm p q μ).toReal))ᶜ ≤ ENNReal.ofReal 9⁻¹ := by
  rcases eq_or_ne q ∞ with rfl | hq'
  · refine (measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (ae_le_eLpNormEssSup (f := p) (μ := μ)))).trans_le zero_le
    rw [eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top hσ)] at hx hσ
    simpa [Real.eNorm_eq_ofReal (apply_nonneg p x), ENNReal.lt_ofReal_iff_toReal_lt hσ] using hx
  have hq0 : q.toReal ≠ 0 := (ENNReal.toReal_pos hq hq').ne'
  refine (measure_compl_closedBall_mul_le p hq hq' hσ0 hσ (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num), show 1 / q.toReal * -q.toReal = -1 by field_simp,
    Real.rpow_neg_one]

omit [AddCommGroup E] [Module ℝ E] in
/-- A null-measurable set whose complement has probability at most `a < 1` has positive measure,
and its complement has at most `a / (1 - a)` of its measure. -/
private theorem measure_ne_zero_and_measure_compl_div_le [IsProbabilityMeasure μ] {A : Set E}
    (hA : NullMeasurableSet A μ) {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hAc : μ Aᶜ ≤ ENNReal.ofReal a) : μ A ≠ 0 ∧ μ Aᶜ / μ A ≤ ENNReal.ofReal (a / (1 - a)) := by
  have hcompl := measureReal_add_measureReal_compl₀ (μ := μ) hA
  rw [probReal_univ] at hcompl
  have hAc' : μ.real Aᶜ ≤ a := by
    simpa [measureReal_def, ha] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hAc
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  refine ⟨?_, ENNReal.div_le_of_le_mul ?_⟩
  · rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
    nlinarith

/-- The step shared by the tail bounds below. If the `p`-ball of radius `K > 0` times the `L^q`
norm of `p` carries all but at most `a < 1` of the mass, then Borell's lemma bounds the mass outside
the `p`-ball of radius `t ≥ K` times that norm by `(a / (1 - a)) ^ ((t / K + 1) / 2)`. -/
private theorem measure_setOf_mul_eLpNorm_lt_le_rpow [IsProbabilityMeasure μ] (p : Seminorm ℝ E)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : q ≠ 0)
    {K a t : ℝ} (hK : 0 < K) (hKt : K ≤ t) (ha : 0 ≤ a) (ha1 : a < 1)
    (hball : eLpNorm p q μ ≠ 0 → eLpNorm p q μ ≠ ∞ →
      μ (p.closedBall 0 (K * (eLpNorm p q μ).toReal))ᶜ ≤ ENNReal.ofReal a) :
    μ {x | ENNReal.ofReal t * eLpNorm p q μ < ENNReal.ofReal (p x)} ≤
      ENNReal.ofReal (a / (1 - a)) ^ ((t / K + 1) / 2) := by
  set σ := eLpNorm p q μ
  have ht0 : 0 < t := hK.trans_le hKt
  rcases eq_or_ne σ ∞ with hσ | hσ
  · simp [hσ, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht0).ne']
  rcases eq_or_ne σ 0 with hσ0 | hσ0
  · have hae : (p : E → ℝ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hq).1 hσ0
    refine (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)).trans_le zero_le
    simp only [mem_ofPred_eq, hσ0, mul_zero, ENNReal.ofReal_pos] at hx
    simpa using hx.ne'
  have hp := (aestronglyMeasurable_of_eLpNorm_ne_top hσ).aemeasurable
  have hmeas (r : ℝ) : NullMeasurableSet (p.closedBall 0 r) μ := by
    rw [closedBall_zero_eq]
    exact hp.nullMeasurableSet_preimage measurableSet_Iic
  set A := p.closedBall 0 (K * σ.toReal)
  obtain ⟨hA0, hratio⟩ :=
    measure_ne_zero_and_measure_compl_div_le (hmeas _) ha ha1 (hball hσ0 hσ)
  -- Apply Borell's lemma to the dilate `(t / K) • A`, which is the `p`-ball of radius `t * σ`.
  have hu : 1 ≤ t / K := (one_le_div hK).2 hKt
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
        hPL.measure_compl_smul_le hu (hmeas _) (by rw [hsmul]; exact hmeas _)
          (p.convex_closedBall 0 _)
          (fun x hx ↦ p.neg_mem_closedBall_zero.2 hx) hA0 (measure_ne_top μ A)
    _ ≤ 1 * ENNReal.ofReal (a / (1 - a)) ^ ((t / K + 1) / 2) := by
        gcongr
        exact prob_le_one
    _ = _ := one_mul _

/-- **Exponential tails of seminorms.** Let `μ` be a probability measure with the
Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, let `p` be a seminorm, and let `q ∈ (0, ∞]`. Then
`μ {x | t * ‖p‖_{L^q(μ)} < p x} ≤ exp (1 - t / 9 ^ (1 / q))` for every real `t`. The constant
`9 ^ (1 / q)` is `3` for `q = 2`, and `1` for `q = ∞`. -/
theorem measure_setOf_mul_eLpNorm_lt_le [IsProbabilityMeasure μ] (p : Seminorm ℝ E)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : q ≠ 0) (t : ℝ) :
    μ {x | ENNReal.ofReal t * eLpNorm p q μ < ENNReal.ofReal (p x)} ≤
      ENNReal.ofReal (Real.exp (1 - t / 9 ^ (1 / q.toReal))) := by
  set K : ℝ := 9 ^ (1 / q.toReal)
  have hK : 0 < K := by positivity
  rcases lt_or_ge t K with ht | ht
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (sub_nonneg.2 ((div_le_one hK).2 ht.le)))
  calc _ ≤ ENNReal.ofReal (9⁻¹ / (1 - 9⁻¹)) ^ ((t / K + 1) / 2) :=
        measure_setOf_mul_eLpNorm_lt_le_rpow p hμ hq hK ht (by norm_num) (by norm_num)
          (measure_compl_closedBall_le p hq)
    _ ≤ ENNReal.ofReal (Real.exp (1 - t / K)) := by
        rw [show (9⁻¹ : ℝ) / (1 - 9⁻¹) = 8⁻¹ by norm_num]
        exact rpow_le_exp ((one_le_div hK).2 ht)

/-- **Exponential tails of seminorms, at a rate proportional to the exponent.** Let `μ` be a
probability measure with the Prékopa–Leindler property at every weight in `[0, 1]`, for instance a
log-concave probability measure, let `p` be a seminorm, and let `q ∈ [1, ∞)`. Then
`μ {x | t * ‖p‖_{L^q(μ)} < p x} ≤ exp (q * (1 - t / e²) / 2)` for every real `t`.

Unlike `Seminorm.measure_setOf_mul_eLpNorm_lt_le`, the decay rate `q / (2 e²)` grows linearly
with `q`; integrating this tail gives the reverse Hölder inequality
`‖p‖_{L^q(μ)} ≤ C (q / r) ‖p‖_{L^r(μ)}` for `1 ≤ r ≤ q`. -/
theorem measure_setOf_mul_eLpNorm_lt_le_exp_mul [IsProbabilityMeasure μ] (p : Seminorm ℝ E)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq' : q ≠ ∞) (t : ℝ) :
    μ {x | ENNReal.ofReal t * eLpNorm p q μ < ENNReal.ofReal (p x)} ≤
      ENNReal.ofReal (Real.exp (q.toReal * (1 - t / Real.exp 2) / 2)) := by
  set r := q.toReal
  have hr : 1 ≤ r := by simpa using ENNReal.toReal_mono hq' hq
  have hK : 0 < Real.exp 2 := Real.exp_pos 2
  rcases lt_or_ge t (Real.exp 2) with ht | ht
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : t / Real.exp 2 < 1 := (div_lt_one hK).2 ht
    have : 0 ≤ r * (1 - t / Real.exp 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  -- Chebyshev at the radius `e² ‖p‖_{L^q}` leaves mass `e^{-2q}`, and the ratio of the masses
  -- outside and inside is then at most `e^{-q}`.
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have he1 : Real.exp (-r) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have he2 : Real.exp (-(2 * r)) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]
    ring_nf
  have hhalf := Real.exp_neg_one_lt_half
  have hpos := Real.exp_pos (-r)
  have hu : 0 ≤ (t / Real.exp 2 + 1) / 2 := by
    have := div_nonneg (hK.le.trans ht) hK.le
    linarith
  calc _ ≤ ENNReal.ofReal (Real.exp (-(2 * r)) / (1 - Real.exp (-(2 * r)))) ^
          ((t / Real.exp 2 + 1) / 2) :=
        measure_setOf_mul_eLpNorm_lt_le_rpow p hμ hq0 hK ht (Real.exp_pos _).le (by nlinarith)
          fun hσ0 hσ ↦ (measure_compl_closedBall_mul_le p hq0 hq' hσ0 hσ hK).trans_eq (by
            rw [← Real.exp_mul, mul_neg])
    _ ≤ ENNReal.ofReal (Real.exp (-r)) ^ ((t / Real.exp 2 + 1) / 2) := by
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hu
        rw [div_le_iff₀ (by nlinarith), he2]
        nlinarith
    _ = ENNReal.ofReal (Real.exp (-r * ((t / Real.exp 2 + 1) / 2))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hu, ← Real.exp_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))

end Seminorm

namespace LinearMap

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Exponential tails of linear functionals.** Let `μ` be a probability measure with the
Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, let `ℓ` be a linear functional, and let `q ∈ (0, ∞]`. Then
`μ {x | t * ‖ℓ‖_{L^q(μ)} < |ℓ x|} ≤ exp (1 - t / 9 ^ (1 / q))` for every real `t`. For `q = 2` the
bound is `exp (1 - t / 3)`, the `ψ₁` tail estimate for `ℓ` in terms of its `L²` norm. -/
theorem measure_setOf_mul_eLpNorm_lt_le [IsProbabilityMeasure μ] (ℓ : E →ₗ[ℝ] ℝ)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {q : ℝ≥0∞} (hq : q ≠ 0) (t : ℝ) :
    μ {x | ENNReal.ofReal t * eLpNorm ℓ q μ < ‖ℓ x‖ₑ} ≤
      ENNReal.ofReal (Real.exp (1 - t / 9 ^ (1 / q.toReal))) := by
  by_cases hℓ : AEStronglyMeasurable ℓ μ
  · have h := ((normSeminorm ℝ ℝ).comp ℓ).measure_setOf_mul_eLpNorm_lt_le hμ hq t
    simpa only [Seminorm.coe_comp, coe_normSeminorm, Function.comp_def, ofReal_norm,
      eLpNorm_norm _ hℓ] using h
  -- Otherwise `‖ℓ‖_{L^q(μ)} = ∞`, so the set is empty for `t > 0`, and the bound is `≥ 1` else.
  rw [eLpNorm_of_not_aestronglyMeasurable hℓ]
  rcases le_or_gt t 0 with ht | ht
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by
      have : t / 9 ^ (1 / q.toReal) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (by positivity)
      linarith))
  · simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne']

end LinearMap
