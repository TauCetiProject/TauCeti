/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Borell
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Reverse Hölder inequalities for seminorms

Let `μ` be a probability measure with the Prékopa–Leindler property at every weight in `[0, 1]`,
for instance a log-concave probability measure
(`MeasureTheory.Measure.HasLogConcaveDensity.hasPrekopaLeindler`). For a seminorm `N` and
exponents `1 ≤ p ≤ q < ∞`, the `L^q` and `L^p` norms of `N` are comparable, with the explicit
universal constant `C = 4 e^{7/2}`:

  `‖N‖_{L^q(μ)} ≤ C (q / p) ‖N‖_{L^p(μ)}`.

By Hölder's inequality the reverse comparison `‖N‖_{L^p(μ)} ≤ ‖N‖_{L^q(μ)}` holds for every
probability measure, so all the `L^p` norms of a seminorm under such a measure are equivalent, with
a growth in `q / p` that does not depend on the dimension. Seminorms include the norm
`‖x‖_K = gauge K x` of a symmetric convex body `K` (`gaugeSeminorm`). The same holds for the
absolute value of a linear functional `ℓ`; at `p = 2` it gives the moment growth
`‖ℓ‖_{L^q(μ)} ≤ (C / 2) q ‖ℓ‖_{L²(μ)}` for `q ≥ 2`, the moment form of the `ψ₁` estimate of `ℓ`.

The proof integrates the exponential tail of `N` at a rate proportional to `p`
(`Seminorm.measure_setOf_mul_eLpNorm_lt_le_exp_mul`, from Borell's lemma): by the layer-cake
formula (`Filter.EventuallyLE.lintegral_exp_mul_le_of_measure_lt_le`) it gives an exponential
moment `∫ exp (λ N) dμ ≤ e^{1 + p/2}` at `λ = p / (4 e² ‖N‖_{L^p(μ)})`, and the pointwise bound
`u ^ q ≤ (q / λ) ^ q exp (λ u)` turns it into the bound on the `q`-th moment.

## Main results

* `Seminorm.lintegral_exp_div_eLpNorm_le`: exponential integrability of a seminorm, at a rate
  proportional to `p / ‖N‖_{L^p(μ)}`.
* `Seminorm.eLpNorm_le_ofReal_mul_eLpNorm`: the reverse Hölder inequality for seminorms.
* `LinearMap.eLpNorm_le_ofReal_mul_eLpNorm`: the same for linear functionals.

## References

* C. Borell, *Convex measures on locally convex spaces*, Ark. Mat. 12 (1974), 239–252.
* S. Brazitikos, A. Giannopoulos, P. Valettas, B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, AMS, 2014, Chapter 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Seminorm

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Exponential integrability of seminorms.** Let `μ` be a probability measure with the
Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, let `N` be a seminorm, and let `p ∈ [1, ∞)`. Then
`∫ exp (p N / (4 e² ‖N‖_{L^p(μ)})) dμ ≤ e^{1 + p/2}`. When `‖N‖_{L^p(μ)}` is `0` or `∞`, its
real value is `0`, so the rate is `0` by the convention `x / 0 = 0` and the bound is trivial. -/
theorem lintegral_exp_div_eLpNorm_le [IsProbabilityMeasure μ] (N : Seminorm ℝ E)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal
        (Real.exp (p.toReal / (4 * Real.exp 2 * (eLpNorm N p μ).toReal) * N x)) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 + p.toReal / 2)) := by
  set σ := eLpNorm N p μ
  set r := p.toReal
  have hr : 1 ≤ r := by simpa using ENNReal.toReal_mono hp' hp
  rcases eq_or_ne σ.toReal 0 with hσr | hσr
  · simpa [hσr] using Real.one_le_exp (by positivity : 0 ≤ 1 + r / 2)
  obtain ⟨hσ0, hσ⟩ := ENNReal.toReal_ne_zero.1 hσr
  replace hσr : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσ
  -- The tail of `N` beyond `t` decays like `exp (-c t)`, with `c` proportional to `p`.
  set c := r / (2 * Real.exp 2 * σ.toReal)
  have hc : 0 < c := by positivity
  have htail (t : ℝ) (ht : 0 < t) : μ {x | t < N x} ≤
      ENNReal.ofReal (Real.exp (r / 2)) * ENNReal.ofReal (Real.exp (-(c * t))) := by
    have h : μ {x | ENNReal.ofReal (t / σ.toReal) * σ < ENNReal.ofReal (N x)} ≤
        ENNReal.ofReal (Real.exp (r * (1 - t / σ.toReal / Real.exp 2) / 2)) :=
      N.measure_setOf_mul_eLpNorm_lt_le_exp_mul hμ hp hp' _
    have hmul : ENNReal.ofReal (t / σ.toReal) * σ = ENNReal.ofReal t := by
      rw [ENNReal.ofReal_div_of_pos hσr, ENNReal.ofReal_toReal hσ, ENNReal.div_mul_cancel hσ0 hσ]
    simp_rw [hmul, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at h
    refine h.trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [c]
    field_simp
    ring
  -- The layer-cake formula turns the tail into an exponential moment at the rate `c / 2`.
  have hN0 : 0 ≤ᵐ[μ] fun x ↦ N x := ae_of_all _ fun x ↦ apply_nonneg N x
  have hNm := (aestronglyMeasurable_of_eLpNorm_ne_top hσ).aemeasurable
  rw [show r / (4 * Real.exp 2 * σ.toReal) = c / 2 by simp only [c]; field_simp; ring]
  refine (hN0.lintegral_exp_mul_le_of_measure_lt_le hNm (half_lt_self hc) htail).trans ?_
  rw [measure_univ, show c / 2 / (c - c / 2) = 1 by field_simp; ring, ENNReal.ofReal_one,
    mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by positivity)
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  nlinarith

/-- `u ^ q ≤ (q / l) ^ q * exp (l * u)` for `u ≥ 0` and `q, l > 0`, the numerical step behind
`Seminorm.eLpNorm_le_ofReal_mul_eLpNorm`: it is `y ^ q ≤ exp y ^ q` at `y = l * u / q`. -/
private theorem rpow_le_div_rpow_mul_exp {u q l : ℝ} (hu : 0 ≤ u) (hq : 0 < q) (hl : 0 < l) :
    u ^ q ≤ (q / l) ^ q * Real.exp (l * u) := by
  calc u ^ q = (q / l) ^ q * (l * u / q) ^ q := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
    _ ≤ (q / l) ^ q * Real.exp (l * u / q) ^ q := by
        gcongr
        linarith [Real.add_one_le_exp (l * u / q)]
    _ = (q / l) ^ q * Real.exp (l * u) := by rw [← Real.exp_mul, div_mul_cancel₀ _ hq.ne']

/-- **Reverse Hölder inequality for seminorms.** Let `μ` be a probability measure with the
Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, and let `N` be a seminorm. For `1 ≤ p ≤ q < ∞`,
`‖N‖_{L^q(μ)} ≤ 4 e^{7/2} (q / p) ‖N‖_{L^p(μ)}`. -/
theorem eLpNorm_le_ofReal_mul_eLpNorm [IsProbabilityMeasure μ] (N : Seminorm ℝ E)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hq : q ≠ ∞) :
    eLpNorm N q μ ≤
      ENNReal.ofReal (4 * Real.exp (7 / 2) * (q.toReal / p.toReal)) * eLpNorm N p μ := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  set σ := eLpNorm N p μ
  set r := p.toReal
  set s := q.toReal
  have hr : 1 ≤ r := by simpa using ENNReal.toReal_mono hp' hp
  have hrs : r ≤ s := ENNReal.toReal_mono hq hpq
  have hs : 0 < s := by linarith
  rcases eq_or_ne σ ∞ with hσ | hσ
  · rw [hσ, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  rcases eq_or_ne σ 0 with hσ0 | hσ0
  · rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hp0).1 hσ0), hσ0]
    simp
  have hσr : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσ
  -- Integrate the pointwise bound `u ^ s ≤ (s / l) ^ s * exp (l * u)` against the exponential
  -- moment of `N` at the rate `l`.
  set l := r / (4 * Real.exp 2 * σ.toReal)
  have hl : 0 < l := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (aestronglyMeasurable_of_eLpNorm_ne_top hσ),
    one_div, ENNReal.rpow_inv_le_iff hs]
  calc ∫⁻ x, ‖N x‖ₑ ^ s ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal ((s / l) ^ s) * ENNReal.ofReal (Real.exp (l * N x)) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal (apply_nonneg N x),
          ENNReal.ofReal_rpow_of_nonneg (apply_nonneg N x) hs.le,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (rpow_le_div_rpow_mul_exp (apply_nonneg N x) hs hl)
    _ = ENNReal.ofReal ((s / l) ^ s) * ∫⁻ x, ENNReal.ofReal (Real.exp (l * N x)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((s / l) ^ s) * ENNReal.ofReal (Real.exp (1 + r / 2)) := by
        gcongr
        exact N.lintegral_exp_div_eLpNorm_le hμ hp hp'
    _ ≤ ENNReal.ofReal ((s / l * Real.exp (3 / 2)) ^ s) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        gcongr
        linarith
    _ = (ENNReal.ofReal (4 * Real.exp (7 / 2) * (s / r)) * σ) ^ s := by
        rw [← ENNReal.ofReal_toReal hσ, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
        congr 2
        simp only [l]
        rw [show (7 / 2 : ℝ) = 2 + 3 / 2 by norm_num, Real.exp_add]
        field_simp

end Seminorm

namespace LinearMap

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] {μ : Measure E}

/-- **Reverse Hölder inequality for linear functionals.** Let `μ` be a probability measure with
the Prékopa–Leindler property at every weight in `[0, 1]`, for instance a log-concave probability
measure, and let `ℓ` be a linear functional. For `1 ≤ p ≤ q < ∞`,
`‖ℓ‖_{L^q(μ)} ≤ 4 e^{7/2} (q / p) ‖ℓ‖_{L^p(μ)}`. -/
theorem eLpNorm_le_ofReal_mul_eLpNorm [IsProbabilityMeasure μ] (ℓ : E →ₗ[ℝ] ℝ)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hq : q ≠ ∞) :
    eLpNorm ℓ q μ ≤
      ENNReal.ofReal (4 * Real.exp (7 / 2) * (q.toReal / p.toReal)) * eLpNorm ℓ p μ := by
  by_cases hℓ : AEStronglyMeasurable ℓ μ
  · have h := ((normSeminorm ℝ ℝ).comp ℓ).eLpNorm_le_ofReal_mul_eLpNorm hμ hp hpq hq
    simpa only [Seminorm.coe_comp, coe_normSeminorm, Function.comp_def, eLpNorm_norm _ hℓ] using h
  -- Otherwise `‖ℓ‖_{L^p(μ)} = ∞`, and the constant is positive.
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne'
    (ne_top_of_le_ne_top hq hpq)
  have hrs : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hC : 0 < 4 * Real.exp (7 / 2) * (q.toReal / p.toReal) := by
    have : 0 < q.toReal := hr.trans_le hrs
    positivity
  rw [eLpNorm_of_not_aestronglyMeasurable hℓ, eLpNorm_of_not_aestronglyMeasurable hℓ,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']

end LinearMap
