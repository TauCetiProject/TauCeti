/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Admissible
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.GeneralizedNormal.Moments

/-!
# The φ⁴, Gaussian and Ising single-site measures

The φ⁴ lattice field has single-site measure `ρ_{λ,b}`, with density proportional to
`exp (-λ φ⁴ + b φ²)` with respect to Lebesgue measure. This file defines it as Mathlib's
exponential tilt of Lebesgue measure and develops the facts that the finite-volume Gibbs measures
of φ⁴ systems use: it is a probability measure exactly when the weight is integrable, it is even,
and for `λ > 0` it is admissible, so that every pair coupling gives a finite partition function.
The degenerate members of the family are the Gaussian single-site measures `γ_b = ρ_{0,b}`,
`b < 0`, which are not admissible. The Ising single-site measure `½ (δ₋₁ + δ₁)` is the
Rademacher law `TauCeti.Probability.rademacherMeasure`; it is even and admissible, and it is the
weak limit of the double-well measures `ρ_{λ,2λ}` as `λ → ∞`, with uniformly bounded quadratic
exponential moments. That limit is what carries statements about φ⁴ systems over to Ising systems.

## Main declarations

* `TauCeti.LatticeFieldTheory.phi4Measure lam b`: the tilt of Lebesgue measure by
  `φ ↦ -lam φ⁴ + b φ²`. The sign of `b` follows Aizenman–Duminil-Copin: `b > 0` is a double well.
* `integrable_exp_neg_mul_pow_four_add_mul_sq_iff`: the weight is integrable exactly when
  `0 < λ`, or `λ = 0` and `b < 0`. Accordingly `phi4Measure` is a probability measure in these
  cases (`isProbabilityMeasure_phi4Measure_iff`, and `isProbabilityMeasure_phi4Measure` for
  `0 < λ`) and the zero measure otherwise (`phi4Measure_eq_zero_iff`).
* `isNegInvariant_phi4Measure`: every `ρ_{λ,b}` is even.
* `isAdmissible_phi4Measure_iff`: `ρ_{λ,b}` is admissible unless it is a Gaussian, `λ = 0 < -b`.
* `phi4Measure_map_const_mul`: scaling, the image of `ρ_{λ,b}` under `φ ↦ s φ` is
  `ρ_{λ / s⁴, b / s²}`.
* `integral_phi4Measure`: integration against `ρ_{λ,b}` as a Lebesgue integral with its density.
* `phi4Measure_zero_left`: `γ_b = ρ_{0,b}` is the centred Gaussian of variance `1 / (2 |b|)`.
* `phi4Measure_zero_right` and `integral_pow_two_mul_phi4Measure_zero_right`: `ρ_{λ,0}` is the
  generalized normal law of shape `4` and scale `λ^{-1/4}`, so its even moments are
  `∫ φ^{2k} dρ_{λ,0} = λ^{-k/2} Γ ((2k + 1) / 4) / Γ (1 / 4)`.
* `integral_pow_four_phi4Measure_zero_right`: `∫ φ⁴ dρ_{λ,0} = 1 / (4 λ)`.
* `isAdmissible_rademacherMeasure`: the Ising single-site measure is admissible.
* `tendsto_integral_phi4Measure_two_mul`: the hard limit, `ρ_{λ,2λ}`, proportional to
  `exp (-λ (φ² - 1)²) dφ`, converges weakly to `½ (δ₋₁ + δ₁)` as `λ → ∞`, integral by integral
  and, in `MeasureTheory.ProbabilityMeasure ℝ`, as `tendsto_phi4Measure_two_mul`, and
  `bddAbove_integral_exp_mul_sq_phi4Measure_two_mul`: along it the quadratic exponential moments
  `∫ exp (c φ²) dρ_{λ,2λ}`, `λ ≥ 1`, stay bounded for every real `c`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.12), (1.16)–(1.17) and (1.20).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace TauCeti.LatticeFieldTheory

/-- The φ⁴ single-site measure `ρ_{λ,b}`: the exponential tilt of Lebesgue measure by
`φ ↦ -λ φ⁴ + b φ²`, with density `exp (-λ φ⁴ + b φ²) / ∫ exp (-λ ψ⁴ + b ψ²) dψ`. It is a
probability measure for `λ > 0`, the centred Gaussian of variance `1 / (2 |b|)` for `λ = 0` and
`b < 0`, and the zero measure otherwise, where the weight is not integrable. -/
def phi4Measure (lam b : ℝ) : Measure ℝ :=
  volume.tilted fun φ ↦ -lam * φ ^ 4 + b * φ ^ 2

variable {lam b : ℝ}

/-- The φ⁴ measure is the tilt of Lebesgue measure by `φ ↦ -λ φ⁴ + b φ²`. -/
theorem phi4Measure_def (lam b : ℝ) :
    phi4Measure lam b = volume.tilted fun φ ↦ -lam * φ ^ 4 + b * φ ^ 2 := by
  rw [phi4Measure]

/-- The φ⁴ measure has density `exp (-λ φ⁴ + b φ²) / ∫ exp (-λ ψ⁴ + b ψ²) dψ` with respect to
Lebesgue measure. The normalizer is positive when the weight is integrable
(`MeasureTheory.integral_exp_pos`). -/
theorem phi4Measure_eq_withDensity (lam b : ℝ) :
    phi4Measure lam b = volume.withDensity fun φ ↦ ENNReal.ofReal
      (Real.exp (-lam * φ ^ 4 + b * φ ^ 2) / ∫ ψ, Real.exp (-lam * ψ ^ 4 + b * ψ ^ 2)) := by
  rw [phi4Measure, Measure.tilted]

/-- Integration against the φ⁴ measure:
`∫ f dρ_{λ,b} = ∫ (exp (-λ φ⁴ + b φ²) / ∫ exp (-λ ψ⁴ + b ψ²) dψ) • f φ dφ`. -/
theorem integral_phi4Measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam b : ℝ)
    (f : ℝ → E) :
    ∫ φ, f φ ∂phi4Measure lam b = ∫ φ, (Real.exp (-lam * φ ^ 4 + b * φ ^ 2) /
      ∫ ψ, Real.exp (-lam * ψ ^ 4 + b * ψ ^ 2)) • f φ := by
  rw [phi4Measure, integral_tilted]

/-! ### Integrability of the weight -/

/-- The weight `exp (-λ φ⁴ + b φ²)` is Lebesgue integrable for `λ > 0`, since
`-λ φ⁴ + b φ² ≤ (b + 1)² / (4 λ) - φ²`. -/
theorem integrable_exp_neg_mul_pow_four_add_mul_sq (hlam : 0 < lam) (b : ℝ) :
    Integrable fun φ : ℝ ↦ Real.exp (-lam * φ ^ 4 + b * φ ^ 2) := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul
    (Real.exp ((b + 1) ^ 2 / (4 * lam)))).mono' (by fun_prop) (ae_of_all _ fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have key : (b + 1) ^ 2 / (4 * lam) + -1 * φ ^ 2 - (-lam * φ ^ 4 + b * φ ^ 2) =
      (2 * lam * φ ^ 2 - (b + 1)) ^ 2 / (4 * lam) := by
    field_simp
    ring
  have : 0 ≤ (2 * lam * φ ^ 2 - (b + 1)) ^ 2 / (4 * lam) := by positivity
  linarith

/-- For `λ > 0`, the weight `exp (-λ φ⁴ + b φ²)` times `exp (a φ²)` is integrable. -/
private theorem integrable_exp_neg_mul_pow_four_add_mul_sq_mul_exp (hlam : 0 < lam) (b a : ℝ) :
    Integrable fun φ : ℝ ↦ Real.exp (-lam * φ ^ 4 + b * φ ^ 2) * Real.exp (a * φ ^ 2) :=
  (integrable_exp_neg_mul_pow_four_add_mul_sq hlam (b + a)).congr
    (ae_of_all _ fun φ ↦ by dsimp only; rw [← Real.exp_add]; ring_nf)

/-- For `λ < 0`, and for `λ = 0` and `b ≥ 0`, the exponent `-λ φ⁴ + b φ²` is eventually
nonnegative as `φ → ∞`. -/
private theorem eventually_nonneg_neg_mul_pow_four_add_mul_sq (hlam : lam ≤ 0)
    (hb : lam = 0 → 0 ≤ b) : ∀ᶠ φ in atTop, 0 ≤ -lam * φ ^ 4 + b * φ ^ 2 := by
  rcases hlam.lt_or_eq with hlam | rfl
  · -- For `φ ≥ |b| / (-λ) + 1 ≥ 1`, `-λ φ² ≥ -λ φ ≥ |b| ≥ -b`.
    filter_upwards [eventually_ge_atTop (|b| / -lam + 1)] with φ hφ
    have hl : 0 < -lam := neg_pos.mpr hlam
    have hR : -lam * (|b| / -lam + 1) = |b| + -lam := by
      rw [mul_add, mul_div_cancel₀ _ hl.ne', mul_one]
    have h1 : 1 ≤ φ := by linarith [div_nonneg (abs_nonneg b) hl.le]
    have h2 : |b| + -lam ≤ -lam * φ := hR ▸ mul_le_mul_of_nonneg_left hφ hl.le
    have h3 : -lam * φ ≤ -lam * φ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hl.le
    have h4 : 0 ≤ -lam * φ ^ 2 + b := by linarith [neg_abs_le b]
    rw [show -lam * φ ^ 4 + b * φ ^ 2 = (-lam * φ ^ 2 + b) * φ ^ 2 by ring]
    exact mul_nonneg h4 (sq_nonneg φ)
  · exact Eventually.of_forall fun φ ↦ by simpa using mul_nonneg (hb rfl) (sq_nonneg φ)

/-- The weight `exp (-λ φ⁴ + b φ²)` is Lebesgue integrable exactly when `0 < λ`, or `λ = 0` and
`b < 0`. -/
theorem integrable_exp_neg_mul_pow_four_add_mul_sq_iff :
    (Integrable fun φ : ℝ ↦ Real.exp (-lam * φ ^ 4 + b * φ ^ 2)) ↔ 0 < lam ∨ lam = 0 ∧ b < 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hcon
    obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_nonneg_neg_mul_pow_four_add_mul_sq
      hcon.1 hcon.2)
    -- Beyond `R` the weight is at least `1`, which is not integrable on `[R, ∞)`.
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici R) :=
      h.integrableOn.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ici).mpr
        (ae_of_all _ fun φ hφ ↦ by simpa using Real.one_le_exp (hR φ hφ)))
    simp [integrableOn_const_iff] at h1
  · rintro (hlam | ⟨rfl, hb⟩)
    · exact integrable_exp_neg_mul_pow_four_add_mul_sq hlam b
    · simpa using integrable_exp_neg_mul_sq (neg_pos.mpr hb)

/-! ### Total mass -/

/-- The φ⁴ measure is a probability measure exactly when its weight is integrable: `0 < λ`, or
`λ = 0` and `b < 0`. -/
theorem isProbabilityMeasure_phi4Measure_iff :
    IsProbabilityMeasure (phi4Measure lam b) ↔ 0 < lam ∨ lam = 0 ∧ b < 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hcon
    rw [phi4Measure, tilted_of_not_integrable
      (integrable_exp_neg_mul_pow_four_add_mul_sq_iff.not.mpr hcon)] at h
    exact IsProbabilityMeasure.ne_zero (0 : Measure ℝ) rfl
  · exact isProbabilityMeasure_tilted (integrable_exp_neg_mul_pow_four_add_mul_sq_iff.mpr h)

/-- For `λ > 0`, the φ⁴ measure `ρ_{λ,b}` is a probability measure. -/
theorem isProbabilityMeasure_phi4Measure (hlam : 0 < lam) (b : ℝ) :
    IsProbabilityMeasure (phi4Measure lam b) :=
  isProbabilityMeasure_phi4Measure_iff.mpr (Or.inl hlam)

/-- The φ⁴ measure is the zero measure exactly when its weight is not integrable: `λ < 0`, or
`λ = 0` and `b ≥ 0`. -/
@[simp]
theorem phi4Measure_eq_zero_iff : phi4Measure lam b = 0 ↔ lam < 0 ∨ lam = 0 ∧ 0 ≤ b := by
  have hiff : (lam < 0 ∨ lam = 0 ∧ 0 ≤ b) ↔ ¬ (0 < lam ∨ lam = 0 ∧ b < 0) := by
    grind
  rw [hiff]
  refine ⟨fun h hcon ↦ ?_, fun h ↦ ?_⟩
  · have := isProbabilityMeasure_phi4Measure_iff.mpr hcon
    exact IsProbabilityMeasure.ne_zero _ h
  · rw [phi4Measure, tilted_of_not_integrable
      (integrable_exp_neg_mul_pow_four_add_mul_sq_iff.not.mpr h)]

/-! ### Scaling and evenness -/

/-- **Scaling.** For `s ≠ 0`, the image of `ρ_{λ,b}` under `φ ↦ s φ` is `ρ_{λ / s⁴, b / s²}`. -/
theorem phi4Measure_map_const_mul {s : ℝ} (hs : s ≠ 0) (lam b : ℝ) :
    (phi4Measure lam b).map (s * ·) = phi4Measure (lam / s ^ 4) (b / s ^ 2) := by
  have hpot : (fun φ ↦ -(lam / s ^ 4) * φ ^ 4 + b / s ^ 2 * φ ^ 2) ∘ (s * ·) =
      fun φ ↦ -lam * φ ^ 4 + b * φ ^ 2 := by
    funext φ
    simp only [Function.comp_apply]
    field_simp
  rw [phi4Measure, phi4Measure, ← hpot, Measure.map_tilted _ (measurable_const_mul s)
    (by fun_prop), Real.map_volume_mul_left hs, Measure.tilted_smul_measure _ _ (by simpa using hs)
    ENNReal.ofReal_ne_top]

/-- **Evenness.** Every φ⁴ measure, including the Gaussian and zero members of the family, is
invariant under `φ ↦ -φ`. -/
instance isNegInvariant_phi4Measure (lam b : ℝ) : (phi4Measure lam b).IsNegInvariant := by
  constructor
  have h := phi4Measure_map_const_mul (s := -1) (by norm_num) lam b
  simp only [neg_one_mul, even_two, Even.neg_pow, one_pow, div_one,
    show (-1 : ℝ) ^ 4 = 1 by norm_num] at h
  rw [Measure.neg_def]
  exact h

/-! ### Gaussian and quartic members of the family -/

/-- For `b < 0`, the variance `1 / (2 |b|)` of the Gaussian single-site measure is nonzero. -/
private theorem toNNReal_one_div_two_mul_abs_ne_zero (hb : b < 0) :
    (1 / (2 * |b|)).toNNReal ≠ 0 := by
  simpa using abs_pos.mpr hb.ne

/-- **The Gaussian single-site measure.** For `b < 0`, `γ_b = ρ_{0,b}`, with density proportional
to `exp (b φ²)`, is the centred Gaussian of variance `1 / (2 |b|)`. -/
theorem phi4Measure_zero_left (hb : b < 0) :
    phi4Measure 0 b = gaussianReal 0 (1 / (2 * |b|)).toNNReal := by
  set v : ℝ≥0 := (1 / (2 * |b|)).toNNReal
  have hv : (v : ℝ) = 1 / (2 * |b|) := Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := toNNReal_one_div_two_mul_abs_ne_zero hb
  have hpdf : (fun φ ↦ ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ *
      Real.exp (-0 * φ ^ 4 + b * φ ^ 2))) = gaussianPDF 0 v := by
    funext φ
    rw [gaussianPDF, gaussianPDFReal, hv, abs_of_neg hb]
    congr 3
    field_simp
    ring
  have : IsProbabilityMeasure (volume.withDensity fun φ ↦ ENNReal.ofReal
      ((√(2 * Real.pi * v))⁻¹ * Real.exp (-0 * φ ^ 4 + b * φ ^ 2))) := by
    rw [hpdf, ← gaussianReal_of_var_ne_zero 0 hv0]
    infer_instance
  rw [phi4Measure, Measure.tilted_eq_withDensity_of_isProbabilityMeasure (by fun_prop)
    (c := (√(2 * Real.pi * v))⁻¹), hpdf, gaussianReal_of_var_ne_zero 0 hv0]

/-- The Gaussian single-site measures `γ_b = ρ_{0,b}`, `b < 0`, are not admissible. -/
theorem not_isAdmissible_phi4Measure_zero_left (hb : b < 0) : ¬ IsAdmissible (phi4Measure 0 b) := by
  rw [phi4Measure_zero_left hb]
  exact not_isAdmissible_gaussianReal 0 (toNNReal_one_div_two_mul_abs_ne_zero hb)

/-- **The quartic measure.** For `λ > 0`, `ρ_{λ,0}`, with density proportional to `exp (-λ φ⁴)`, is
the generalized normal law with location `0`, scale `λ^{-1/4}` and shape `4`. -/
theorem phi4Measure_zero_right (hlam : 0 < lam) :
    phi4Measure lam 0 = Probability.generalizedNormalMeasure 0 (lam ^ (-(1 / 4 : ℝ))) 4 := by
  set s := lam ^ (-(1 / 4 : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hlam _
  have hs4 : s ^ 4 = lam⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num [Real.rpow_neg_one]
  -- The exponent of the generalized normal density is `λ φ⁴`.
  have hexp (φ : ℝ) : |(φ - 0) / s| ^ (4 : ℝ) = lam * φ ^ 4 := by
    rw [Real.rpow_ofNat, sub_zero, abs_div, abs_of_pos hs, div_pow, Even.pow_abs (by decide), hs4,
      div_inv_eq_mul, mul_comm]
  have hpdf : (fun φ ↦ ENNReal.ofReal (4 / (2 * s * Real.Gamma 4⁻¹) *
      Real.exp (-lam * φ ^ 4 + 0 * φ ^ 2))) = Probability.generalizedNormalPDF 0 s 4 := by
    funext φ
    rw [Probability.generalizedNormalPDF_of_pos hs four_pos, hexp]
    congr 3
    ring
  have : IsProbabilityMeasure (volume.withDensity fun φ ↦ ENNReal.ofReal
      (4 / (2 * s * Real.Gamma 4⁻¹) * Real.exp (-lam * φ ^ 4 + 0 * φ ^ 2))) := by
    rw [hpdf, ← Probability.generalizedNormalMeasure_eq_withDensity]
    exact Probability.isProbabilityMeasure_generalizedNormalMeasure hs four_pos 0
  rw [phi4Measure, Measure.tilted_eq_withDensity_of_isProbabilityMeasure (by fun_prop)
    (c := 4 / (2 * s * Real.Gamma 4⁻¹)), hpdf, Probability.generalizedNormalMeasure_eq_withDensity]

/-- **Moments of the quartic measure.** For `λ > 0`,
`∫ φ^{2k} dρ_{λ,0} = λ^{-k/2} Γ ((2k + 1) / 4) / Γ (1 / 4)`. -/
theorem integral_pow_two_mul_phi4Measure_zero_right (hlam : 0 < lam) (k : ℕ) :
    ∫ φ, φ ^ (2 * k) ∂phi4Measure lam 0 =
      lam ^ (-(k : ℝ) / 2) * Real.Gamma ((2 * k + 1) / 4) / Real.Gamma (1 / 4) := by
  have h := Probability.integral_pow_sub_generalizedNormalMeasure_of_even
    (Real.rpow_pos_of_pos hlam (-(1 / 4 : ℝ))) four_pos (even_two_mul k) 0
  simp only [sub_zero] at h
  rw [phi4Measure_zero_right hlam, h, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  push_cast
  congr 3 <;> ring

/-- For `λ > 0`, the fourth moment of the quartic measure is `∫ φ⁴ dρ_{λ,0} = 1 / (4 λ)`. -/
theorem integral_pow_four_phi4Measure_zero_right (hlam : 0 < lam) :
    ∫ φ, φ ^ 4 ∂phi4Measure lam 0 = 1 / (4 * lam) := by
  have h := integral_pow_two_mul_phi4Measure_zero_right hlam 2
  rw [show (2 * ((2 : ℕ) : ℝ) + 1) / 4 = 1 / 4 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)] at h
  rw [h]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

/-! ### Admissibility -/

/-- The φ⁴ measure is admissible unless it is a Gaussian single-site measure, `λ = 0` and
`b < 0`. For `λ > 0` this is the integrability of `exp (-λ φ⁴ + (b + c) φ²)`; in the remaining
cases the measure is zero. -/
@[simp]
theorem isAdmissible_phi4Measure_iff : IsAdmissible (phi4Measure lam b) ↔ lam ≠ 0 ∨ 0 ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hcon
    exact not_isAdmissible_phi4Measure_zero_left hcon.2 (hcon.1 ▸ h)
  rcases lt_or_ge 0 lam with hlam | hlam
  · refine isAdmissible_iff.mpr fun c ↦ ?_
    rw [phi4Measure, integrable_tilted_iff (integrable_exp_neg_mul_pow_four_add_mul_sq hlam b)]
    simpa only [smul_eq_mul] using integrable_exp_neg_mul_pow_four_add_mul_sq_mul_exp hlam b c
  · have h0 : phi4Measure lam b = 0 := by
      refine phi4Measure_eq_zero_iff.mpr ?_
      rcases hlam.lt_or_eq with hlam | hlam
      · exact Or.inl hlam
      · exact Or.inr ⟨hlam, h.resolve_left (not_not.mpr hlam)⟩
    rw [h0]
    exact isAdmissible_zero

/-! ### The Ising single-site measure -/

/-- The Ising single-site measure `½ (δ₋₁ + δ₁)`, the Rademacher law, is admissible. -/
@[simp]
theorem isAdmissible_rademacherMeasure : IsAdmissible Probability.rademacherMeasure := by
  rw [Probability.rademacherMeasure_eq]
  exact ((isAdmissible_dirac _).smul ENNReal.coe_ne_top).add
    ((isAdmissible_dirac _).smul ENNReal.coe_ne_top)

/-! ### The hard limit to the Ising measure

Since `-λ φ⁴ + 2 λ φ² = λ - λ (φ² - 1)²`, the measure `ρ_{λ,2λ}` is proportional to
`exp (-λ (φ² - 1)²) dφ`. Its normalizer is at least `e^{λ - 9} / √λ`, while its weight away from
`±1` is at most `e^{λ - λ δ²}` times a Gaussian, so it concentrates on `±1` as `λ → ∞`. -/

/-- The double-well form of the φ⁴ exponent at `b = 2 λ`. -/
private theorem neg_mul_pow_four_add_two_mul_mul_sq (lam φ : ℝ) :
    -lam * φ ^ 4 + 2 * lam * φ ^ 2 = lam - lam * (φ ^ 2 - 1) ^ 2 := by
  ring

/-- The factorization `(φ² - 1)² = (|φ| - 1)² (|φ| + 1)²`. -/
private theorem sq_sub_one_sq_eq_abs (φ : ℝ) :
    (φ ^ 2 - 1) ^ 2 = (|φ| - 1) ^ 2 * (|φ| + 1) ^ 2 := by
  rw [← sq_abs φ]
  ring

/-- Comparing a φ⁴ integral with the double-well normalizer: if `N ≤ e^λ B` and `λ ≥ 1`, then
`N / ∫ exp (-λ φ⁴ + 2 λ φ²) dφ ≤ B e⁹ √λ`, because the normalizer is at least `e^{λ - 9} / √λ`
(its weight is at least `e^{λ - 9}` on `[1, 1 + λ^{-1/2}]`). -/
private theorem div_integral_exp_double_well_le (hlam : 1 ≤ lam) {N B : ℝ} (hB : 0 ≤ B)
    (hN : N ≤ Real.exp lam * B) :
    N / ∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) ≤ B * Real.exp 9 * √lam := by
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  set η := (√lam)⁻¹ with hη
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hlam)
  have hηlam : lam * η ^ 2 = 1 := by
    rw [hη, inv_pow, Real.sq_sqrt hlam0.le, mul_inv_cancel₀ hlam0.ne']
  have hint := integrable_exp_neg_mul_pow_four_add_mul_sq hlam0 (2 * lam)
  have hZ : Real.exp (lam - 9) / √lam ≤ ∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) :=
    calc Real.exp (lam - 9) / √lam = Real.exp (lam - 9) * volume.real (Icc 1 (1 + η)) := by
          rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity)),
            add_sub_cancel_left, div_eq_mul_inv]
      _ ≤ ∫ φ in Icc 1 (1 + η), Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) := by
          refine setIntegral_ge_of_const_le_real measurableSet_Icc (by simp)
            (fun φ hφ ↦ ?_) hint.integrableOn
          -- On `[1, 1 + η]`, `λ (φ² - 1)² = λ (φ - 1)² (φ + 1)² ≤ 9 λ η² = 9`.
          obtain ⟨h1, h2⟩ := hφ
          have h3 : (φ - 1) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          have h4 : (φ + 1) ^ 2 ≤ 9 := by nlinarith
          have h5 : lam * (φ ^ 2 - 1) ^ 2 ≤ 9 := by
            calc lam * (φ ^ 2 - 1) ^ 2 = lam * ((φ - 1) ^ 2 * (φ + 1) ^ 2) := by ring
              _ ≤ lam * (η ^ 2 * 9) := by gcongr
              _ = 9 := by rw [← mul_assoc, hηlam, one_mul]
          rw [Real.exp_le_exp]
          nlinarith
      _ ≤ ∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  calc N / ∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2)
      ≤ Real.exp lam * B / (Real.exp (lam - 9) / √lam) :=
        div_le_div₀ (by positivity) hN (by positivity) hZ
    _ = B * Real.exp 9 * √lam := by
        rw [Real.exp_sub]
        field_simp

/-- Away from `±1` the double-well exponent is small: if `δ ≤ ||φ| - 1|` and `λ ≥ 1`, then
`-λ φ⁴ + 2 λ φ² ≤ λ - λ δ² - δ² φ²`, since `(φ² - 1)² = (|φ| - 1)² (|φ| + 1)² ≥ δ² (1 + φ²)`. -/
private theorem neg_mul_pow_four_add_le_of_le_abs (hlam : 1 ≤ lam) {δ φ : ℝ} (hδ : 0 ≤ δ)
    (hφ : δ ≤ |(|φ| - 1)|) :
    -lam * φ ^ 4 + 2 * lam * φ ^ 2 ≤ lam - lam * δ ^ 2 - δ ^ 2 * φ ^ 2 := by
  have h1 : δ ^ 2 ≤ (|φ| - 1) ^ 2 := by
    rw [← sq_abs (|φ| - 1)]
    exact pow_le_pow_left₀ hδ hφ 2
  have h2 : 1 + φ ^ 2 ≤ (|φ| + 1) ^ 2 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have h3 : δ ^ 2 * (1 + φ ^ 2) ≤ (φ ^ 2 - 1) ^ 2 := by
    rw [sq_sub_one_sq_eq_abs]
    exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  have h4 : δ ^ 2 * φ ^ 2 ≤ lam * (δ ^ 2 * φ ^ 2) := le_mul_of_one_le_left (by positivity) hlam
  nlinarith [mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hlam)]

/-- **Concentration on `±1`.** For every `δ > 0`, the mass that `ρ_{λ,2λ}` gives to
`{φ | δ ≤ ||φ| - 1|}` tends to `0` as `λ → ∞`; it is at most `K e⁹ √λ e^{-δ² λ}`. -/
private theorem tendsto_measureReal_phi4Measure_two_mul_far {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun lam ↦ (phi4Measure lam (2 * lam)).real {φ | δ ≤ |(|φ| - 1)|}) atTop (𝓝 0) := by
  have hS : MeasurableSet {φ : ℝ | δ ≤ |(|φ| - 1)|} := measurableSet_le (by fun_prop) (by fun_prop)
  have hgauss := integrable_exp_neg_mul_sq (b := δ ^ 2) (by positivity)
  set K := ∫ φ, Real.exp (-δ ^ 2 * φ ^ 2)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (δ ^ 2)
    (by positivity)).const_mul (K * Real.exp 9)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with lam hlam
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  have hint := integrable_exp_neg_mul_pow_four_add_mul_sq hlam0 (2 * lam)
  rw [measureReal_def, phi4Measure, tilted_apply_eq_ofReal_integral' _ hS,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), integral_div]
  -- The weight on the far set is at most `e^λ (e^{-λ δ²} e^{-δ² φ²})`.
  have hN : ∫ φ in {φ | δ ≤ |(|φ| - 1)|}, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) ≤
      Real.exp lam * (Real.exp (-lam * δ ^ 2) * K) :=
    calc ∫ φ in {φ | δ ≤ |(|φ| - 1)|}, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2)
        ≤ ∫ φ in {φ | δ ≤ |(|φ| - 1)|}, Real.exp (lam - lam * δ ^ 2) *
            Real.exp (-δ ^ 2 * φ ^ 2) :=
          setIntegral_mono_on hint.integrableOn (hgauss.const_mul _).integrableOn hS
            fun φ hφ ↦ by
              rw [← Real.exp_add, Real.exp_le_exp]
              linarith [neg_mul_pow_four_add_le_of_le_abs hlam hδ.le hφ]
      _ ≤ ∫ φ, Real.exp (lam - lam * δ ^ 2) * Real.exp (-δ ^ 2 * φ ^ 2) :=
          setIntegral_le_integral (hgauss.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
      _ = Real.exp lam * (Real.exp (-lam * δ ^ 2) * K) := by
          rw [integral_const_mul, ← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  refine (div_integral_exp_double_well_le hlam (by positivity) hN).trans_eq ?_
  rw [Real.sqrt_eq_rpow]
  ring_nf

/-- The hard limit for an even bounded continuous function `g`: `∫ g dρ_{λ,2λ} → g 1`. Near `±1`,
`|g φ - g 1|` is small by continuity; the remaining mass tends to `0` by concentration. -/
private theorem tendsto_integral_phi4Measure_two_mul_of_abs (g : ℝ →ᵇ ℝ)
    (hg_abs : ∀ φ, g |φ| = g φ) :
    Tendsto (fun lam ↦ ∫ φ, g φ ∂phi4Measure lam (2 * lam)) atTop (𝓝 (g 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.mp g.continuous 1 (ε / 2) (half_pos hε)
  set S := {φ : ℝ | δ ≤ |(|φ| - 1)|}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  set C := ‖g‖
  -- Near `±1` the integrand `|g φ - g 1|` is below `ε / 2`; elsewhere it is at most `2 C`.
  have hpt (φ : ℝ) : |g φ - g 1| ≤ ε / 2 + 2 * C * S.indicator 1 φ := by
    by_cases hφ : φ ∈ S
    · rw [indicator_of_mem hφ, Pi.one_apply, mul_one]
      have h1 : |g φ| ≤ C := g.norm_coe_le_norm φ
      have h2 : |g 1| ≤ C := g.norm_coe_le_norm 1
      have h3 : |g φ - g 1| ≤ |g φ| + |g 1| := norm_sub_le (g φ) (g 1)
      linarith
    · rw [indicator_of_notMem hφ, mul_zero, add_zero, ← hg_abs φ]
      have hφ' : dist |φ| 1 < δ := by
        rw [Real.dist_eq]
        exact not_le.mp hφ
      exact (Real.dist_eq _ _ ▸ hδg |φ| hφ').le
  filter_upwards [eventually_gt_atTop 0, (tendsto_measureReal_phi4Measure_two_mul_far hδ).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / (4 * (C + 1)) by positivity))] with lam hlam hfar
  have := isProbabilityMeasure_phi4Measure hlam (2 * lam)
  have hind : Integrable (S.indicator (1 : ℝ → ℝ)) (phi4Measure lam (2 * lam)) :=
    (integrable_indicator_iff hS).mpr (integrable_const 1).integrableOn
  have hC : 0 ≤ C := norm_nonneg _
  have hsub : ∫ φ, g φ ∂phi4Measure lam (2 * lam) - g 1 =
      ∫ φ, (g φ - g 1) ∂phi4Measure lam (2 * lam) := by
    rw [integral_sub (g.integrable _) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  rw [Real.dist_eq, hsub]
  calc |∫ φ, (g φ - g 1) ∂phi4Measure lam (2 * lam)|
      ≤ ∫ φ, |g φ - g 1| ∂phi4Measure lam (2 * lam) := abs_integral_le_integral_abs
    _ ≤ ∫ φ, (ε / 2 + 2 * C * S.indicator 1 φ) ∂phi4Measure lam (2 * lam) :=
        integral_mono ((g.integrable _).sub (integrable_const _)).abs
          ((integrable_const _).add (hind.const_mul _)) hpt
    _ = ε / 2 + 2 * C * (phi4Measure lam (2 * lam)).real S := by
        rw [integral_add (integrable_const _) (hind.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul, integral_indicator_one hS]
    _ < ε := by
        have hm := measureReal_nonneg (μ := phi4Measure lam (2 * lam)) (s := S)
        have h2 : 2 * (C + 1) * (phi4Measure lam (2 * lam)).real S <
            2 * (C + 1) * (ε / (4 * (C + 1))) := by gcongr
        have h3 : 2 * (C + 1) * (ε / (4 * (C + 1))) = ε / 2 := by field_simp; ring
        linarith

/-- **The hard limit.** As `λ → ∞`, the double-well φ⁴ measures `ρ_{λ,2λ}`, proportional to
`exp (-λ (φ² - 1)²) dφ`, converge weakly to the Ising single-site measure `½ (δ₋₁ + δ₁)`: the
integral of every bounded continuous function converges. -/
theorem tendsto_integral_phi4Measure_two_mul (f : ℝ →ᵇ ℝ) :
    Tendsto (fun lam ↦ ∫ φ, f φ ∂phi4Measure lam (2 * lam)) atTop
      (𝓝 (∫ φ, f φ ∂Probability.rademacherMeasure)) := by
  -- Replace `f` by its even part `g`, which agrees with `f` against every even measure.
  set g : ℝ →ᵇ ℝ := (2⁻¹ : ℝ) • (f + f.compContinuous ⟨Neg.neg, continuous_neg⟩)
  have hg (φ : ℝ) : g φ = (f φ + f (-φ)) / 2 := by
    simp only [g, smul_add, add_apply, smul_apply, smul_eq_mul,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    ring
  have hg_abs (φ : ℝ) : g |φ| = g φ := by
    rcases abs_choice φ with h | h
    · rw [h]
    · rw [h, hg, hg, neg_neg, add_comm]
  have hsymm : (fun lam ↦ ∫ φ, g φ ∂phi4Measure lam (2 * lam)) =ᶠ[atTop]
      fun lam ↦ ∫ φ, f φ ∂phi4Measure lam (2 * lam) := by
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    have := isProbabilityMeasure_phi4Measure hlam (2 * lam)
    have hneg : Integrable (fun φ ↦ f (-φ)) (phi4Measure lam (2 * lam)) := by
      simpa only [BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk,
        Function.comp_def] using
        (f.compContinuous ⟨Neg.neg, continuous_neg⟩).integrable _
    simp_rw [hg]
    rw [integral_div, integral_add (f.integrable _) hneg, integral_neg_eq_self (fun φ ↦ f φ)]
    ring
  rw [Probability.integral_rademacherMeasure, show (1 / 2 : ℝ) • f (-1) + (1 / 2 : ℝ) • f 1 = g 1
    by rw [hg, smul_eq_mul, smul_eq_mul]; ring]
  exact (tendsto_integral_phi4Measure_two_mul_of_abs g hg_abs).congr' hsymm

/-- **The hard limit, as weak convergence of probability measures.** As `λ → ∞` through
`λ > 0`, the double-well φ⁴ probability measures `ρ_{λ,2λ}` converge in
`MeasureTheory.ProbabilityMeasure ℝ` to the Ising single-site measure `½ (δ₋₁ + δ₁)`. -/
theorem tendsto_phi4Measure_two_mul :
    Tendsto (β := ProbabilityMeasure ℝ) (fun lam : Ioi (0 : ℝ) ↦
      ⟨phi4Measure lam (2 * lam), isProbabilityMeasure_phi4Measure lam.property _⟩) atTop
      (𝓝 ⟨Probability.rademacherMeasure, inferInstance⟩) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_comp_val_Ioi_atTop.mpr (tendsto_integral_phi4Measure_two_mul f)

/-- For `λ ≥ 4 a ≥ 0`, the double-well weight times `exp (a φ²)` is dominated by `e^{λ + 2a}`
times two Gaussian weights of variance `1 / λ` centred at `±1`: with `u = |φ| - 1`,
`-λ φ⁴ + 2 λ φ² + a φ² ≤ λ - λ u² + 2 a + 2 a u² ≤ λ + 2 a - λ u² / 2`. -/
private theorem exp_double_well_mul_exp_le {a : ℝ} (ha : 0 ≤ a) (hbig : 4 * a ≤ lam) (φ : ℝ) :
    Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) * Real.exp (a * φ ^ 2) ≤
      Real.exp lam * (Real.exp (2 * a) * (Real.exp (-(lam / 2) * (φ - 1) ^ 2) +
        Real.exp (-(lam / 2) * (φ + 1) ^ 2))) := by
  have hlam0 : 0 ≤ lam := (by positivity : 0 ≤ 4 * a).trans hbig
  have h1 : (|φ| - 1) ^ 2 ≤ (φ ^ 2 - 1) ^ 2 := by
    rw [sq_sub_one_sq_eq_abs]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [abs_nonneg φ])
  have h2 : φ ^ 2 ≤ 2 + 2 * (|φ| - 1) ^ 2 := by nlinarith [sq_abs φ, sq_nonneg (|φ| - 2)]
  have h3 : -lam * φ ^ 4 + 2 * lam * φ ^ 2 + a * φ ^ 2 ≤
      lam + 2 * a + -(lam / 2) * (|φ| - 1) ^ 2 := by
    rw [neg_mul_pow_four_add_two_mul_mul_sq]
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam0, mul_le_mul_of_nonneg_left h2 ha,
      mul_nonneg (show 0 ≤ lam / 2 - 2 * a by linarith) (sq_nonneg (|φ| - 1))]
  have h4 : Real.exp (-(lam / 2) * (|φ| - 1) ^ 2) ≤
      Real.exp (-(lam / 2) * (φ - 1) ^ 2) + Real.exp (-(lam / 2) * (φ + 1) ^ 2) := by
    rcases abs_choice φ with h | h <;> rw [h]
    · linarith [Real.exp_pos (-(lam / 2) * (φ + 1) ^ 2)]
    · rw [show (-φ - 1) ^ 2 = (φ + 1) ^ 2 by ring]
      linarith [Real.exp_pos (-(lam / 2) * (φ - 1) ^ 2)]
  calc Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) * Real.exp (a * φ ^ 2)
      ≤ Real.exp (lam + 2 * a + -(lam / 2) * (|φ| - 1) ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        exact h3
    _ = Real.exp lam * (Real.exp (2 * a) * Real.exp (-(lam / 2) * (|φ| - 1) ^ 2)) := by
        rw [Real.exp_add, Real.exp_add, mul_assoc]
    _ ≤ _ := by gcongr

/-- For `λ > 0` and `λ ≥ 4 a ≥ 0`, integrating the Gaussian domination of
`exp_double_well_mul_exp_le`: `∫ exp (-λ φ⁴ + 2 λ φ²) exp (a φ²) dφ ≤ e^λ e^{2a} 2 √(2π) / √λ`. -/
private theorem integral_exp_double_well_mul_exp_le {a : ℝ} (ha : 0 ≤ a) (hbig : 4 * a ≤ lam)
    (hlam0 : 0 < lam) :
    ∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) * Real.exp (a * φ ^ 2) ≤
      Real.exp lam * (Real.exp (2 * a) * (2 * (√(2 * Real.pi) / √lam))) := by
  have hg := integrable_exp_neg_mul_sq (b := lam / 2) (by positivity)
  have hg1 : Integrable fun φ : ℝ ↦ Real.exp (-(lam / 2) * (φ - 1) ^ 2) := hg.comp_sub_right 1
  have hg2 : Integrable fun φ : ℝ ↦ Real.exp (-(lam / 2) * (φ + 1) ^ 2) := hg.comp_add_right 1
  have hg12 : Integrable fun φ : ℝ ↦
      Real.exp (-(lam / 2) * (φ - 1) ^ 2) + Real.exp (-(lam / 2) * (φ + 1) ^ 2) := hg1.add hg2
  have hgauss : ∫ φ, Real.exp (-(lam / 2) * φ ^ 2) = √(2 * Real.pi) / √lam := by
    rw [integral_gaussian, show Real.pi / (lam / 2) = 2 * Real.pi / lam by field_simp,
      Real.sqrt_div (by positivity)]
  refine (integral_mono (integrable_exp_neg_mul_pow_four_add_mul_sq_mul_exp hlam0 (2 * lam) a)
    ((hg12.const_mul _).const_mul _) (exp_double_well_mul_exp_le ha hbig)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, integral_add hg1 hg2,
    integral_sub_right_eq_self (fun φ ↦ Real.exp (-(lam / 2) * φ ^ 2)) 1,
    integral_add_right_eq_self (fun φ ↦ Real.exp (-(lam / 2) * φ ^ 2)) 1, hgauss]
  ring

/-- **Uniform quadratic exponential moments along the hard limit.** For every real `c`, the
integrals `∫ exp (c φ²) dρ_{λ,2λ}`, `λ ≥ 1`, are bounded above. -/
theorem bddAbove_integral_exp_mul_sq_phi4Measure_two_mul (c : ℝ) :
    BddAbove ((fun lam ↦ ∫ φ, Real.exp (c * φ ^ 2) ∂phi4Measure lam (2 * lam)) '' Ici 1) := by
  set a := |c|
  have ha : 0 ≤ a := abs_nonneg c
  have hK1int := integrable_exp_neg_mul_pow_four_add_mul_sq one_pos (2 + a)
  set K1 := ∫ φ, Real.exp (-1 * φ ^ 4 + (2 + a) * φ ^ 2)
  have hK1 : 0 ≤ K1 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨2 * √(2 * Real.pi) * Real.exp (2 * a) * Real.exp 9 + K1 * Real.exp 9 * √(4 * a), ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  have hlam : 1 ≤ lam := Set.mem_Ici.mp hlam
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  have hadm := isAdmissible_phi4Measure_iff (b := 2 * lam) |>.mpr (Or.inl hlam0.ne')
  -- Reduce to `c = |c|` and to a ratio of integrals against Lebesgue measure.
  have hred : ∫ φ, Real.exp (c * φ ^ 2) ∂phi4Measure lam (2 * lam) ≤
      (∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) * Real.exp (a * φ ^ 2)) /
        ∫ φ, Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) := by
    calc ∫ φ, Real.exp (c * φ ^ 2) ∂phi4Measure lam (2 * lam)
        ≤ ∫ φ, Real.exp (a * φ ^ 2) ∂phi4Measure lam (2 * lam) :=
          integral_mono (hadm.integrable_exp_mul_sq c) (hadm.integrable_exp_mul_sq a) fun φ ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg φ))
      _ = _ := by
          rw [integral_phi4Measure, ← integral_div]
          congr 1
          funext φ
          rw [smul_eq_mul, div_mul_eq_mul_div]
  refine hred.trans ?_
  rcases le_or_gt (4 * a) lam with hbig | hsmall
  · -- For `λ ≥ 4 |c|`, two Gaussians of variance `1 / λ` dominate the integrand.
    refine (div_integral_exp_double_well_le hlam (by positivity)
      (integral_exp_double_well_mul_exp_le ha hbig hlam0)).trans ?_
    have : 0 ≤ K1 * Real.exp 9 * √(4 * a) := by positivity
    have heq : Real.exp (2 * a) * (2 * (√(2 * Real.pi) / √lam)) * Real.exp 9 * √lam =
        2 * √(2 * Real.pi) * Real.exp (2 * a) * Real.exp 9 := by
      field_simp
    linarith
  · -- For `1 ≤ λ < 4 |c|`, `λ (φ² - 1)² ≥ (φ² - 1)²` gives a bound independent of `λ`.
    have hpt (φ : ℝ) : Real.exp (-lam * φ ^ 4 + 2 * lam * φ ^ 2) * Real.exp (a * φ ^ 2) ≤
        Real.exp lam * Real.exp (-1 * φ ^ 4 + (2 + a) * φ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, neg_mul_pow_four_add_two_mul_mul_sq]
      nlinarith [le_mul_of_one_le_left (sq_nonneg (φ ^ 2 - 1)) hlam]
    refine (div_integral_exp_double_well_le hlam hK1
      ((integral_mono (integrable_exp_neg_mul_pow_four_add_mul_sq_mul_exp hlam0 (2 * lam) a)
        (hK1int.const_mul _) hpt).trans_eq (integral_const_mul _ _))).trans ?_
    have : K1 * Real.exp 9 * √lam ≤ K1 * Real.exp 9 * √(4 * a) := by
      gcongr
    have : 0 ≤ 2 * √(2 * Real.pi) * Real.exp (2 * a) * Real.exp 9 := by positivity
    linarith

end TauCeti.LatticeFieldTheory
