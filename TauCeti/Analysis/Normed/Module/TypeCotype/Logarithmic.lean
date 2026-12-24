/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
public import TauCeti.Analysis.Normed.Module.RademacherSum.Supremum
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
import TauCeti.Analysis.Normed.Module.TypeCotype.Interpolation
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.Normed.Module.RademacherSum.Bochner
import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pi
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Probability.Distributions.Gaussian.Complexification.Embedding

/-!
# Logarithmic upper bounds for type of finite supremum products

The type-two constant of a supremum product of `N` copies of a space of type two with
constant `C` is at most `C * √(max 2 (2 * exp 1 * log N))`. Real signs over real normed
spaces and complex phases over complex normed spaces are covered; scalars and inner product
spaces have type two with constant one. The auxiliary estimate at any moment `s ≥ 2` has
multiplier `C * √(s - 1) * N ^ (1 / s)`, allowing the moment to be chosen for the dimension.

Interpolating this type-two bound with the type-one bound `1` by the Riesz–Thorin theorem
gives, for `1 ≤ p ≤ 2` and a complex space of type two with constant `C`, the type-`p` bound
`(C ^ 2 * max 2 (2 * exp 1 * log N)) ^ (1 - 1 / p)`. A real space of type two with constant `C`
embeds real-isometrically into its Gaussian complexification, which has type two with the same
constant, so the real-sign bound holds for every real space of type two; for complex spaces it
also holds for complex phases. For the real space `ℓ∞_N` it reads
`max 2 (2 * exp 1 * log N) ^ (1 - 1 / p)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 59–62.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {C : ℝ≥0}

section

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every real `s ≥ 2`, the second Rademacher moment of vectors in a finite
supremum product of copies of a space of type two with constant `C`, with `N` coordinates,
is at most `C * √(s - 1) * N ^ (1 / s)` times the ℓ² norm of the vectors. -/
theorem rademacherMoment_two_pi_le_sqrt_mul (hE : HasType E 2 C) {s : ℝ} (hs : 2 ≤ s)
    (x : ι → κ → E) :
    rademacherMoment 2 x ≤ C * Real.sqrt (s - 1) * (Fintype.card κ : ℝ) ^ (1 / s) *
      ‖WithLp.toLp 2 x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hcol (j : κ) : rademacherMoment s (fun i ↦ x i j) ≤
      Real.sqrt (s - 1) * (C * ‖WithLp.toLp 2 x‖) := by
    calc
      _ ≤ Real.sqrt (s - 1) * rademacherMoment 2 (fun i ↦ x i j) := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using
          rademacherMoment_le_sqrt_mul (by norm_num : (1 : ℝ) < 2) hs
          (fun i ↦ x i j)
      _ ≤ _ := by
        rw [rademacherMoment_two]
        refine mul_le_mul_of_nonneg_left ((hE.rademacherSecondMoment_le _).trans ?_)
          (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (PiLp.norm_mono fun i ↦ norm_le_pi_norm (x i) j) C.coe_nonneg
  calc
    _ ≤ rademacherMoment s x := rademacherMoment_mono_exponent (by norm_num) hs x
    _ ≤ _ := (rademacherMoment_pi_le_norm_toLp (by linarith) x).trans <| calc
      _ ≤ (Fintype.card κ : ℝ) ^ (1 / s) *
          ‖fun j ↦ rademacherMoment s (fun i ↦ x i j)‖ := by
        simpa only [WithLp.ofLp_toLp, ENNReal.toReal_top, div_zero, sub_zero,
          PiLp.norm_toLp, ENNReal.toReal_ofReal (by linarith : 0 ≤ s)] using
          PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm (p := .ofReal s)
            (WithLp.toLp ∞ (fun j ↦ rademacherMoment s (fun i ↦ x i j)))
            (by positivity) le_top (fun _ ↦ norm_nonneg _)
      _ ≤ (Fintype.card κ : ℝ) ^ (1 / s) *
          (Real.sqrt (s - 1) * (C * ‖WithLp.toLp 2 x‖)) := by
        refine mul_le_mul_of_nonneg_left
          ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_) (by positivity)
        simpa only [Real.norm_of_nonneg (rademacherMoment_nonneg _ _)] using hcol j
      _ = _ := by ring

end

namespace TypeCotype

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
/-- If `E` has type two with constant `C`, the real-sign type-two constant of a finite
supremum product of copies of `E` is bounded using any finite moment at least two. -/
theorem tau_pi_rademacherMeasure_two_le_sqrt_mul (hE : HasType E 2 C) {s : ℝ} (hs : 2 ≤ s) :
    tau (κ → E) Probability.rademacherMeasure 2 2 ≤
      ENNReal.ofReal (C * Real.sqrt (s - 1) * (Fintype.card κ : ℝ) ^ (1 / s)) := by
  refine tau_le_iff.mpr fun n x ↦ ?_
  rw [Measure.lawNorm_rademacherMeasure_two, ← rademacherMoment_two]
  simpa only [ENNReal.ofReal_mul (by positivity :
    0 ≤ (C : ℝ) * Real.sqrt (s - 1) * (Fintype.card κ : ℝ) ^ (1 / s))] using
      ENNReal.ofReal_le_ofReal (rademacherMoment_two_pi_le_sqrt_mul hE hs x)

private theorem sqrt_log_mul_rpow_le {N : ℝ} (hN : 3 ≤ N) :
    Real.sqrt (2 * Real.log N - 1) * N ^ (1 / (2 * Real.log N)) ≤
      Real.sqrt (2 * Real.exp 1 * Real.log N) := by
  have hN₀ : 0 < N := by linarith
  have hlog : 1 < Real.log N := Real.one_lt_log_of_three_le hN
  have heq : N ^ (1 / (2 * Real.log N)) = Real.exp (1 / 2) := by
    rw [Real.rpow_def_of_pos hN₀]
    congr 1
    field_simp
  rw [heq, Real.exp_half, ← Real.sqrt_mul (by linarith : 0 ≤ 2 * Real.log N - 1)]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.exp_pos (1 : ℝ)]

omit [Fintype ι] [DecidableEq ι] in
/-- If `E` has type two with constant `C`, the real-sign type-two constant of a finite
supremum product of `N` copies of `E` is at most `C * √(max 2 (2 * exp 1 * log N))`. -/
theorem tau_pi_rademacherMeasure_two_le_sqrt_log (hE : HasType E 2 C) :
    tau (κ → E) Probability.rademacherMeasure 2 2 ≤
      ENNReal.ofReal
        (C * Real.sqrt (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) := by
  by_cases hN : Fintype.card κ ≤ 2
  · refine (tau_pi_rademacherMeasure_two_le_sqrt_mul (κ := κ) hE
      (by norm_num : (2 : ℝ) ≤ 2)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, mul_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((by exact_mod_cast hN : (Fintype.card κ : ℝ) ≤ 2).trans (le_max_left _ _)))
      C.coe_nonneg
  · have hN' : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 3 ≤ Fintype.card κ)
    have hlog : 1 ≤ Real.log (Fintype.card κ) := (Real.one_lt_log_of_three_le hN').le
    refine (tau_pi_rademacherMeasure_two_le_sqrt_mul (κ := κ) hE
      (by linarith : 2 ≤ 2 * Real.log (Fintype.card κ))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sqrt_log_mul_rpow_le hN').trans
      (Real.sqrt_le_sqrt (le_max_right _ _))) C.coe_nonneg

end

section

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If a complex normed space `E` has type two with constant `C`, the phase type-two constant
of a finite supremum product of copies of `E` satisfies the same logarithmic upper bound as its
real-sign constant. -/
theorem tau_pi_phaseLaw_two_le_sqrt_log (hE : HasType E 2 C) :
    tau (κ → E) phaseLaw 2 2 ≤
      ENNReal.ofReal
        (C * Real.sqrt (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) :=
  tau_phaseLaw_le_rademacherMeasure.trans (tau_pi_rademacherMeasure_two_le_sqrt_log hE)

omit [Fintype ι] [DecidableEq ι] in
/-- The real-sign type-`p` bound for finite supremum products of a complex space of type two,
by interpolating its type-two bound with the type-one bound `1`. -/
private theorem tau_pi_rademacherMeasure_le_log_rpow_of_complex (hE : HasType E 2 C) {p : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    tau (κ → E) Probability.rademacherMeasure (.ofReal p) (.ofReal p) ≤
      ENNReal.ofReal
        ((C ^ 2 * max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))) ^ (1 - p⁻¹)) := by
  set M := max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))
  -- The type-one endpoint: signs have norm one.
  have h₀ : tau (κ → E) Probability.rademacherMeasure 1 1 ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
    tau_one_le_one_of_ae_norm_le_one
      (isUnitLaw_rademacherMeasure.ae_norm_eq_one.mono fun _ h ↦ h.le)
  -- The type-two endpoint, with `C * √M = √(C ^ 2 * M)`.
  have hsqrt : (C : ℝ) * Real.sqrt M = Real.sqrt (C ^ 2 * M) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq C.coe_nonneg]
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ≥0, (M₁ : ℝ) = Real.sqrt (C ^ 2 * M) :=
    ⟨⟨_, Real.sqrt_nonneg _⟩, rfl⟩
  have h₁ : tau (κ → E) Probability.rademacherMeasure 2 2 ≤ M₁ := by
    rw [← ENNReal.ofReal_coe_nnreal, hM₁, ← hsqrt]
    exact tau_pi_rademacherMeasure_two_le_sqrt_log hE
  rcases hp₁.eq_or_lt with rfl | hp₁
  · simpa using h₀
  rcases hp₂.eq_or_lt with rfl | hp₂
  · rw [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ENNReal.ofReal_ofNat,
      ← hM₁, ENNReal.ofReal_coe_nnreal]
    exact h₁
  -- In between, interpolate with `θ = 2 * (1 - 1 / p)`, so that `1 / p = (1 - θ) + θ / 2`.
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hθ : 2 * (1 - p⁻¹) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h₁' : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp₁
    have h₂' : 2⁻¹ < p⁻¹ := inv_strictAnti₀ hp₀ hp₂
    constructor <;> linarith
  have hinv : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - 2 * (1 - p⁻¹)) * 1⁻¹ +
      ENNReal.ofReal (2 * (1 - p⁻¹)) * 2⁻¹ :=
    inv_eq_of_inv_toReal_eq (ENNReal.ofReal_pos.2 hp₀).ne' one_ne_zero two_ne_zero
      (Set.Ioo_subset_Icc_self hθ) (by
        rw [ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        ring)
  refine (tau_le_rpow_mul_rpow le_rfl one_le_two hθ hinv hinv h₀ h₁).trans_eq ?_
  rw [NNReal.one_rpow, one_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, hM₁,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
/-- If a real normed space `E` has type two with constant `C`, then for `1 ≤ p ≤ 2` the
real-sign type-`p` constant of a finite supremum product of `N` copies of `E` is at most
`(C ^ 2 * max 2 (2 * exp 1 * log N)) ^ (1 - 1 / p)`. -/
theorem tau_pi_rademacherMeasure_le_log_rpow (hE : HasType E 2 C) {p : ℝ} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ 2) :
    tau (κ → E) Probability.rademacherMeasure (.ofReal p) (.ofReal p) ≤
      ENNReal.ofReal
        ((C ^ 2 * max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))) ^ (1 - p⁻¹)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  -- The Gaussian complexification embeds real-isometrically into an `L²` space of `E`-valued
  -- functions, so it has type two with the same constant.
  have hG : HasType (GaussianComplexification 2 E) 2 C := by
    have h := hE.lp (μ := (ProbabilityTheory.gaussianReal 0 1).prod
      (ProbabilityTheory.gaussianReal 0 1)) (r := 2) le_rfl
    rw [min_self] at h
    exact h.of_linearIsometry GaussianComplexification.toGaussianLpₗᵢ
  -- The coordinatewise real embedding into the complexification does not increase `τ`.
  exact (LinearIsometry.piMap fun _ : κ ↦ GaussianComplexification.ofRealLI).tau_le.trans
    (tau_pi_rademacherMeasure_le_log_rpow_of_complex hG hp₁ hp₂)

omit [Fintype ι] [DecidableEq ι] in
/-- For `1 ≤ p ≤ 2`, the real-sign type-`p` constant of the real space `ℓ∞_N` is at most
`max 2 (2 * exp 1 * log N) ^ (1 - 1 / p)`. -/
theorem tau_pi_real_rademacherMeasure_le_log_rpow {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    tau (κ → ℝ) Probability.rademacherMeasure (.ofReal p) (.ofReal p) ≤
      ENNReal.ofReal (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)) ^ (1 - p⁻¹)) := by
  simpa using tau_pi_rademacherMeasure_le_log_rpow (E := ℝ) (C := 1)
    (hasType_two_of_innerProductSpace ℝ ℝ) hp₁ hp₂

end

omit [Fintype ι] [DecidableEq ι] in
/-- If a complex normed space `E` has type two with constant `C`, then for `1 ≤ p ≤ 2` the
phase type-`p` constant of a finite supremum product of `N` copies of `E` satisfies the same
bound `(C ^ 2 * max 2 (2 * exp 1 * log N)) ^ (1 - 1 / p)` as its real-sign constant. -/
theorem tau_pi_phaseLaw_le_log_rpow [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : HasType E 2 C) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    tau (κ → E) phaseLaw (.ofReal p) (.ofReal p) ≤
      ENNReal.ofReal
        ((C ^ 2 * max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))) ^ (1 - p⁻¹)) :=
  tau_phaseLaw_le_rademacherMeasure.trans (tau_pi_rademacherMeasure_le_log_rpow hE hp₁ hp₂)

end TypeCotype

end TauCeti
