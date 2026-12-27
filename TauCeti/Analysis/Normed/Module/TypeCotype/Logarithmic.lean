/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
public import TauCeti.Analysis.Normed.Module.TypeCotype.Interpolation
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
public import TauCeti.Analysis.Normed.Module.RademacherSum.Supremum
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.RCLike.Pi
import TauCeti.Analysis.Normed.Module.RademacherSum.Bochner
import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pi
import TauCeti.Probability.Distributions.Gaussian.Complexification.Embedding

/-!
# Logarithmic upper bounds for type of finite supremum products

The type-two constant of a supremum product of `N` copies of a space of type two with
constant `C` is at most `C * √(max 2 (2 * exp 1 * log N))`. Real signs over real normed
spaces and complex phases over complex normed spaces are covered; scalars and inner product
spaces have type two with constant one. The auxiliary estimate at any moment `s ≥ 2` has
multiplier `C * √(s - 1) * N ^ (1 / s)`, allowing the moment to be chosen for the dimension.
Interpolating the type-two and type-one bounds gives, for scalar supremum spaces over either
field, the type-`p` bound `max 2 (2 * exp 1 * log N) ^ (1 / p')` for `1 ≤ p ≤ 2`.
This estimate holds at every random moment at most `p'`; for type-two fibres, the
interpolated product estimate retains the fibre constant to the power `2 / p'`.
The interpolation itself is complex, so for a real fibre of type two the estimate passes through
its Gaussian complexification, which has type two with the same constant and contains the real
fibre isometrically.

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

/-- Interpolation gives the logarithmic type bound for a finite supremum product of complex
spaces of type two. It also bounds every random moment up to the conjugate exponent. -/
private theorem tau_pi_rademacherMeasure_le_log_rpow_of_complex (hE : HasType E 2 C)
    {p q s : ℝ≥0∞} [p.HolderConjugate q] (hq : 2 ≤ q) (hs : s ≤ q) :
    tau (κ → E) Probability.rademacherMeasure p s ≤
      ENNReal.ofReal (C * Real.sqrt
        (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) ^ (2 * (q⁻¹).toReal) := by
  let D : ℝ≥0 := ⟨C * Real.sqrt
    (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))), by positivity⟩
  have hD : tau (κ → E) Probability.rademacherMeasure 2 2 ≤ D := by
    rw [ENNReal.coe_nnreal_eq]
    exact tau_pi_rademacherMeasure_two_le_sqrt_log (κ := κ) hE
  have h := tau_le_rpow_of_tau_two_le (p := p)
    (isUnitLaw_rademacherMeasure.ae_norm_eq_one.mono fun _ hz ↦ hz.le) hq hs hD
  rw [ENNReal.coe_nnreal_eq] at h
  exact h

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
/-- If a real normed space `E` has type two with constant `C`, then for conjugate exponents
`p` and `q ≥ 2` the real-sign type-`p` constant of a finite supremum product of `N` copies of
`E` is at most `(C * √(max 2 (2 * exp 1 * log N))) ^ (2 / q)`, at every moment at most `q`. -/
theorem tau_pi_rademacherMeasure_le_log_rpow (hE : HasType E 2 C)
    {p q s : ℝ≥0∞} [p.HolderConjugate q] (hq : 2 ≤ q) (hs : s ≤ q) :
    tau (κ → E) Probability.rademacherMeasure p s ≤
      ENNReal.ofReal (C * Real.sqrt
        (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) ^ (2 * (q⁻¹).toReal) := by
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
    (tau_pi_rademacherMeasure_le_log_rpow_of_complex hG hq hs)

end

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If a complex normed space `E` has type two with constant `C`, the phase type-two constant
of a finite supremum product of copies of `E` satisfies the same logarithmic upper bound as its
real-sign constant. -/
theorem tau_pi_phaseLaw_two_le_sqrt_log (hE : HasType E 2 C) :
    tau (κ → E) phaseLaw 2 2 ≤
      ENNReal.ofReal
        (C * Real.sqrt (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) :=
  tau_phaseLaw_le_rademacherMeasure.trans (tau_pi_rademacherMeasure_two_le_sqrt_log hE)

/-- The phase type-`p` constant of a finite supremum product of complex type-two spaces
satisfies the same interpolated logarithmic bound as its real-sign constant, at every moment
up to the conjugate exponent. -/
theorem tau_pi_phaseLaw_le_log_rpow (hE : HasType E 2 C)
    {p q s : ℝ≥0∞} [p.HolderConjugate q] (hq : 2 ≤ q) (hs : s ≤ q) :
    tau (κ → E) phaseLaw p s ≤
      ENNReal.ofReal (C * Real.sqrt
        (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) ^ (2 * (q⁻¹).toReal) :=
  tau_phaseLaw_le_rademacherMeasure.trans (tau_pi_rademacherMeasure_le_log_rpow hE hq hs)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- For `1 ≤ p ≤ 2`, the real-sign type-`p` constant of complex scalar `ℓ∞` with `N`
coordinates is at most `max(2, 2 * exp 1 * log N) ^ (1 / p')`. The bound holds at every
moment at most `p'`, including the matched moment `p`. -/
theorem tau_complex_pi_rademacherMeasure_le_log_rpow {p q s : ℝ≥0∞}
    [p.HolderConjugate q] (hq : 2 ≤ q) (hs : s ≤ q) :
    tau (κ → ℂ) Probability.rademacherMeasure p s ≤
      ENNReal.ofReal ((max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))) ^
        (q⁻¹).toReal) := by
  have h := tau_pi_rademacherMeasure_le_log_rpow (κ := κ) (p := p)
    (hasType_two_of_innerProductSpace ℂ ℂ) hq hs
  simp only [NNReal.coe_one, one_mul] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by positivity),
    ← Real.rpow_div_two_eq_sqrt _ (by positivity)]
  congr 2
  ring

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The phase type-`p` constant of complex scalar `ℓ∞` with `N` coordinates is at most
`max(2, 2 * exp 1 * log N) ^ (1 / p')`, at every moment at most `p'`. -/
theorem tau_complex_pi_phaseLaw_le_log_rpow {p q s : ℝ≥0∞}
    [p.HolderConjugate q] (hq : 2 ≤ q) (hs : s ≤ q) :
    tau (κ → ℂ) phaseLaw p s ≤
      ENNReal.ofReal ((max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))) ^
        (q⁻¹).toReal) :=
  tau_phaseLaw_le_rademacherMeasure.trans (tau_complex_pi_rademacherMeasure_le_log_rpow hq hs)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The real-sign type-`p` constant of real scalar `ℓ∞` with `N` coordinates is at most
`max(2, 2 * exp 1 * log N) ^ (1 / p')`, at every moment at most `p'`. -/
theorem tau_real_pi_rademacherMeasure_le_log_rpow {p q s : ℝ≥0∞}
    [p.HolderConjugate q] (hq : 2 ≤ q) (hs : s ≤ q) :
    tau (κ → ℝ) Probability.rademacherMeasure p s ≤
      ENNReal.ofReal ((max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ))) ^
        (q⁻¹).toReal) := by
  exact (piOfRealLI ℂ κ).tau_le.trans (tau_complex_pi_rademacherMeasure_le_log_rpow hq hs)

end TypeCotype

end TauCeti
