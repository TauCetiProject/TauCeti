/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Analysis.Polynomial.MahlerMeasure.Circle
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# The Mahler measure in several variables as an integral of one-variable Mahler measures

Let `τ` be finite and let `P ∈ ℂ[x_none, xᵢ : i ∈ τ]`, regarded through
`MvPolynomial.optionEquivLeft` as a polynomial in `x_none` with coefficients in `ℂ[xᵢ : i ∈ τ]`.
By Fubini's theorem, the logarithmic Mahler measure `m(P)` is the integral over `t ∈ [0,1]^τ` of the
one-variable logarithmic Mahler measure of the slice of `P` at `xᵢ = e^{2πi tᵢ}`.

Let `d` be the degree of `P` in `x_none`, and let `P_j` be a nonzero coefficient of `x_none ^ j` in
`P`. The one-variable bound for the coefficients of the slice gives
`‖P_j(e^{2πi t})‖ ≤ (d choose j) M(slice at t)`; taking logarithms and integrating,
`m(P_j) ≤ log (d choose j) + m(P)`. In particular `m(c) ≤ m(P)` for the leading coefficient `c` of
`P` in `x_none`.

## Main results

* `MvPolynomial.integrableOn_logMahlerMeasure_map_eval_torusPoint`: the logarithmic Mahler measure
  of the slice at `e^{2πi t}` is an integrable function of `t ∈ [0,1]^τ`.
* `MvPolynomial.logMahlerMeasure_eq_integral_logMahlerMeasure`: its integral is `m(P)`.
* `MvPolynomial.logMahlerMeasure_X_none_mul_add`: for `A, B ∈ ℂ[xᵢ : i ∈ τ]`,
  `m(x_none A + B) = ∫_{[0,1]^τ} log max(‖A(e^{2πi t})‖, ‖B(e^{2πi t})‖) dt`;
  `MvPolynomial.logMahlerMeasure_X_none_mul_add_of_le`,
  `MvPolynomial.logMahlerMeasure_X_none_mul_add_of_ge`: so `m(x_none A + B)` is `m(B)` when
  `‖A‖ ≤ ‖B‖` on the torus, and `m(A)` when `‖B‖ ≤ ‖A‖` on the torus.
* `MvPolynomial.logMahlerMeasure_coeff_optionEquivLeft_le`: `m(P_j) ≤ log (d choose j) + m(P)` for a
  nonzero coefficient `P_j` of `x_none ^ j` in `P`, `d` the degree of `P` in `x_none`.
* `MvPolynomial.logMahlerMeasure_leadingCoeff_le`: `m(c) ≤ m(P)` for the leading coefficient `c` of
  `P` in `x_none`.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, p. 31 (the iterated formula, for quasi-monic polynomials) and (8.5), p. 101 (the leading
  coefficient bound, for irreducible polynomials).
-/

public section

open MeasureTheory

namespace MvPolynomial

variable {τ : Type*} [Fintype τ]

/-- Adjoining the angle `s` of `x_none` to the angles `y` of the other variables carries the
product of the uniform measures on `[0,1]^τ` and `[0,1]` to the uniform measure on
`[0,1]^(Option τ)`. -/
private theorem measurePreserving_piOptionEquivProd_symm_restrict_Icc :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd fun _ : Option τ ↦ ℝ).symm
      ((volume.restrict (Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc 0 1)))
      (volume.restrict (Set.univ.pi fun _ : Option τ ↦ Set.Icc (0 : ℝ) 1)) :=
  measurePreserving_piOptionEquivProd_symm_restrict_pi (fun _ ↦ volume) fun _ ↦ Set.Icc 0 1

omit [Fintype τ] in
/-- Evaluating `P` at the torus point with angle `s` for `x_none` and angles `y` for the other
variables evaluates the slice of `P` at `y` at the circle point of `s`. -/
private theorem eval_torusPoint_piOptionEquivProd_symm (P : MvPolynomial (Option τ) ℂ)
    (y : τ → ℝ) (s : ℝ) :
    eval (torusPoint ((MeasurableEquiv.piOptionEquivProd fun _ : Option τ ↦ ℝ).symm (y, s))) P =
      ((optionEquivLeft ℂ τ P).map (eval (torusPoint y))).eval
        (Complex.exp (2 * Real.pi * Complex.I * s)) := by
  rw [← optionEquivLeft_elim_eval, MeasurableEquiv.piOptionEquivProd_symm_apply]
  congr 2
  funext o
  cases o <;> simp only [torusPoint_apply, Option.elim]

/-- In the coordinates `(y, s)`, with `s` the angle of `x_none`, the integrand `log ‖P(e^{2πi t})‖`
is integrable. -/
private theorem integrable_log_norm_eval_slice (P : MvPolynomial (Option τ) ℂ) :
    Integrable (fun p : (τ → ℝ) × ℝ ↦ Real.log
        ‖((optionEquivLeft ℂ τ P).map (eval (torusPoint p.1))).eval
          (Complex.exp (2 * Real.pi * Complex.I * p.2))‖)
      ((volume.restrict (Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc 0 1))) := by
  have h := measurePreserving_piOptionEquivProd_symm_restrict_Icc.integrable_comp_of_integrable
    (integrableOn_log_norm_eval_torusPoint P)
  simpa only [Function.comp_def, ← eval_torusPoint_piOptionEquivProd_symm] using h

/-- The logarithmic Mahler measure of the slice of `P ∈ ℂ[x_none, xᵢ : i ∈ τ]` at
`xᵢ = e^{2πi tᵢ}` is an integrable function of `t ∈ [0,1]^τ`. -/
theorem integrableOn_logMahlerMeasure_map_eval_torusPoint (P : MvPolynomial (Option τ) ℂ) :
    IntegrableOn (fun t : τ → ℝ ↦
        ((optionEquivLeft ℂ τ P).map (eval (torusPoint t))).logMahlerMeasure)
      (Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1) := by
  simpa only [IntegrableOn, Polynomial.integral_log_norm_eval_exp_two_pi_I_mul] using
    (integrable_log_norm_eval_slice P).integral_prod_left

/-- **Jensen's formula in one variable, integrated** (Brunault–Zudilin, p. 31, in the quasi-monic
case): `m(P)`, for `P ∈ ℂ[x_none, xᵢ : i ∈ τ]`, is the integral over `t ∈ [0,1]^τ` of the
one-variable logarithmic Mahler measure of the slice of `P` at `xᵢ = e^{2πi tᵢ}`, a polynomial in
`x_none`. -/
theorem logMahlerMeasure_eq_integral_logMahlerMeasure (P : MvPolynomial (Option τ) ℂ) :
    logMahlerMeasure P = ∫ t in Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1,
      ((optionEquivLeft ℂ τ P).map (eval (torusPoint t))).logMahlerMeasure := by
  rw [logMahlerMeasure_def,
    ← measurePreserving_piOptionEquivProd_symm_restrict_Icc.integral_comp' (g := fun t ↦
      Real.log ‖eval (torusPoint t) P‖)]
  simp only [← Polynomial.integral_log_norm_eval_exp_two_pi_I_mul]
  rw [← integral_prod _ (integrable_log_norm_eval_slice P)]
  simp only [← eval_torusPoint_piOptionEquivProd_symm, Prod.mk.eta]

/-- **Polynomials linear in one variable**: for `A, B ∈ ℂ[xᵢ : i ∈ τ]`, the logarithmic Mahler
measure of `x_none A + B` is the integral over `t ∈ [0,1]^τ` of
`log max(‖A(e^{2πi t})‖, ‖B(e^{2πi t})‖)`. -/
theorem logMahlerMeasure_X_none_mul_add (A B : MvPolynomial τ ℂ) :
    logMahlerMeasure (X none * rename some A + rename some B) =
      ∫ t in Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1,
        Real.log (max ‖eval (torusPoint t) A‖ ‖eval (torusPoint t) B‖) := by
  rw [logMahlerMeasure_eq_integral_logMahlerMeasure]
  congr 1
  funext t
  simp [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, mul_comm Polynomial.X]

/-- If `‖A‖ ≤ ‖B‖` on the torus, then `m(x_none A + B) = m(B)`. -/
theorem logMahlerMeasure_X_none_mul_add_of_le {A B : MvPolynomial τ ℂ}
    (h : ∀ t, ‖eval (torusPoint t) A‖ ≤ ‖eval (torusPoint t) B‖) :
    logMahlerMeasure (X none * rename some A + rename some B) = logMahlerMeasure B := by
  simp_rw [logMahlerMeasure_X_none_mul_add, max_eq_right (h _), logMahlerMeasure_def]

/-- If `‖B‖ ≤ ‖A‖` on the torus, then `m(x_none A + B) = m(A)`. -/
theorem logMahlerMeasure_X_none_mul_add_of_ge {A B : MvPolynomial τ ℂ}
    (h : ∀ t, ‖eval (torusPoint t) B‖ ≤ ‖eval (torusPoint t) A‖) :
    logMahlerMeasure (X none * rename some A + rename some B) = logMahlerMeasure A := by
  simp_rw [logMahlerMeasure_X_none_mul_add, max_eq_left (h _), logMahlerMeasure_def]

/-- **The coefficient bound, one variable at a time**: for `P ∈ ℂ[x_none, xᵢ : i ∈ τ]` of degree `d`
in `x_none` and a nonzero coefficient `P_j ∈ ℂ[xᵢ : i ∈ τ]` of `x_none ^ j` in `P`,
`m(P_j) ≤ log (d choose j) + m(P)`. -/
theorem logMahlerMeasure_coeff_optionEquivLeft_le {P : MvPolynomial (Option τ) ℂ} {j : ℕ}
    (hj : (optionEquivLeft ℂ τ P).coeff j ≠ 0) :
    logMahlerMeasure ((optionEquivLeft ℂ τ P).coeff j) ≤
      Real.log ((P.degreeOf none).choose j) + logMahlerMeasure P := by
  have hchoose : 0 < (P.degreeOf none).choose j := Nat.choose_pos <| by
    rw [← natDegree_optionEquivLeft]
    exact Polynomial.le_natDegree_of_ne_zero hj
  set K := Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1
  have : IsProbabilityMeasure (volume.restrict K) := ⟨by simp [K, Real.volume_Icc_pi]⟩
  have hint := integrableOn_logMahlerMeasure_map_eval_torusPoint P
  calc logMahlerMeasure ((optionEquivLeft ℂ τ P).coeff j)
      ≤ ∫ t in K, (Real.log ((P.degreeOf none).choose j) +
          ((optionEquivLeft ℂ τ P).map (eval (torusPoint t))).logMahlerMeasure) := by
        rw [logMahlerMeasure_def]
        refine integral_mono_ae (integrableOn_log_norm_eval_torusPoint _)
          ((integrable_const _).add hint) (ae_restrict_of_ae ?_)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_setOf_eval_torusPoint_eq_zero hj)]
          with t ht
        -- Mathlib's bound for the coefficient of `x_none ^ j` of the slice at `t`.
        set q := (optionEquivLeft ℂ τ P).map (eval (torusPoint t))
        have hqj : q.coeff j = eval (torusPoint t) ((optionEquivLeft ℂ τ P).coeff j) :=
          Polynomial.coeff_map _ _
        have hq : q ≠ 0 := fun h ↦ ht (by rw [← hqj, h, Polynomial.coeff_zero])
        have hle : ‖q.coeff j‖ ≤ (P.degreeOf none).choose j * q.mahlerMeasure :=
          (q.norm_coeff_le_choose_mul_mahlerMeasure j).trans <| by
            gcongr
            · exact q.mahlerMeasure_nonneg
            · exact natDegree_optionEquivLeft ℂ P ▸ Polynomial.natDegree_map_le
        have hpos : 0 < ‖q.coeff j‖ := norm_pos_iff.2 (hqj ▸ ht)
        rw [← hqj, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
          ← Real.log_mul (by exact_mod_cast hchoose.ne')
            (Polynomial.mahlerMeasure_pos_of_ne_zero hq).ne']
        exact Real.log_le_log hpos hle
    _ = _ := by
        rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
          logMahlerMeasure_eq_integral_logMahlerMeasure]

/-- **The leading coefficient bound** (compare Brunault–Zudilin, (8.5), p. 101, for irreducible
`P`): the logarithmic Mahler measure of the leading coefficient of `P ∈ ℂ[x_none, xᵢ : i ∈ τ]` in
`x_none` is at most `m(P)`. For `P = 0` both sides are `0`. -/
theorem logMahlerMeasure_leadingCoeff_le (P : MvPolynomial (Option τ) ℂ) :
    logMahlerMeasure (optionEquivLeft ℂ τ P).leadingCoeff ≤ logMahlerMeasure P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have h := logMahlerMeasure_coeff_optionEquivLeft_le (P := P)
    (j := (optionEquivLeft ℂ τ P).natDegree) (by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr
        ((map_ne_zero_iff _ (optionEquivLeft ℂ τ).injective).mpr hP))
  rw [Polynomial.coeff_natDegree] at h
  simpa [natDegree_optionEquivLeft] using h

end MvPolynomial
