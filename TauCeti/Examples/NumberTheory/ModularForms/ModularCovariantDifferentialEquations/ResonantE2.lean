/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.SecondOrderFrobenius
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.CuspFunction

/-!
# A resonant second-order Serre equation with a logarithmic solution

The second-order Serre operator of weight `12` with constant first coefficient `B₁ = 7 / 6` and
`B₀ = 0` has, in the cusp coordinate `q`, a regular singular point at `q = 0` whose indicial
roots `0` and `1` differ by an integer. This file builds an actual function on the upper
half-plane whose cusp function is, on the slit disc of radius `1 / 2`, the resonant Frobenius
expression

`∑ bₛ qˢ + c q (∑ aₛ qˢ) log q`,

and proves that it solves the Serre equation there, with logarithmic coefficient `c = 4`. The
coefficient series of the equation come from the `q`-expansion of `E₂`; convergence of the
Frobenius series and the equation are the native regular-singular-point theory. Nothing is
claimed about modularity of the coefficients (the constant `7 / 6` is not of weight two), about
the behaviour away from the slit disc, or about uniqueness.
-/

public section

open Complex PowerSeries
open scoped Real

namespace TauCeti.ModularCovariantDifferentialEquations.ResonantE2

/-- The cusp function of `E₂`. -/
noncomputable abbrev e : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2

/-- The first Serre coefficient, the constant `7 / 6`. -/
noncomputable abbrev B₁ : UpperHalfPlane → ℂ := fun _ ↦ 7 / 6

/-- The zeroth Serre coefficient, zero. -/
noncomputable abbrev B₀ : UpperHalfPlane → ℂ := fun _ ↦ 0

/-- `q` times the first coefficient of the ordinary equation, extended across `q = 0`:
`1 + 7 / 6 - 13 / 6 e(q)`. -/
noncomputable def φ (q : ℂ) : ℂ := 1 + (7 / 6 - (12 + 1) / 6 * e q)

/-- `q²` times the zeroth coefficient of the ordinary equation, extended across `q = 0`:
`-7 / 6 e(q) + 7 / 6 e(q)² - θ e(q)`. -/
noncomputable def ψ (q : ℂ) : ℂ :=
  0 - 12 / 12 * (7 / 6) * e q + 12 * (12 + 2) / 144 * e q ^ 2 - 12 / 12 * (q * deriv e q)

theorem hasFPowerSeriesOnBall_e :
    HasFPowerSeriesOnBall e (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n formalE2)
      0 1 :=
  UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos
    TauCeti.EisensteinSeries.analyticAt_cuspFunction_E2_zero fun τ ↦ by
      simpa [Function.Periodic.qParam] using hasSum_formalE2 τ

theorem e_zero : e 0 = 1 := by
  simp

theorem deriv_e_zero : deriv e 0 = -24 := by
  rw [hasFPowerSeriesOnBall_e.hasFPowerSeriesAt.deriv, FormalMultilinearSeries.ofScalars_apply_eq,
    coeff_succ_formalE2]
  simp

theorem analyticAt_e {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ e q :=
  hasFPowerSeriesOnBall_e.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff]
    exact NNReal.coe_lt_one.mp hq)

theorem analyticAt_φ {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ φ q := by
  have he := analyticAt_e hq
  unfold φ
  fun_prop

theorem analyticAt_ψ {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ ψ q := by
  have he := analyticAt_e hq
  unfold ψ
  fun_prop

theorem φ_eq {q : ℂ} (hq : q ≠ 0) : φ q = q * modularOrdinaryFirstCoeff 12 B₁ q := by
  rw [modularOrdinaryFirstCoeff_apply, secondOrderFirstCoeff_apply,
    UpperHalfPlane.cuspFunction_const, φ]
  field_simp

theorem ψ_eq {q : ℂ} (hq : q ≠ 0) : ψ q = q ^ 2 * modularOrdinaryZeroCoeff 12 B₁ B₀ q := by
  rw [modularOrdinaryZeroCoeff_apply, secondOrderZeroCoeff_apply,
    UpperHalfPlane.cuspFunction_const, UpperHalfPlane.cuspFunction_const, eulerDeriv_apply, ψ]
  field_simp
  ring

theorem φ_zero : φ 0 = 0 := by
  rw [φ, e_zero]
  norm_num

theorem ψ_zero : ψ 0 = 0 := by
  rw [ψ, e_zero]
  norm_num

theorem deriv_ψ_zero : deriv ψ 0 = -4 := by
  have he := analyticAt_e (q := 0) (by simp)
  have hθ : HasDerivAt (fun q ↦ q * deriv e q) (deriv e 0) 0 := by
    convert (hasDerivAt_id' (0 : ℂ)).fun_mul he.deriv.differentiableAt.hasDerivAt using 1
    ring
  have hψ := ((((hasDerivAt_const (0 : ℂ) (0 : ℂ)).sub
      ((he.differentiableAt.hasDerivAt).const_mul (12 / 12 * (7 / 6) : ℂ))).add
        ((he.differentiableAt.hasDerivAt.pow 2).const_mul (12 * (12 + 2) / 144 : ℂ))).sub
          (hθ.const_mul (12 / 12 : ℂ)))
  have hψ' : HasDerivAt ψ (0 - 12 / 12 * (7 / 6) * deriv e 0 +
      12 * (12 + 2) / 144 * (2 * e 0 ^ (2 - 1) * deriv e 0) - 12 / 12 * deriv e 0) 0 := by
    convert hψ using 1
    funext q
    simp only [ψ, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  rw [hψ'.deriv, e_zero, deriv_e_zero]
  norm_num

/-! ### Coefficient series on the disc of radius `1 / 2` -/

/-- The radius `1 / 2` of the disc on which the coefficient series are expanded. -/
noncomputable def r₀ : NNReal := ⟨1 / 2, by norm_num⟩

theorem coe_r₀ : (r₀ : ℝ) = 1 / 2 := by
  rw [r₀]
  rfl

/-- The power series of `φ` on the closed disc of radius `1 / 2`. -/
noncomputable def pφ : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries φ 0 r₀

/-- The power series of `ψ` on the closed disc of radius `1 / 2`. -/
noncomputable def pψ : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries ψ 0 r₀

private theorem norm_lt_one_of_mem_closedBall {q : ℂ}
    (hq : q ∈ Metric.closedBall (0 : ℂ) r₀) : ‖q‖ < 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, coe_r₀] at hq
  linarith

theorem hasFPowerSeriesOnBall_φ : HasFPowerSeriesOnBall φ pφ 0 r₀ :=
  DifferentiableOn.hasFPowerSeriesOnBall (fun _ hq ↦
    (analyticAt_φ (norm_lt_one_of_mem_closedBall hq)).differentiableAt.differentiableWithinAt)
    (by rw [← NNReal.coe_pos, coe_r₀]; norm_num)

theorem hasFPowerSeriesOnBall_ψ : HasFPowerSeriesOnBall ψ pψ 0 r₀ :=
  DifferentiableOn.hasFPowerSeriesOnBall (fun _ hq ↦
    (analyticAt_ψ (norm_lt_one_of_mem_closedBall hq)).differentiableAt.differentiableWithinAt)
    (by rw [← NNReal.coe_pos, coe_r₀]; norm_num)

private theorem hasSum_coeff_mul_pow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesOnBall f p 0 r₀) {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ p.coeff n * q ^ n) (f q) := by
  have hmem : q ∈ Metric.eball (0 : ℂ) r₀ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, coe_r₀]
    exact hq
  have h := hf.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at h
  simpa only [mul_comm] using h

/-- The coefficients of `q` times the first ordinary coefficient. -/
noncomputable def fs (n : ℕ) : ℂ := pφ.coeff n

/-- The coefficients of `q²` times the zeroth ordinary coefficient. -/
noncomputable def gs (n : ℕ) : ℂ := pψ.coeff n

theorem fs_zero : fs 0 = 0 := by
  change pφ 0 1 = 0
  rw [hasFPowerSeriesOnBall_φ.hasFPowerSeriesAt.coeff_zero, φ_zero]

theorem gs_zero : gs 0 = 0 := by
  change pψ 0 1 = 0
  rw [hasFPowerSeriesOnBall_ψ.hasFPowerSeriesAt.coeff_zero, ψ_zero]

theorem gs_one : gs 1 = -4 := by
  rw [← deriv_ψ_zero, hasFPowerSeriesOnBall_ψ.hasFPowerSeriesAt.deriv]
  rfl

theorem hasSum_fs {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ fs n * q ^ n) (q * modularOrdinaryFirstCoeff 12 B₁ q) := by
  rw [← φ_eq (norm_pos_iff.mp hq0)]
  exact hasSum_coeff_mul_pow hasFPowerSeriesOnBall_φ hq

theorem hasSum_gs {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ gs n * q ^ n) (q ^ 2 * modularOrdinaryZeroCoeff 12 B₁ B₀ q) := by
  rw [← ψ_eq (norm_pos_iff.mp hq0)]
  exact hasSum_coeff_mul_pow hasFPowerSeriesOnBall_ψ hq

/-! ### The Frobenius solution at the exponent `1` -/

/-- The normalized Frobenius coefficients at the larger indicial root `1`. -/
noncomputable def a (n : ℕ) : ℂ :=
  if n = 0 then 1 else
    -(∑ j ∈ Finset.range n, ((1 + j) * fs (n - j) + gs (n - j)) *
        (if _h : j < n then a j else 0)) / ((1 + n) * n)
termination_by n
decreasing_by omega

theorem a_zero : a 0 = 1 := by
  rw [a]
  simp

theorem a_rec {s : ℕ} (hs : 1 ≤ s) :
    ((1 + s) * (1 + s - 1) + fs 0 * (1 + s) + gs 0) * a s =
      -∑ j ∈ Finset.range s, ((1 + j) * fs (s - j) + gs (s - j)) * a j := by
  have hs0 : s ≠ 0 := by omega
  have h1 : (1 : ℂ) + s ≠ 0 := by exact_mod_cast (show (1 + s : ℕ) ≠ 0 by omega)
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hsum : ∑ j ∈ Finset.range s, ((1 + j) * fs (s - j) + gs (s - j)) *
      (if _h : j < s then a j else 0) =
      ∑ j ∈ Finset.range s, ((1 + j) * fs (s - j) + gs (s - j)) * a j :=
    Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.mem_range.mp hj, ↓reduceDIte]
  rw [fs_zero, gs_zero, a]
  simp only [hs0, ↓reduceIte]
  rw [hsum]
  field_simp
  ring

/-! ### The logarithmic solution -/

theorem indicial (α : ℂ) : α * (α - 1) + fs 0 * α + gs 0 = (α - 1) * (α - 0) := by
  rw [fs_zero, gs_zero]
  ring

/-- The resonant coefficients `(b, c)` at the smaller root `0`, with DLMF's normalization
`b₀ = 1` and `b₁ = 0`, and the forced logarithmic coefficient `c = 4`. -/
theorem exists_log_coeff : ∃ b : ℕ → ℂ, b 0 = 1 ∧ b 1 = 0 ∧
    (∀ s < 1, ((0 + s) * (0 + s - 1) + fs 0 * (0 + s) + gs 0) * b s =
      -∑ k ∈ Finset.range s, ((0 + k) * fs (s - k) + gs (s - k)) * b k) ∧
    ∀ s : ℕ, ((1 + s) * (1 + s - 1) + fs 0 * (1 + s) + gs 0) * b (s + 1) =
      -∑ k ∈ Finset.range (s + 1), ((0 + k) * fs (s + 1 - k) + gs (s + 1 - k)) * b k -
        4 * ((2 * (1 + s) - 1) * a s + ∑ k ∈ Finset.range (s + 1), fs (s - k) * a k) := by
  obtain ⟨⟨b, c⟩, ⟨-, hnorm, hb, hb'⟩, -⟩ :=
    existsUnique_regularSingular_log_coeff (α₁ := 1) (α₂ := 0) (N := 1) (fs := fs) (gs := gs)
      (a := a) indicial (by norm_num) (by rw [a_zero]; exact one_ne_zero)
  obtain ⟨hb0, hb1⟩ := hnorm one_ne_zero
  have hc : c = 4 := by
    have h := hb' 0
    have hb0' : b 0 = 1 := hb0
    simp only [Nat.cast_zero, add_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.sub_self, fs_zero, gs_zero, a_zero, gs_one, mul_one] at h
    linear_combination h + 4 * hb0'
  subst hc
  exact ⟨b, hb0, hb1, hb, hb'⟩

/-- The Frobenius expression at the exponent `1`. -/
noncomputable def ordinarySolution (q : ℂ) : ℂ := q ^ (1 : ℂ) * ∑' s, a s * q ^ s

/-- The resonant logarithmic expression on the slit disc. -/
noncomputable def logSolution (b : ℕ → ℂ) (q : ℂ) : ℂ :=
  q ^ (0 : ℂ) * (∑' s, b s * q ^ s) + 4 * (q ^ (1 : ℂ) * (∑' s, a s * q ^ s) * Complex.log q)

private theorem cuspFunction_comp_qParam (w : ℂ → ℂ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    UpperHalfPlane.cuspFunction 1 (fun τ : UpperHalfPlane ↦ w (Function.Periodic.qParam 1 τ)) q =
      w q := by
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
  rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
    Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
    UpperHalfPlane.coe_mk, Function.Periodic.qParam_right_inv one_ne_zero hq0]

/-- **An actual resonant logarithmic solution.** There are coefficient sequences `a`, `b`, with
`a₀ = b₀ = 1`, convergent on the disc of radius `1 / 2`, such that the function
`F(τ) = w(q(τ))` with `w(q) = ∑ bₛ qˢ + 4 q (∑ aₛ qˢ) log q` solves the second-order Serre
equation of weight `12` with `B₁ = 7 / 6`, `B₀ = 0` at every lift of a point of the slit disc of
radius `1 / 2`, and so does `F₁(τ) = q (∑ aₛ qˢ)`. The logarithmic coefficient `4` is nonzero. -/
theorem exists_resonant_log_solution : ∃ b : ℕ → ℂ, a 0 = 1 ∧ b 0 = 1 ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a s * q ^ s) ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    (∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 B₁ B₀
          (fun τ ↦ ordinarySolution (Function.Periodic.qParam 1 τ))
          (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 B₁ B₀ (fun τ ↦ logSolution b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  obtain ⟨b, hb0, -, hb, hb'⟩ := exists_log_coeff
  have hroot : 0 < (1 / 2 : ℝ) → modularIndicialPolynomial 12
      (UpperHalfPlane.cuspFunction 1 B₁ 0) (UpperHalfPlane.cuspFunction 1 B₀ 0) 1 = 0 := by
    intro _
    rw [modularIndicialPolynomial_def, UpperHalfPlane.cuspFunction_const,
      UpperHalfPlane.cuspFunction_const]
    norm_num
  have hord := regularSingular_modular_solution 12 1 (B₁ := B₁) (B₀ := B₀)
    (F := fun τ ↦ ordinarySolution (Function.Periodic.qParam 1 τ)) (r := 1 / 2)
    (fs := fs) (gs := gs) (a := a) (fun q h0 h ↦ hasSum_fs h0 h) (fun q h0 h ↦ hasSum_gs h0 h)
    hroot (fun s hs ↦ a_rec hs) fun q hq _ hq1 ↦
      cuspFunction_comp_qParam ordinarySolution (slitPlane_ne_zero hq) hq1
  have hlog := regularSingular_log_modular_solution 12 1 0 4 1 (B₁ := B₁) (B₀ := B₀)
    (F := fun τ ↦ logSolution b (Function.Periodic.qParam 1 τ)) (r := 1 / 2)
    (fs := fs) (gs := gs) (a := a) (b := b) (fun q h0 h ↦ hasSum_fs h0 h)
    (fun q h0 h ↦ hasSum_gs h0 h) hroot (by norm_num) (fun s hs ↦ a_rec hs) hb hb'
    fun q hq _ hq1 ↦ cuspFunction_comp_qParam (logSolution b) (slitPlane_ne_zero hq) hq1
  exact ⟨b, a_zero, hb0, hord.1, hlog.1, fun q hq hq2 ↦ hord.2.2 q hq hq2 (by linarith),
    fun q hq hq2 ↦ hlog.2.2 q hq hq2 (by linarith)⟩

/-! ### Translation of the solutions in the variable `τ` -/

/-- The Frobenius solution at the exponent `1` as a function of `τ`. -/
noncomputable def y₁ (τ : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 τ * ∑' s, a s * Function.Periodic.qParam 1 τ ^ s

/-- The logarithmic solution as a function of `τ`, with `log q` replaced by `2πiτ`. -/
noncomputable def y₂ (b : ℕ → ℂ) (τ : UpperHalfPlane) : ℂ :=
  (∑' s, b s * Function.Periodic.qParam 1 τ ^ s) + 4 * (2 * π * I * τ) * y₁ τ

private theorem qParam_one_vadd (τ : UpperHalfPlane) :
    Function.Periodic.qParam 1 ((1 : ℝ) +ᵥ τ : UpperHalfPlane) = Function.Periodic.qParam 1 τ := by
  rw [UpperHalfPlane.coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ofReal_one,
    div_one, div_one, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- **The translation matrix of the actual solutions.** Under `τ ↦ τ + 1`, `y₁` is invariant and
`y₂ ↦ y₂ + 8πi y₁`: in the basis `(y₁, y₂)` translation acts by `[[1, 8πi], [0, 1]]`. -/
theorem y_vadd_one (b : ℕ → ℂ) (τ : UpperHalfPlane) :
    y₁ ((1 : ℝ) +ᵥ τ) = y₁ τ ∧ y₂ b ((1 : ℝ) +ᵥ τ) = y₂ b τ + 8 * π * I * y₁ τ := by
  have h₁ : y₁ ((1 : ℝ) +ᵥ τ) = y₁ τ := by rw [y₁, y₁, qParam_one_vadd]
  refine ⟨h₁, ?_⟩
  rw [y₂, y₂, h₁, qParam_one_vadd, UpperHalfPlane.coe_vadd, ofReal_one]
  ring

/-- On the strip `-1/2 < Re τ < 1/2`, the `τ`-solutions agree with the slit-disc expressions
`ordinarySolution` and `logSolution` evaluated at `q = exp (2πiτ)`. -/
theorem y_eq_of_abs_re_lt (b : ℕ → ℂ) {τ : UpperHalfPlane} (hτ : |τ.re| < 1 / 2) :
    y₁ τ = ordinarySolution (Function.Periodic.qParam 1 τ) ∧
      y₂ b τ = logSolution b (Function.Periodic.qParam 1 τ) := by
  have hlog : Complex.log (Function.Periodic.qParam 1 τ) = 2 * π * I * τ := by
    rw [Function.Periodic.qParam, ofReal_one, div_one]
    apply Complex.log_exp
    · have : (2 * π * I * (τ : ℂ)).im = 2 * π * τ.re := by simp
      rw [this]
      have := (abs_lt.mp hτ).1
      nlinarith [Real.pi_pos]
    · have : (2 * π * I * (τ : ℂ)).im = 2 * π * τ.re := by simp
      rw [this]
      have := (abs_lt.mp hτ).2
      nlinarith [Real.pi_pos]
  have h₁ : y₁ τ = ordinarySolution (Function.Periodic.qParam 1 τ) := by
    rw [y₁, ordinarySolution, cpow_one]
  refine ⟨h₁, ?_⟩
  rw [y₂, logSolution, cpow_zero, one_mul, cpow_one, hlog, y₁]
  ring

end TauCeti.ModularCovariantDifferentialEquations.ResonantE2
