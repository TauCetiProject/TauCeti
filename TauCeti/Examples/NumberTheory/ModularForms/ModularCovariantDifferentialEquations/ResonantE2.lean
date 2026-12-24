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
# Resonant second-order Serre equations with logarithmic solutions

The second-order Serre operator of weight `12` with constant first coefficient `B₁ = β` and
`B₀ = 0` has, in the cusp coordinate `q`, a regular singular point at `q = 0`. Its ordinary
equation has coefficient series computed from the `q`-expansion of `E₂`, and its indicial
polynomial is `ρ (ρ - 1) + (β - 7 / 6) ρ + (7 / 6 - β)`. Two values are resonant:

* `β = 7 / 6`: the roots `0` and `1` differ by the integer one;
* `β = 1 / 6`: the root `1` is double.

For each, this file builds actual functions on the upper half-plane whose cusp functions are, on
the slit disc of radius `1 / 2`, the Frobenius solution `q ∑ aₛ qˢ` at the root `1` and a
logarithmic solution `q^α₂ ∑ bₛ qˢ + c q (∑ aₛ qˢ) log q`, and proves that they solve the Serre
equation there. The logarithmic coefficient is forced to be `c = 4` in the first case and is the
normalized `c = 1` in the second. Convergence of the Frobenius series and the equation are the
native regular-singular-point theory.

In the variable `τ`, with `log q` replaced by `2πiτ`, the solutions `y₁`, `y₂` are defined on all
of the upper half-plane, translation acts on them by `[[1, 2πi c], [0, 1]]`, and they are
linearly independent. They agree with the slit-disc expressions on the strip `|Re τ| < 1/2`.
Translation by integers moves points only horizontally, so it does not bring a point with
`|exp (2πiτ)| ≥ 1 / 2` into the disc where the equation is proved: the Serre equation for `y₁`,
`y₂` is established only at points with `|Re τ| < 1/2` and `|exp (2πiτ)| < 1 / 2`.

Nothing is claimed about modularity of the coefficients (a constant `β` is not of weight two),
about the solutions away from the disc, or about uniqueness.
-/

public section

open Complex PowerSeries
open scoped Real

namespace TauCeti.ModularCovariantDifferentialEquations.ResonantE2

/-- The cusp function of `E₂`. -/
noncomputable abbrev e : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2

/-- The first Serre coefficient, the constant `β`. -/
noncomputable abbrev B₁ (β : ℂ) : UpperHalfPlane → ℂ := fun _ ↦ β

/-- The zeroth Serre coefficient, zero. -/
noncomputable abbrev B₀ : UpperHalfPlane → ℂ := fun _ ↦ 0

/-- `q` times the first coefficient of the ordinary equation, extended across `q = 0`:
`1 + β - 13 / 6 e(q)`. -/
noncomputable def φ (β q : ℂ) : ℂ := 1 + (β - (12 + 1) / 6 * e q)

/-- `q²` times the zeroth coefficient of the ordinary equation, extended across `q = 0`:
`-β e(q) + 7 / 6 e(q)² - θ e(q)`. -/
noncomputable def ψ (β q : ℂ) : ℂ :=
  0 - 12 / 12 * β * e q + 12 * (12 + 2) / 144 * e q ^ 2 - 12 / 12 * (q * deriv e q)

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

theorem analyticAt_φ (β : ℂ) {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ (φ β) q := by
  have he := analyticAt_e hq
  unfold φ
  fun_prop

theorem analyticAt_ψ (β : ℂ) {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ (ψ β) q := by
  have he := analyticAt_e hq
  unfold ψ
  fun_prop

theorem φ_eq (β : ℂ) {q : ℂ} (hq : q ≠ 0) : φ β q = q * modularOrdinaryFirstCoeff 12 (B₁ β) q := by
  rw [modularOrdinaryFirstCoeff_apply, secondOrderFirstCoeff_apply,
    UpperHalfPlane.cuspFunction_const, φ]
  field_simp

theorem ψ_eq (β : ℂ) {q : ℂ} (hq : q ≠ 0) :
    ψ β q = q ^ 2 * modularOrdinaryZeroCoeff 12 (B₁ β) B₀ q := by
  rw [modularOrdinaryZeroCoeff_apply, secondOrderZeroCoeff_apply,
    UpperHalfPlane.cuspFunction_const, UpperHalfPlane.cuspFunction_const, eulerDeriv_apply, ψ]
  field_simp
  ring

theorem φ_zero (β : ℂ) : φ β 0 = β - 7 / 6 := by
  rw [φ, e_zero]
  ring

theorem ψ_zero (β : ℂ) : ψ β 0 = 7 / 6 - β := by
  rw [ψ, e_zero]
  ring

theorem deriv_ψ_zero (β : ℂ) : deriv (ψ β) 0 = 24 * β - 32 := by
  have he := analyticAt_e (q := 0) (by simp)
  have hθ : HasDerivAt (fun q ↦ q * deriv e q) (deriv e 0) 0 := by
    convert (hasDerivAt_id' (0 : ℂ)).fun_mul he.deriv.differentiableAt.hasDerivAt using 1
    ring
  have hψ := ((((hasDerivAt_const (0 : ℂ) (0 : ℂ)).sub
      ((he.differentiableAt.hasDerivAt).const_mul (12 / 12 * β : ℂ))).add
        ((he.differentiableAt.hasDerivAt.pow 2).const_mul (12 * (12 + 2) / 144 : ℂ))).sub
          (hθ.const_mul (12 / 12 : ℂ)))
  have hψ' : HasDerivAt (ψ β) (0 - 12 / 12 * β * deriv e 0 +
      12 * (12 + 2) / 144 * (2 * e 0 ^ (2 - 1) * deriv e 0) - 12 / 12 * deriv e 0) 0 := by
    convert hψ using 1
    funext q
    simp only [ψ, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  rw [hψ'.deriv, e_zero, deriv_e_zero]
  norm_num
  ring

/-! ### Coefficient series on the disc of radius `1 / 2` -/

/-- The radius `1 / 2` of the disc on which the coefficient series are expanded. -/
noncomputable def r₀ : NNReal := ⟨1 / 2, by norm_num⟩

theorem coe_r₀ : (r₀ : ℝ) = 1 / 2 := by
  rw [r₀]
  rfl

/-- The power series of `φ β` on the closed disc of radius `1 / 2`. -/
noncomputable def pφ (β : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries (φ β) 0 r₀

/-- The power series of `ψ β` on the closed disc of radius `1 / 2`. -/
noncomputable def pψ (β : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries (ψ β) 0 r₀

private theorem norm_lt_one_of_mem_closedBall {q : ℂ}
    (hq : q ∈ Metric.closedBall (0 : ℂ) r₀) : ‖q‖ < 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, coe_r₀] at hq
  linarith

theorem hasFPowerSeriesOnBall_φ (β : ℂ) : HasFPowerSeriesOnBall (φ β) (pφ β) 0 r₀ :=
  DifferentiableOn.hasFPowerSeriesOnBall (fun _ hq ↦
    (analyticAt_φ β (norm_lt_one_of_mem_closedBall hq)).differentiableAt.differentiableWithinAt)
    (by rw [← NNReal.coe_pos, coe_r₀]; norm_num)

theorem hasFPowerSeriesOnBall_ψ (β : ℂ) : HasFPowerSeriesOnBall (ψ β) (pψ β) 0 r₀ :=
  DifferentiableOn.hasFPowerSeriesOnBall (fun _ hq ↦
    (analyticAt_ψ β (norm_lt_one_of_mem_closedBall hq)).differentiableAt.differentiableWithinAt)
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
noncomputable def fs (β : ℂ) (n : ℕ) : ℂ := (pφ β).coeff n

/-- The coefficients of `q²` times the zeroth ordinary coefficient. -/
noncomputable def gs (β : ℂ) (n : ℕ) : ℂ := (pψ β).coeff n

theorem fs_zero (β : ℂ) : fs β 0 = β - 7 / 6 := by
  change pφ β 0 1 = _
  rw [(hasFPowerSeriesOnBall_φ β).hasFPowerSeriesAt.coeff_zero, φ_zero]

theorem gs_zero (β : ℂ) : gs β 0 = 7 / 6 - β := by
  change pψ β 0 1 = _
  rw [(hasFPowerSeriesOnBall_ψ β).hasFPowerSeriesAt.coeff_zero, ψ_zero]

theorem gs_one (β : ℂ) : gs β 1 = 24 * β - 32 := by
  rw [← deriv_ψ_zero, (hasFPowerSeriesOnBall_ψ β).hasFPowerSeriesAt.deriv]
  rfl

theorem hasSum_fs (β : ℂ) {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ fs β n * q ^ n) (q * modularOrdinaryFirstCoeff 12 (B₁ β) q) := by
  rw [← φ_eq β (norm_pos_iff.mp hq0)]
  exact hasSum_coeff_mul_pow (hasFPowerSeriesOnBall_φ β) hq

theorem hasSum_gs (β : ℂ) {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ gs β n * q ^ n) (q ^ 2 * modularOrdinaryZeroCoeff 12 (B₁ β) B₀ q) := by
  rw [← ψ_eq β (norm_pos_iff.mp hq0)]
  exact hasSum_coeff_mul_pow (hasFPowerSeriesOnBall_ψ β) hq

/-- The indicial polynomial of the ordinary equation. -/
theorem indicial (β α : ℂ) :
    α * (α - 1) + fs β 0 * α + gs β 0 = α * (α - 1) + (β - 7 / 6) * α + (7 / 6 - β) := by
  rw [fs_zero, gs_zero]

/-- The indicial root `1` of the modular indicial polynomial, for every `β`. -/
theorem modularIndicialPolynomial_one (β : ℂ) : modularIndicialPolynomial 12
    (UpperHalfPlane.cuspFunction 1 (B₁ β) 0) (UpperHalfPlane.cuspFunction 1 B₀ 0) 1 = 0 := by
  rw [modularIndicialPolynomial_def, UpperHalfPlane.cuspFunction_const,
    UpperHalfPlane.cuspFunction_const]
  ring

/-! ### The Frobenius solution at the root `1` -/

/-- The indicial factor `(1 + n) n + (β - 7 / 6)(1 + n) + (7 / 6 - β)` at the shifted root. -/
noncomputable def indicialShift (β : ℂ) (n : ℕ) : ℂ :=
  (1 + n) * (1 + n - 1) + fs β 0 * (1 + n) + gs β 0

/-- The normalized Frobenius coefficients at the indicial root `1`. -/
noncomputable def a (β : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else
    -(∑ j ∈ Finset.range n, ((1 + j) * fs β (n - j) + gs β (n - j)) *
        (if _h : j < n then a β j else 0)) / indicialShift β n
termination_by n
decreasing_by omega

theorem a_zero (β : ℂ) : a β 0 = 1 := by
  rw [a]
  simp

theorem a_rec (β : ℂ) {s : ℕ} (hs : 1 ≤ s) (hI : indicialShift β s ≠ 0) :
    ((1 + s) * (1 + s - 1) + fs β 0 * (1 + s) + gs β 0) * a β s =
      -∑ j ∈ Finset.range s, ((1 + j) * fs β (s - j) + gs β (s - j)) * a β j := by
  have hs0 : s ≠ 0 := by omega
  have hsum : ∑ j ∈ Finset.range s, ((1 + j) * fs β (s - j) + gs β (s - j)) *
      (if _h : j < s then a β j else 0) =
      ∑ j ∈ Finset.range s, ((1 + j) * fs β (s - j) + gs β (s - j)) * a β j :=
    Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.mem_range.mp hj, ↓reduceDIte]
  rw [show (1 + s) * (1 + s - 1) + fs β 0 * (1 + s) + gs β 0 = indicialShift β s from rfl, a]
  simp only [hs0, ↓reduceIte]
  rw [hsum]
  field_simp

/-- The Frobenius expression at the root `1`. -/
noncomputable def ordinarySolution (β q : ℂ) : ℂ := q ^ (1 : ℂ) * ∑' s, a β s * q ^ s

/-- The logarithmic expression `q^α₂ ∑ bₛ qˢ + c q (∑ aₛ qˢ) log q` on the slit disc. -/
noncomputable def logSolution (β α₂ c : ℂ) (b : ℕ → ℂ) (q : ℂ) : ℂ :=
  q ^ α₂ * (∑' s, b s * q ^ s) + c * (q ^ (1 : ℂ) * (∑' s, a β s * q ^ s) * Complex.log q)

private theorem cuspFunction_comp_qParam (w : ℂ → ℂ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    UpperHalfPlane.cuspFunction 1 (fun τ : UpperHalfPlane ↦ w (Function.Periodic.qParam 1 τ)) q =
      w q := by
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
  rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
    Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
    UpperHalfPlane.coe_mk, Function.Periodic.qParam_right_inv one_ne_zero hq0]

/-- The Frobenius solution at the root `1` converges on the disc of radius `1 / 2` and solves the
Serre equation at every lift of a point of the slit disc, whenever no shifted root `1 + n`,
`n ≥ 1`, is resonant. -/
theorem ordinarySolution_spec (β : ℂ) (hI : ∀ n : ℕ, 1 ≤ n → indicialShift β n ≠ 0) :
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s) ∧
      ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
        secondOrderSerreOperator 12 (B₁ β) B₀
            (fun τ ↦ ordinarySolution β (Function.Periodic.qParam 1 τ))
            (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  have h := regularSingular_modular_solution 12 1 (B₁ := B₁ β) (B₀ := B₀)
    (F := fun τ ↦ ordinarySolution β (Function.Periodic.qParam 1 τ)) (r := 1 / 2)
    (fs := fs β) (gs := gs β) (a := a β) (fun q h0 h ↦ hasSum_fs β h0 h)
    (fun q h0 h ↦ hasSum_gs β h0 h) (fun _ ↦ modularIndicialPolynomial_one β)
    (fun s hs ↦ a_rec β hs (hI s hs)) fun q hq _ hq1 ↦
      cuspFunction_comp_qParam (ordinarySolution β) (slitPlane_ne_zero hq) hq1
  exact ⟨h.1, fun q hq hq2 ↦ h.2.2 q hq hq2 (by linarith)⟩

/-! ### The integer difference: `β = 7 / 6` -/

theorem indicialShift_seven_sixths {n : ℕ} (hn : 1 ≤ n) : indicialShift (7 / 6) n ≠ 0 := by
  rw [indicialShift, fs_zero, gs_zero]
  have h1 : (1 : ℂ) + n ≠ 0 := by exact_mod_cast (show (1 + n : ℕ) ≠ 0 by omega)
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have : (1 + (n : ℂ)) * (1 + n - 1) + (7 / 6 - 7 / 6) * (1 + n) + (7 / 6 - 7 / 6) =
      (1 + n) * n := by ring
  rw [this]
  exact mul_ne_zero h1 h2

/-- The resonant coefficients `(b, c)` at the root `0` for `β = 7 / 6`, with DLMF's normalization
`b₀ = 1`, `b₁ = 0`, and the forced logarithmic coefficient `c = 4`. -/
theorem exists_log_coeff : ∃ b : ℕ → ℂ, b 0 = 1 ∧ b 1 = 0 ∧
    (∀ s < 1, ((0 + s) * (0 + s - 1) + fs (7 / 6) 0 * (0 + s) + gs (7 / 6) 0) * b s =
      -∑ k ∈ Finset.range s, ((0 + k) * fs (7 / 6) (s - k) + gs (7 / 6) (s - k)) * b k) ∧
    ∀ s : ℕ, ((1 + s) * (1 + s - 1) + fs (7 / 6) 0 * (1 + s) + gs (7 / 6) 0) * b (s + 1) =
      -∑ k ∈ Finset.range (s + 1),
          ((0 + k) * fs (7 / 6) (s + 1 - k) + gs (7 / 6) (s + 1 - k)) * b k -
        4 * ((2 * (1 + s) - 1) * a (7 / 6) s +
          ∑ k ∈ Finset.range (s + 1), fs (7 / 6) (s - k) * a (7 / 6) k) := by
  obtain ⟨⟨b, c⟩, ⟨-, hnorm, hb, hb'⟩, -⟩ :=
    existsUnique_regularSingular_log_coeff (α₁ := 1) (α₂ := 0) (N := 1) (fs := fs (7 / 6))
      (gs := gs (7 / 6)) (a := a (7 / 6)) (fun α ↦ by rw [indicial]; ring) (by norm_num)
      (by rw [a_zero]; exact one_ne_zero)
  obtain ⟨hb0, hb1⟩ := hnorm one_ne_zero
  have hc : c = 4 := by
    have h := hb' 0
    have hb0' : b 0 = 1 := hb0
    simp only [Nat.cast_zero, add_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.sub_self, fs_zero, gs_zero, a_zero, gs_one, mul_one] at h
    linear_combination h + 4 * hb0'
  subst hc
  exact ⟨b, hb0, hb1, hb, hb'⟩

/-- **An actual resonant logarithmic solution at an integer difference.** For `β = 7 / 6`
there are coefficients `b` with `b₀ = 1`, convergent on the disc of radius `1 / 2`, such that
`τ ↦ ∑ bₛ qˢ + 4 q (∑ aₛ qˢ) log q` solves the Serre equation at every lift of a point of the
slit disc of radius `1 / 2`. -/
theorem exists_resonant_log_solution : ∃ b : ℕ → ℂ, b 0 = 1 ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ (7 / 6)) B₀
        (fun τ ↦ logSolution (7 / 6) 0 4 b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  obtain ⟨b, hb0, -, hb, hb'⟩ := exists_log_coeff
  have hlog := regularSingular_log_modular_solution 12 1 0 4 1 (B₁ := B₁ (7 / 6)) (B₀ := B₀)
    (F := fun τ ↦ logSolution (7 / 6) 0 4 b (Function.Periodic.qParam 1 τ)) (r := 1 / 2)
    (fs := fs (7 / 6)) (gs := gs (7 / 6)) (a := a (7 / 6)) (b := b)
    (fun q h0 h ↦ hasSum_fs _ h0 h) (fun q h0 h ↦ hasSum_gs _ h0 h)
    (fun _ ↦ modularIndicialPolynomial_one _) (by norm_num)
    (fun s hs ↦ a_rec _ hs (indicialShift_seven_sixths hs)) hb hb'
    fun q hq _ hq1 ↦ cuspFunction_comp_qParam _ (slitPlane_ne_zero hq) hq1
  exact ⟨b, hb0, hlog.1, fun q hq hq2 ↦ hlog.2.2 q hq hq2 (by linarith)⟩

/-! ### The double root: `β = 1 / 6` -/

theorem indicialShift_one_sixth {n : ℕ} (hn : 1 ≤ n) : indicialShift (1 / 6) n ≠ 0 := by
  rw [indicialShift, fs_zero, gs_zero]
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have : (1 + (n : ℂ)) * (1 + n - 1) + (1 / 6 - 7 / 6) * (1 + n) + (7 / 6 - 1 / 6) =
      n ^ 2 := by ring
  rw [this]
  exact pow_ne_zero 2 h2

/-- The resonant coefficients `b` at the double root `1` for `β = 1 / 6`, with DLMF's
normalization `c = 1` and `b₀ = 0`. -/
theorem exists_log_coeff_double : ∃ b : ℕ → ℂ, b 0 = 0 ∧
    (∀ s < 0, ((1 + s) * (1 + s - 1) + fs (1 / 6) 0 * (1 + s) + gs (1 / 6) 0) * b s =
      -∑ k ∈ Finset.range s, ((1 + k) * fs (1 / 6) (s - k) + gs (1 / 6) (s - k)) * b k) ∧
    ∀ s : ℕ, ((1 + s) * (1 + s - 1) + fs (1 / 6) 0 * (1 + s) + gs (1 / 6) 0) * b (s + 0) =
      -∑ k ∈ Finset.range (s + 0),
          ((1 + k) * fs (1 / 6) (s + 0 - k) + gs (1 / 6) (s + 0 - k)) * b k -
        1 * ((2 * (1 + s) - 1) * a (1 / 6) s +
          ∑ k ∈ Finset.range (s + 1), fs (1 / 6) (s - k) * a (1 / 6) k) := by
  obtain ⟨⟨b, c⟩, ⟨hnorm, -, hb, hb'⟩, -⟩ :=
    existsUnique_regularSingular_log_coeff (α₁ := 1) (α₂ := 1) (N := 0) (fs := fs (1 / 6))
      (gs := gs (1 / 6)) (a := a (1 / 6)) (fun α ↦ by rw [indicial]; ring) (by norm_num)
      (by rw [a_zero]; exact one_ne_zero)
  obtain ⟨hc, hb0⟩ := hnorm rfl
  subst hc
  exact ⟨b, hb0, hb, hb'⟩

/-- **An actual logarithmic solution at a double root.** For `β = 1 / 6` there are coefficients
`b` with `b₀ = 0`, convergent on the disc of radius `1 / 2`, such that
`τ ↦ q ∑ bₛ qˢ + q (∑ aₛ qˢ) log q` solves the Serre equation at every lift of a point of the slit
disc of radius `1 / 2`. -/
theorem exists_double_log_solution : ∃ b : ℕ → ℂ, b 0 = 0 ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ (1 / 6)) B₀
        (fun τ ↦ logSolution (1 / 6) 1 1 b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  obtain ⟨b, hb0, hb, hb'⟩ := exists_log_coeff_double
  have hlog := regularSingular_log_modular_solution 12 1 1 1 0 (B₁ := B₁ (1 / 6)) (B₀ := B₀)
    (F := fun τ ↦ logSolution (1 / 6) 1 1 b (Function.Periodic.qParam 1 τ)) (r := 1 / 2)
    (fs := fs (1 / 6)) (gs := gs (1 / 6)) (a := a (1 / 6)) (b := b)
    (fun q h0 h ↦ hasSum_fs _ h0 h) (fun q h0 h ↦ hasSum_gs _ h0 h)
    (fun _ ↦ modularIndicialPolynomial_one _) (by norm_num)
    (fun s hs ↦ a_rec _ hs (indicialShift_one_sixth hs)) hb hb'
    fun q hq _ hq1 ↦ cuspFunction_comp_qParam _ (slitPlane_ne_zero hq) hq1
  exact ⟨b, hb0, hlog.1, fun q hq hq2 ↦ hlog.2.2 q hq hq2 (by linarith)⟩

/-! ### The solutions in the variable `τ` -/

/-- The Frobenius solution at the root `1` as a function of `τ`. -/
noncomputable def y₁ (β : ℂ) (τ : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 τ * ∑' s, a β s * Function.Periodic.qParam 1 τ ^ s

/-- The logarithmic solution as a function of `τ`, with `log q` replaced by `2πiτ` and an integer
exponent `n₂` at the second root. -/
noncomputable def y₂ (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (τ : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 τ ^ n₂ * (∑' s, b s * Function.Periodic.qParam 1 τ ^ s) +
    c * (2 * π * I * τ) * y₁ β τ

private theorem qParam_one_vadd (τ : UpperHalfPlane) :
    Function.Periodic.qParam 1 ((1 : ℝ) +ᵥ τ : UpperHalfPlane) = Function.Periodic.qParam 1 τ := by
  rw [UpperHalfPlane.coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ofReal_one,
    div_one, div_one, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- **The translation matrix.** Under `τ ↦ τ + 1`, `y₁` is invariant and
`y₂ ↦ y₂ + 2πi c y₁`: in the basis `(y₁, y₂)` translation acts by `[[1, 2πi c], [0, 1]]`. -/
theorem y_vadd_one (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (τ : UpperHalfPlane) :
    y₁ β ((1 : ℝ) +ᵥ τ) = y₁ β τ ∧
      y₂ β c n₂ b ((1 : ℝ) +ᵥ τ) = y₂ β c n₂ b τ + 2 * π * I * c * y₁ β τ := by
  have h₁ : y₁ β ((1 : ℝ) +ᵥ τ) = y₁ β τ := by rw [y₁, y₁, qParam_one_vadd]
  refine ⟨h₁, ?_⟩
  rw [y₂, y₂, h₁, qParam_one_vadd, UpperHalfPlane.coe_vadd, ofReal_one]
  ring

/-- On the strip `|Re τ| < 1/2`, the `τ`-solutions agree with the slit-disc expressions at
`q = exp (2πiτ)`. -/
theorem y_eq_of_abs_re_lt (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) {τ : UpperHalfPlane}
    (hτ : |τ.re| < 1 / 2) :
    y₁ β τ = ordinarySolution β (Function.Periodic.qParam 1 τ) ∧
      y₂ β c n₂ b τ = logSolution β n₂ c b (Function.Periodic.qParam 1 τ) := by
  have him : (2 * π * I * (τ : ℂ)).im = 2 * π * τ.re := by simp
  have hlog : Complex.log (Function.Periodic.qParam 1 τ) = 2 * π * I * τ := by
    rw [Function.Periodic.qParam, ofReal_one, div_one]
    apply Complex.log_exp
    · rw [him]
      have := (abs_lt.mp hτ).1
      nlinarith [Real.pi_pos]
    · rw [him]
      have := (abs_lt.mp hτ).2
      nlinarith [Real.pi_pos]
  have h₁ : y₁ β τ = ordinarySolution β (Function.Periodic.qParam 1 τ) := by
    rw [y₁, ordinarySolution, cpow_one]
  refine ⟨h₁, ?_⟩
  rw [y₂, logSolution, cpow_natCast, cpow_one, hlog, y₁]
  ring

/-- The Frobenius solution `y₁` does not vanish identically: its series is normalized by
`a₀ = 1`, so it is nonzero for `τ` with large imaginary part. -/
theorem exists_y₁_ne_zero (β : ℂ) (hs : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s) :
    ∃ τ : UpperHalfPlane, y₁ β τ ≠ 0 := by
  -- The series has positive radius, hence is continuous at `0` with value `a₀ = 1`.
  set p := FormalMultilinearSeries.ofScalars ℂ (a β)
  have hbd : ∃ C, ∀ n, ‖p n‖ * ((1 / 3 : NNReal) : ℝ) ^ n ≤ C := by
    obtain ⟨C, hC⟩ :=
      ((hs (1 / 3 : ℂ) (by norm_num)).tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    refine ⟨C, fun n ↦ ?_⟩
    have := hC ⟨n, rfl⟩
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using this
  obtain ⟨C, hC⟩ := hbd
  have hrad : 0 < p.radius := lt_of_lt_of_le (by norm_num) (p.le_radius_of_bound C hC)
  have hcont := (p.hasFPowerSeriesOnBall hrad).analyticAt.continuousAt
  have h0 : p.sum 0 = 1 := by
    rw [← (p.hasFPowerSeriesOnBall hrad).hasFPowerSeriesAt.coeff_zero (fun _ ↦ 0)]
    simp [p, a_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont 1 (by norm_num)
  -- Take `τ = i T` with `exp (-2πT)` small.
  obtain ⟨T, hT, hTε⟩ : ∃ T : ℝ, 0 < T ∧ Real.exp (-(2 * π * T)) < min ε (1 / 2) := by
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π)
        Filter.tendsto_id)).eventually
          (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))))
    exact ⟨max T 1, by positivity, by simpa [neg_mul] using hT (max T 1) (le_max_left _ _)⟩
  refine ⟨⟨I * T, by simpa using hT⟩, ?_⟩
  set q := Function.Periodic.qParam 1 ((⟨I * T, by simpa using hT⟩ : UpperHalfPlane) : ℂ)
  have hq : ‖q‖ = Real.exp (-(2 * π * T)) := by
    simp only [q, Function.Periodic.qParam, ofReal_one, div_one, Complex.norm_exp]
    congr 1
    simp
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hsum : p.sum q = ∑' s, a β s * q ^ s := by
    simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have hclose := hball (x := q) (by
    rw [dist_zero_right, hq]
    exact lt_of_lt_of_le hTε (min_le_left _ _))
  rw [h0, hsum] at hclose
  have hne : ∑' s, a β s * q ^ s ≠ 0 := fun h ↦ by
    rw [h, dist_zero_left] at hclose
    norm_num at hclose
  exact mul_ne_zero hq0 hne

/-- **Independence.** If `c ≠ 0` and `y₁` does not vanish identically, `y₁` and `y₂` are linearly
independent functions on the upper half-plane. -/
theorem linearIndependent_y (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (hc : c ≠ 0)
    (hy : ∃ τ : UpperHalfPlane, y₁ β τ ≠ 0) :
    LinearIndependent ℂ ![y₁ β, y₂ β c n₂ b] := by
  rw [LinearIndependent.pair_iff]
  intro u v huv
  obtain ⟨τ, hτ⟩ := hy
  have h0 := congrFun huv τ
  have h1 := congrFun huv ((1 : ℝ) +ᵥ τ)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  rw [(y_vadd_one β c n₂ b τ).1, (y_vadd_one β c n₂ b τ).2] at h1
  have hv : v * (2 * π * I * c * y₁ β τ) = 0 := by linear_combination h1 - h0
  have hv0 : v = 0 := by
    rcases mul_eq_zero.mp hv with h | h
    · exact h
    · exfalso
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr
        Real.pi_ne_zero)) I_ne_zero) hc) hτ h
  subst hv0
  refine ⟨(mul_eq_zero.mp (by simpa using h0)).resolve_right hτ, rfl⟩

end TauCeti.ModularCovariantDifferentialEquations.ResonantE2
