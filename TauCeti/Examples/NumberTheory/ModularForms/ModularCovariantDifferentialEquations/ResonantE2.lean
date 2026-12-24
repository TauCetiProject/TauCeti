/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.SecondOrderFrobenius
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.CuspFunction
public import TauCeti.Analysis.ODE.Complex.Continuation
import TauCeti.Analysis.Convex.SimplyConnected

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

In the variable `τ`, with `log q` replaced by `2πiτ`, the explicit expressions `y₁`, `y₂` are
defined on all of the upper half-plane, translation acts on them by `[[1, 2πi c], [0, 1]]`, and
they agree with the slit-disc expressions on the strip `|Re τ| < 1/2`. Translation by integers
moves points only horizontally, so it cannot bring a point with `|exp (2πiτ)| ≥ 1 / 2` into the
disc where the series converge. Instead, the Serre equation is rewritten as a monic second-order
equation in `τ` with coefficients built from `E₂` and its derivative, holomorphic on the whole
upper half-plane. The expressions `y₁`, `y₂` solve it on the half-plane `Im τ > log 2 / 2π`
(first on the strip, then by the identity theorem), and the native global solution theorem for
linear equations on simply connected domains continues them to solutions `Ψ₁`, `Ψ₂` on the whole
upper half-plane. The translation law `Ψ₂(τ + 1) = Ψ₂(τ) + 2πi c Ψ₁(τ)` holds everywhere because
both sides are analytic and agree above that height.

The two global solutions form a basis of all holomorphic solutions on the upper half-plane. Their
Wronskian `W(Ψ₁, Ψ₂) = Ψ₁ Ψ₂' - Ψ₁' Ψ₂` is nonzero at every point, because a vanishing Wronskian
gives a nontrivial combination with zero initial jet, which vanishes identically by uniqueness for
the monic equation. Given a holomorphic solution `F` and any base point `τ₀`, the coefficients
`u = W(F, Ψ₂)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)` and `v = W(Ψ₁, F)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)` make `u Ψ₁ + v Ψ₂`
match the value and derivative of `F` at `τ₀`, so `F = u Ψ₁ + v Ψ₂` by the same uniqueness, and
these are the only such coefficients.

Nothing is claimed about modularity of the coefficients (a constant `β` is not of weight two).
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
    ∃ τ : UpperHalfPlane, 1 ≤ τ.im ∧ y₁ β τ ≠ 0 := by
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
  obtain ⟨T, hT1, hTε⟩ : ∃ T : ℝ, 1 ≤ T ∧ Real.exp (-(2 * π * T)) < min ε (1 / 2) := by
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π)
        Filter.tendsto_id)).eventually
          (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))))
    exact ⟨max T 1, le_max_right _ _, by simpa [neg_mul] using hT (max T 1) (le_max_left _ _)⟩
  have hT : 0 < T := by linarith
  refine ⟨⟨I * T, by simpa using hT⟩, by simpa using hT1, ?_⟩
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

/-- **Independence from the translation law.** If `f₁(τ + 1) = f₁(τ)`,
`f₂(τ + 1) = f₂(τ) + κ f₁(τ)` with `κ ≠ 0`, and `f₁` does not vanish identically, then `f₁` and
`f₂` are linearly independent. -/
theorem linearIndependent_of_vadd_one {f₁ f₂ : UpperHalfPlane → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (h₁ : ∀ τ : UpperHalfPlane, f₁ ((1 : ℝ) +ᵥ τ) = f₁ τ)
    (h₂ : ∀ τ : UpperHalfPlane, f₂ ((1 : ℝ) +ᵥ τ) = f₂ τ + κ * f₁ τ)
    (hf : ∃ τ, f₁ τ ≠ 0) : LinearIndependent ℂ ![f₁, f₂] := by
  rw [LinearIndependent.pair_iff]
  intro u v huv
  obtain ⟨τ, hτ⟩ := hf
  have h0 := congrFun huv τ
  have h1 := congrFun huv ((1 : ℝ) +ᵥ τ)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  rw [h₁, h₂] at h1
  have hv : v * (κ * f₁ τ) = 0 := by linear_combination h1 - h0
  have hv0 : v = 0 := (mul_eq_zero.mp hv).resolve_right (mul_ne_zero hκ hτ)
  subst hv0
  exact ⟨(mul_eq_zero.mp (by simpa using h0)).resolve_right hτ, rfl⟩

private theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- **Independence.** If `c ≠ 0` and `y₁` does not vanish identically, `y₁` and `y₂` are linearly
independent functions on the upper half-plane. -/
theorem linearIndependent_y (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (hc : c ≠ 0)
    (hy : ∃ τ : UpperHalfPlane, y₁ β τ ≠ 0) :
    LinearIndependent ℂ ![y₁ β, y₂ β c n₂ b] :=
  linearIndependent_of_vadd_one (mul_ne_zero two_pi_I_ne_zero hc)
    (fun τ ↦ (y_vadd_one β c n₂ b τ).1) (fun τ ↦ by rw [(y_vadd_one β c n₂ b τ).2]) hy

/-! ### The Serre equation as a monic equation in `τ` -/

/-- The upper half-plane as an open subset of `ℂ`. -/
def U : TopologicalSpace.Opens ℂ :=
  ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet⟩

/-- `E₂` as an ambient function of `z ∈ ℂ`. -/
noncomputable abbrev E : ℂ → ℂ := EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex

theorem differentiableOn_E : DifferentiableOn ℂ E U :=
  UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable

theorem analyticOnNhd_E : AnalyticOnNhd ℂ E U :=
  differentiableOn_E.analyticOnNhd U.isOpen

/-- The coefficient of `y'` in the monic `τ`-form of the Serre equation. -/
noncomputable def a₁ (β z : ℂ) : ℂ := 2 * π * I * (β - 13 / 6 * E z)

/-- The coefficient of `y` in the monic `τ`-form of the Serre equation. -/
noncomputable def a₀ (β z : ℂ) : ℂ :=
  -(2 * π * I) * deriv E z + (2 * π * I) ^ 2 * (7 / 6) * E z ^ 2 -
    (2 * π * I) ^ 2 * β * E z

theorem ofComplex_eventuallyEq {G : ℂ → ℂ} {z : ℂ} (hz : z ∈ U) :
    (fun τ : UpperHalfPlane ↦ G τ) ∘ UpperHalfPlane.ofComplex =ᶠ[nhds z] G := by
  filter_upwards [U.isOpen.mem_nhds hz] with w hw
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < w.im from hw)]

/-- **The Serre equation in the variable `τ`.** If `F ∘ ofComplex` agrees near `z` with a
function `G` analytic at `z`, then `(2πi)²` times the Serre operator applied to `F` at `z` is
`G'' + a₁ G' + a₀ G`. -/
theorem sq_mul_secondOrderSerreOperator (β : ℂ) {F : UpperHalfPlane → ℂ} {G : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ U) (hF : F ∘ UpperHalfPlane.ofComplex =ᶠ[nhds z] G) (hG : AnalyticAt ℂ G z) :
    (2 * π * I) ^ 2 * secondOrderSerreOperator 12 (B₁ β) B₀ F (UpperHalfPlane.ofComplex z) =
      deriv (deriv G) z + a₁ β z * deriv G z + a₀ β z * G z := by
  have hcoe : ∀ w : ℂ, w ∈ U → ((UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ) = w :=
    fun w hw ↦ by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (show (0 : ℝ) < w.im from hw)]
  -- The first Serre derivative, as an ambient function near `z`.
  set S : ℂ → ℂ := fun w ↦ (2 * π * I)⁻¹ * deriv G w - 12 * 12⁻¹ * E w * G w
  have hS : (Derivative.serreDerivative 12 F) ∘ UpperHalfPlane.ofComplex =ᶠ[nhds z] S := by
    filter_upwards [U.isOpen.mem_nhds hz, hF.eventually_nhds, hF] with w hw hw' hw''
    simp only [Function.comp_apply, Derivative.serreDerivative_apply,
      Derivative.normalizedDerivOfComplex, S, E]
    rw [hcoe w hw, Filter.EventuallyEq.deriv_eq (show _ =ᶠ[nhds w] G from hw')]
    simp only [Function.comp_apply] at hw''
    rw [hw'']
  have hGd : DifferentiableAt ℂ G z := hG.differentiableAt
  have hG'd : DifferentiableAt ℂ (deriv G) z := hG.deriv.differentiableAt
  have hEd : DifferentiableAt ℂ E z := (analyticOnNhd_E z hz).differentiableAt
  have hSd : HasDerivAt S ((2 * π * I)⁻¹ * deriv (deriv G) z -
      12 * 12⁻¹ * (deriv E z * G z + E z * deriv G z)) z := by
    have := (hG'd.hasDerivAt.const_mul (2 * π * I)⁻¹).sub
      ((hEd.hasDerivAt.mul hGd.hasDerivAt).const_mul (12 * 12⁻¹ : ℂ))
    convert this using 1
    funext w
    simp only [S, Pi.mul_apply, Pi.sub_apply]
    ring
  have hD : Derivative.normalizedDerivOfComplex
      (Derivative.serreDerivative 12 F) (UpperHalfPlane.ofComplex z) =
      (2 * π * I)⁻¹ * ((2 * π * I)⁻¹ * deriv (deriv G) z -
        12 * 12⁻¹ * (deriv E z * G z + E z * deriv G z)) := by
    rw [Derivative.normalizedDerivOfComplex, hcoe z hz, hS.deriv_eq, hSd.deriv]
  have hS0 : Derivative.serreDerivative 12 F (UpperHalfPlane.ofComplex z) = S z := by
    simpa using hS.self_of_nhds
  have hF0 : F (UpperHalfPlane.ofComplex z) = G z := by simpa using hF.self_of_nhds
  rw [secondOrderSerreOperator_apply, Derivative.serreDerivative_apply, hD, hS0, hF0]
  simp only [S, a₁, a₀, E, Function.comp_apply]
  field_simp
  ring

/-! ### Ambient forms of the solutions above height `log 2 / 2π` -/

/-- The half-plane `Im z > log 2 / 2π`, on which `|exp (2πiz)| < 1 / 2`. -/
def Hc : Set ℂ := {z | Real.log 2 / (2 * π) < z.im}

theorem isOpen_Hc : IsOpen Hc := isOpen_lt continuous_const Complex.continuous_im

theorem convex_Hc : Convex ℝ Hc := convex_halfSpace_im_gt _

theorem Hc_subset_U : Hc ⊆ U := fun z hz ↦
  lt_trans (div_pos (Real.log_pos one_lt_two) (by positivity)) hz

theorem norm_exp_lt_half {z : ℂ} (hz : z ∈ Hc) : ‖Complex.exp (2 * π * I * z)‖ < 1 / 2 := by
  rw [Complex.norm_exp]
  have him : (2 * π * I * z).re = -(2 * π * z.im) := by simp
  rw [him, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
  apply Real.exp_lt_exp.mpr
  have : Real.log 2 < 2 * π * z.im := by
    have := (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * π)).mp hz
    linarith
  linarith

/-- A power series summable on the open disc of radius `1 / 2` is analytic there. -/
theorem analyticAt_tsum {c : ℕ → ℂ} (hs : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ c s * q ^ s)
    {q : ℂ} (hq : ‖q‖ < 1 / 2) : AnalyticAt ℂ (fun q ↦ ∑' s, c s * q ^ s) q := by
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr' : (r : ℝ) < 1 / 2 := by exact_mod_cast hr
    obtain ⟨C, hC⟩ :=
      ((hs (r : ℂ) (by simpa using hr')).tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    exact p.le_radius_of_bound C fun n ↦ by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using hC ⟨n, rfl⟩
  have hpos : 0 < p.radius := lt_of_lt_of_le (by norm_num) hrad
  have hsum : p.sum = fun q ↦ ∑' s, c s * q ^ s := by
    funext q
    simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  refine (p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hrad
  rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
  simpa using hq

/-- The ambient form of `y₁`: `z ↦ q ∑ aₛ qˢ` with `q = exp (2πiz)`. -/
noncomputable def Y₁ (β z : ℂ) : ℂ :=
  Complex.exp (2 * π * I * z) * ∑' s, a β s * Complex.exp (2 * π * I * z) ^ s

/-- The ambient form of `y₂`. -/
noncomputable def Y₂ (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (2 * π * I * z) ^ n₂ * (∑' s, b s * Complex.exp (2 * π * I * z) ^ s) +
    c * (2 * π * I * z) * Y₁ β z

theorem y₁_eq_Y₁ (β : ℂ) (τ : UpperHalfPlane) : y₁ β τ = Y₁ β τ := by
  simp [y₁, Y₁, Function.Periodic.qParam]

theorem y₂_eq_Y₂ (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (τ : UpperHalfPlane) :
    y₂ β c n₂ b τ = Y₂ β c n₂ b τ := by
  simp [y₂, Y₂, y₁_eq_Y₁, Function.Periodic.qParam]

theorem analyticAt_Y₁ (β : ℂ) (ha : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s)
    {z : ℂ} (hz : z ∈ Hc) : AnalyticAt ℂ (Y₁ β) z := by
  have hq := analyticAt_tsum ha (norm_exp_lt_half hz)
  have he : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (2 * π * I * z)) z := by fun_prop
  exact he.mul (hq.comp_of_eq he rfl)

theorem analyticAt_Y₂ (β c : ℂ) (n₂ : ℕ) {b : ℕ → ℂ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s)
    (hb : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) {z : ℂ} (hz : z ∈ Hc) :
    AnalyticAt ℂ (Y₂ β c n₂ b) z := by
  have hq := analyticAt_tsum hb (norm_exp_lt_half hz)
  have he : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (2 * π * I * z)) z := by fun_prop
  exact ((he.pow n₂).mul (hq.comp_of_eq he rfl)).add
    ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).mul (analyticAt_Y₁ β ha hz))

theorem Y_add_one (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (z : ℂ) :
    Y₁ β (z + 1) = Y₁ β z ∧ Y₂ β c n₂ b (z + 1) = Y₂ β c n₂ b z + 2 * π * I * c * Y₁ β z := by
  have hq : Complex.exp (2 * π * I * (z + 1)) = Complex.exp (2 * π * I * z) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h₁ : Y₁ β (z + 1) = Y₁ β z := by rw [Y₁, Y₁, hq]
  refine ⟨h₁, ?_⟩
  rw [Y₂, Y₂, h₁, hq]
  ring

/-! ### The equation on the whole half-plane `Hc` -/

/-- The monic `τ`-form of the Serre operator. -/
noncomputable def L (β : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv G) z + a₁ β z * deriv G z + a₀ β z * G z

/-- The strip `|Re z| < 1/2` inside `Hc`. -/
def strip : Set ℂ := {z | |z.re| < 1 / 2} ∩ Hc

theorem isOpen_strip : IsOpen strip :=
  ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)).inter isOpen_Hc

theorem I_mem_strip : I ∈ strip := by
  refine ⟨by simp, ?_⟩
  change Real.log 2 / (2 * π) < I.im
  rw [I_im, div_lt_one (by positivity)]
  have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
  nlinarith [Real.two_le_pi]

private theorem invQParam_exp {z : ℂ} (hz : |z.re| < 1 / 2) :
    Function.Periodic.invQParam 1 (Complex.exp (2 * π * I * z)) = z := by
  have him : (2 * π * I * z).im = 2 * π * z.re := by simp
  have hlog : Complex.log (Complex.exp (2 * π * I * z)) = 2 * π * I * z := by
    apply Complex.log_exp
    · rw [him]; nlinarith [Real.pi_pos, (abs_lt.mp hz).1]
    · rw [him]; nlinarith [Real.pi_pos, (abs_lt.mp hz).2]
  rw [Function.Periodic.invQParam, hlog, ofReal_one]
  field_simp

private theorem exp_mem_slitPlane_of_abs_re_lt {z : ℂ} (hz : |z.re| < 1 / 2) :
    Complex.exp (2 * π * I * z) ∈ slitPlane := by
  rw [Complex.exp_mem_slitPlane]
  have him : (2 * π * I * z).im = 2 * π * z.re := by simp
  rw [him]
  have h1 : -π < 2 * π * z.re := by nlinarith [Real.pi_pos, (abs_lt.mp hz).1]
  have h2 : 2 * π * z.re < π := by nlinarith [Real.pi_pos, (abs_lt.mp hz).2]
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr ⟨h1, by linarith⟩]
  exact h2.ne

/-- **Propagation of the equation.** Let `G` be analytic on `Hc`, and let `F` agree with `G` on the
strip (through `ofComplex`) and solve the Serre equation at the lifts of the slit disc. Then
`G'' + a₁ G' + a₀ G = 0` on all of `Hc`. -/
theorem L_eq_zero_on_Hc (β : ℂ) {F : UpperHalfPlane → ℂ} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Hc, AnalyticAt ℂ G z)
    (hFG : ∀ z ∈ strip, F (UpperHalfPlane.ofComplex z) = G z)
    (hF : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ β) B₀ F
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    ∀ z ∈ Hc, L β G z = 0 := by
  -- On the strip the identity in the variable `τ` applies.
  have hstrip : ∀ z ∈ strip, L β G z = 0 := by
    intro z hz
    have hU := Hc_subset_U hz.2
    have hloc : F ∘ UpperHalfPlane.ofComplex =ᶠ[nhds z] G := by
      filter_upwards [isOpen_strip.mem_nhds hz] with w hw
      exact hFG w hw
    have h := sq_mul_secondOrderSerreOperator β hU hloc (hG z hz.2)
    rw [← invQParam_exp hz.1, hF _ (exp_mem_slitPlane_of_abs_re_lt hz.1)
      (norm_exp_lt_half hz.2), mul_zero, invQParam_exp hz.1] at h
    exact h.symm
  -- The left side is analytic on the connected set `Hc`.
  have han : AnalyticOnNhd ℂ (L β G) Hc := by
    intro z hz
    have hE := analyticOnNhd_E z (Hc_subset_U hz)
    have hGz := hG z hz
    unfold L a₁ a₀
    fun_prop (disch := assumption)
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_Hc.isPreconnected
    I_mem_strip.2 (Filter.eventuallyEq_of_mem (isOpen_strip.mem_nhds I_mem_strip) hstrip) hz

/-! ### Global continuation to the whole upper half-plane -/

theorem differentiableOn_a₁ (β : ℂ) : DifferentiableOn ℂ (a₁ β) U := fun z hz ↦ by
  have h := (analyticOnNhd_E z hz).differentiableAt
  have : DifferentiableAt ℂ (a₁ β) z := by
    unfold a₁
    fun_prop
  exact this.differentiableWithinAt

theorem differentiableOn_a₀ (β : ℂ) : DifferentiableOn ℂ (a₀ β) U := fun z hz ↦ by
  have hE := analyticOnNhd_E z hz
  have h1 := hE.differentiableAt
  have h2 := hE.deriv.differentiableAt
  have : DifferentiableAt ℂ (a₀ β) z := by
    unfold a₀
    fun_prop
  exact this.differentiableWithinAt

/-- The monic `τ`-form of the Serre equation as a native linear equation on the upper
half-plane. -/
noncomputable def serreEquation (β : ℂ) : LinearEquation U 2 :=
  ⟨two_pos, ![HolomorphicFunctions.of U (a₀ β) (differentiableOn_a₀ β),
    HolomorphicFunctions.of U (a₁ β) (differentiableOn_a₁ β)]⟩

theorem serreEquation_eq {β : ℂ} {y : ℂ → ℂ} {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv 2 y z + ∑ j, HolomorphicFunctions.extend ((serreEquation β).coeff j) z *
      iteratedDeriv j y z = L β y z := by
  simp only [serreEquation, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    HolomorphicFunctions.extend_of _ hz, iteratedDeriv_zero, L,
    iteratedDeriv_succ, Fin.val_zero, Fin.val_one]
  ring

theorem isSimplyConnected_U : IsSimplyConnected (U : Set ℂ) :=
  (convex_halfSpace_im_gt (0 : ℝ)).isSimplyConnected ⟨I, by simp⟩

/-- **Global continuation.** A function analytic on `Hc` that satisfies the monic Serre
equation there is the restriction of a solution on the whole upper half-plane. -/
theorem exists_global_solution (β : ℂ) {G : ℂ → ℂ} (hG : ∀ z ∈ Hc, AnalyticAt ℂ G z)
    (hL : ∀ z ∈ Hc, L β G z = 0) :
    ∃ Y : ℂ → ℂ, (serreEquation β).IsSolution Y ∧ Set.EqOn Y G Hc := by
  have hnear : (serreEquation β).IsSolutionNear I G := by
    refine LinearEquation.isSolutionNear_iff.mpr ?_
    filter_upwards [isOpen_Hc.mem_nhds I_mem_strip.2] with z hz
    exact ⟨Hc_subset_U hz, hG z hz, by rw [serreEquation_eq (Hc_subset_U hz)]; exact hL z hz⟩
  obtain ⟨Y, hY, hYG⟩ := hnear.exists_isSolution isSimplyConnected_U
  refine ⟨Y, hY, ?_⟩
  have han : AnalyticOnNhd ℂ (Y - G) Hc := fun z hz ↦
    (hY.analyticOnNhd z (Hc_subset_U hz)).sub (hG z hz)
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_Hc.isPreconnected
    I_mem_strip.2 (by filter_upwards [hYG] with z hz; simp [hz])
  exact fun z hz ↦ sub_eq_zero.mp (h0 hz)

/-- A global solution solves the Serre equation at every point of the upper half-plane. -/
theorem secondOrderSerreOperator_eq_zero_of_isSolution (β : ℂ) {Y : ℂ → ℂ}
    (hY : (serreEquation β).IsSolution Y) (τ : UpperHalfPlane) :
    secondOrderSerreOperator 12 (B₁ β) B₀ (fun τ ↦ Y τ) τ = 0 := by
  have hz : (τ : ℂ) ∈ U := τ.im_pos
  have h := sq_mul_secondOrderSerreOperator β hz (ofComplex_eventuallyEq hz) (hY.analyticOnNhd _ hz)
  have hL := hY.eq_zero _ hz
  rw [serreEquation_eq hz] at hL
  rw [show deriv (deriv Y) τ + a₁ β τ * deriv Y τ + a₀ β τ * Y τ = L β Y τ from rfl, hL,
    UpperHalfPlane.ofComplex_apply] at h
  have h2 : (2 * π * I : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 two_pi_I_ne_zero
  exact (mul_eq_zero.mp h).resolve_left h2

/-- **Global logarithmic solutions, ambient form.** Let `ordinarySolution β` and
`logSolution β n₂ c b` solve the Serre equation at the lifts of the slit disc of radius `1 / 2`,
with convergent series. Then there are global solutions `G₁`, `G₂` of the monic `τ`-form of the
Serre equation on the upper half-plane that agree with `y₁`, `y₂` where `Im τ > log 2 / 2π` and
satisfy `G₁(z + 1) = G₁(z)` and `G₂(z + 1) = G₂(z) + 2πi c G₁(z)` everywhere. The translation law
at low height follows from analyticity, not from moving points by integers. -/
theorem exists_global_log_solutions_ambient (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ)
    (ha : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s)
    (hb : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s)
    (hord : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ β) B₀
        (fun τ ↦ ordinarySolution β (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0)
    (hlog : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ β) B₀
        (fun τ ↦ logSolution β n₂ c b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    ∃ G₁ G₂ : ℂ → ℂ, (serreEquation β).IsSolution G₁ ∧ (serreEquation β).IsSolution G₂ ∧
      (∀ τ : UpperHalfPlane, (τ : ℂ) ∈ Hc → G₁ τ = y₁ β τ ∧ G₂ τ = y₂ β c n₂ b τ) ∧
      ∀ z ∈ U, G₁ (z + 1) = G₁ z ∧ G₂ (z + 1) = G₂ z + 2 * π * I * c * G₁ z := by
  have hagree : ∀ z ∈ strip, ∀ (F : UpperHalfPlane → ℂ) (G : ℂ → ℂ),
      (∀ τ : UpperHalfPlane, |τ.re| < 1 / 2 → F τ = G τ) →
        F (UpperHalfPlane.ofComplex z) = G z := by
    intro z hz F G hFG
    have hz0 : (0 : ℝ) < z.im := Hc_subset_U hz.2
    have := hFG (UpperHalfPlane.ofComplex z) (by
      simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz0] using hz.1)
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz0] using this
  have hL₁ := L_eq_zero_on_Hc β (fun z hz ↦ analyticAt_Y₁ β ha hz)
    (fun z hz ↦ hagree z hz _ _ fun τ hτ ↦ by
      rw [← y₁_eq_Y₁, (y_eq_of_abs_re_lt β c n₂ b hτ).1]) hord
  have hL₂ := L_eq_zero_on_Hc β (fun z hz ↦ analyticAt_Y₂ β c n₂ ha hb hz)
    (fun z hz ↦ hagree z hz _ _ fun τ hτ ↦ by
      rw [← y₂_eq_Y₂, (y_eq_of_abs_re_lt β c n₂ b hτ).2]) hlog
  obtain ⟨G₁, hG₁, hG₁Y⟩ := exists_global_solution β (fun z hz ↦ analyticAt_Y₁ β ha hz) hL₁
  obtain ⟨G₂, hG₂, hG₂Y⟩ :=
    exists_global_solution β (fun z hz ↦ analyticAt_Y₂ β c n₂ ha hb hz) hL₂
  -- Translation law: an analytic function on the connected upper half-plane vanishing on `Hc`.
  have htrans : ∀ (G : ℂ → ℂ) (K : ℂ → ℂ), (serreEquation β).IsSolution G →
      AnalyticOnNhd ℂ K U → (∀ z ∈ Hc, G (z + 1) = K z) → ∀ z ∈ U, G (z + 1) = K z := by
    intro G K hG hK hGK z hz
    have hshift : AnalyticOnNhd ℂ (fun w ↦ G (w + 1) - K w) U := fun w hw ↦ by
      have hw1 : w + 1 ∈ U := by
        change (0 : ℝ) < (w + 1).im
        simpa using (show (0 : ℝ) < w.im from hw)
      exact ((hG.analyticOnNhd _ hw1).comp_of_eq (analyticAt_id.add analyticAt_const) rfl).sub
        (hK w hw)
    have hconn : IsPreconnected (U : Set ℂ) := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
    have h0 := hshift.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
      (Hc_subset_U I_mem_strip.2) (by
        filter_upwards [isOpen_Hc.mem_nhds I_mem_strip.2] with w hw
        simp [hGK w hw])
    exact sub_eq_zero.mp (h0 hz)
  have hHc1 : ∀ z ∈ Hc, z + 1 ∈ Hc := fun z hz ↦ by
    simp only [Hc, Set.mem_ofPred_eq, add_im, one_im, add_zero] at hz ⊢
    exact hz
  have ht₁ := htrans G₁ G₁ hG₁ hG₁.analyticOnNhd fun z hz ↦ by
    rw [hG₁Y (hHc1 z hz), hG₁Y hz, (Y_add_one β c n₂ b z).1]
  have ht₂ := htrans G₂ (fun z ↦ G₂ z + 2 * π * I * c * G₁ z) hG₂
    (fun z hz ↦ (hG₂.analyticOnNhd z hz).add (analyticAt_const.mul (hG₁.analyticOnNhd z hz)))
    fun z hz ↦ by
      rw [hG₂Y (hHc1 z hz), hG₂Y hz, hG₁Y hz, (Y_add_one β c n₂ b z).2]
  exact ⟨G₁, G₂, hG₁, hG₂,
    fun τ hτ ↦ ⟨(hG₁Y hτ).trans (y₁_eq_Y₁ β τ).symm, (hG₂Y hτ).trans (y₂_eq_Y₂ β c n₂ b τ).symm⟩,
    fun z hz ↦ ⟨ht₁ z hz, ht₂ z hz⟩⟩

/-- Global solutions with a translation law of this form are linearly independent, once the
first agrees above height `log 2 / 2π` with a nonvanishing `y₁`. -/
theorem linearIndependent_global {β c : ℂ} (hc : c ≠ 0) {Ψ₁ Ψ₂ : UpperHalfPlane → ℂ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s)
    (hagree : ∀ τ : UpperHalfPlane, (τ : ℂ) ∈ Hc → Ψ₁ τ = y₁ β τ)
    (htrans : ∀ τ : UpperHalfPlane, Ψ₁ ((1 : ℝ) +ᵥ τ) = Ψ₁ τ ∧
      Ψ₂ ((1 : ℝ) +ᵥ τ) = Ψ₂ τ + 2 * π * I * c * Ψ₁ τ) :
    LinearIndependent ℂ ![Ψ₁, Ψ₂] := by
  obtain ⟨τ, hτ1, hτ⟩ := exists_y₁_ne_zero β ha
  have hτHc : (τ : ℂ) ∈ Hc := by
    change Real.log 2 / (2 * π) < (τ : ℂ).im
    rw [UpperHalfPlane.coe_im, div_lt_iff₀ (by positivity)]
    have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
    nlinarith [Real.two_le_pi]
  exact linearIndependent_of_vadd_one (mul_ne_zero two_pi_I_ne_zero hc) (fun τ ↦ (htrans τ).1)
    (fun τ ↦ by rw [(htrans τ).2, mul_assoc]) ⟨τ, by rw [hagree τ hτHc]; exact hτ⟩

/-! ### Completeness of the solution space -/

/-- The Wronskian at `τ` of two functions on the upper half-plane, with derivatives taken in the
ambient variable `τ ∈ ℂ`. -/
noncomputable def wronskian (f g : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) : ℂ :=
  f τ * deriv (g ∘ UpperHalfPlane.ofComplex) τ - deriv (f ∘ UpperHalfPlane.ofComplex) τ * g τ

open scoped Manifold in
/-- A holomorphic function on the upper half-plane solving the Serre equation at every point
gives, through `ofComplex`, a solution of the monic `τ`-form of the equation. -/
theorem isSolution_comp_ofComplex (β : ℂ) {F : UpperHalfPlane → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hS : ∀ τ, secondOrderSerreOperator 12 (B₁ β) B₀ F τ = 0) :
    (serreEquation β).IsSolution (F ∘ UpperHalfPlane.ofComplex) := by
  have han : AnalyticOnNhd ℂ (F ∘ UpperHalfPlane.ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd U.isOpen
  refine ((serreEquation β).isSolution_iff _).mpr ⟨han, fun z hz ↦ ?_⟩
  rw [serreEquation_eq hz]
  have h := sq_mul_secondOrderSerreOperator β hz Filter.EventuallyEq.rfl (han z hz)
  rw [hS, mul_zero] at h
  exact h.symm

/-- **Cramer's rule for the monic Serre equation.** If two solutions `G₁`, `G₂` have nonzero
Wronskian `W` at `z₀`, every solution `Y` equals `u G₁ + v G₂` on the upper half-plane, where
`u = (Y G₂' - Y' G₂)(z₀) / W` and `v = (G₁ Y' - G₁' Y)(z₀) / W`. -/
theorem eqOn_wronskian_combination (β : ℂ) {G₁ G₂ Y : ℂ → ℂ}
    (h₁ : (serreEquation β).IsSolution G₁) (h₂ : (serreEquation β).IsSolution G₂)
    (hY : (serreEquation β).IsSolution Y) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hW : G₁ z₀ * deriv G₂ z₀ - deriv G₁ z₀ * G₂ z₀ ≠ 0) :
    Set.EqOn Y (fun z ↦
      (Y z₀ * deriv G₂ z₀ - deriv Y z₀ * G₂ z₀) / (G₁ z₀ * deriv G₂ z₀ - deriv G₁ z₀ * G₂ z₀) *
          G₁ z +
        (G₁ z₀ * deriv Y z₀ - deriv G₁ z₀ * Y z₀) /
          (G₁ z₀ * deriv G₂ z₀ - deriv G₁ z₀ * G₂ z₀) * G₂ z) U := by
  set W := G₁ z₀ * deriv G₂ z₀ - deriv G₁ z₀ * G₂ z₀
  set u := (Y z₀ * deriv G₂ z₀ - deriv Y z₀ * G₂ z₀) / W
  set v := (G₁ z₀ * deriv Y z₀ - deriv G₁ z₀ * Y z₀) / W
  have hK : (serreEquation β).IsSolution (fun z ↦ u * G₁ z + v * G₂ z) :=
    ((h₁.const_smul u).add (h₂.const_smul v)).congr fun z _ ↦ by simp
  have hd : HasDerivAt (fun z ↦ u * G₁ z + v * G₂ z) (u * deriv G₁ z₀ + v * deriv G₂ z₀) z₀ :=
    (((h₁.analyticOnNhd z₀ hz₀).differentiableAt.hasDerivAt.const_mul u).add
      ((h₂.analyticOnNhd z₀ hz₀).differentiableAt.hasDerivAt.const_mul v))
  refine hY.eqOn_of_isPreconnected_of_iteratedDeriv_eq
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected hK hz₀ fun j ↦ ?_
  fin_cases j
  · simp only [iteratedDeriv_zero, u, v]
    field_simp
    ring
  · simp only [iteratedDeriv_one, hd.deriv, u, v]
    field_simp
    ring

/-- Two solutions of the monic Serre equation whose restrictions to the upper half-plane are
linearly independent have nonzero Wronskian at every point. -/
theorem wronskian_ne_zero (β : ℂ) {G₁ G₂ : ℂ → ℂ}
    (h₁ : (serreEquation β).IsSolution G₁) (h₂ : (serreEquation β).IsSolution G₂)
    (hli : LinearIndependent ℂ ![fun τ : UpperHalfPlane ↦ G₁ τ, fun τ ↦ G₂ τ]) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) : G₁ z₀ * deriv G₂ z₀ - deriv G₁ z₀ * G₂ z₀ ≠ 0 := by
  intro hW
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (!![G₁ z₀, G₂ z₀; deriv G₁ z₀, deriv G₂ z₀]).det = 0 by
      rw [Matrix.det_fin_two_of]; linear_combination hW)
  have hw₀ : w 0 * G₁ z₀ + w 1 * G₂ z₀ = 0 := by
    have := congrFun hw 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Pi.zero_apply] at this
    linear_combination this
  have hw₁ : w 0 * deriv G₁ z₀ + w 1 * deriv G₂ z₀ = 0 := by
    have := congrFun hw 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Pi.zero_apply] at this
    linear_combination this
  have hK : (serreEquation β).IsSolution (fun z ↦ w 0 * G₁ z + w 1 * G₂ z) :=
    ((h₁.const_smul (w 0)).add (h₂.const_smul (w 1))).congr fun z _ ↦ by simp
  have hd : HasDerivAt (fun z ↦ w 0 * G₁ z + w 1 * G₂ z)
      (w 0 * deriv G₁ z₀ + w 1 * deriv G₂ z₀) z₀ :=
    (((h₁.analyticOnNhd z₀ hz₀).differentiableAt.hasDerivAt.const_mul _).add
      ((h₂.analyticOnNhd z₀ hz₀).differentiableAt.hasDerivAt.const_mul _))
  have h0 := hK.eqOn_of_isPreconnected_of_iteratedDeriv_eq
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected (serreEquation β).isSolution_zero hz₀
    fun j ↦ by
      fin_cases j
      · simpa using hw₀
      · simpa [hd.deriv] using hw₁
  have hst := LinearIndependent.pair_iff.mp hli (w 0) (w 1) (funext fun τ ↦ by
    simpa using h0 (show (τ : ℂ) ∈ U from τ.im_pos))
  exact hw0 (funext fun i ↦ by fin_cases i <;> simp [hst.1, hst.2])

/-- The Wronskian of the restrictions of two solutions is the ambient Wronskian. -/
theorem wronskian_eq (G₁ G₂ : ℂ → ℂ) (τ : UpperHalfPlane) :
    wronskian (fun τ ↦ G₁ τ) (fun τ ↦ G₂ τ) τ = G₁ τ * deriv G₂ τ - deriv G₁ τ * G₂ τ := by
  have hz : (τ : ℂ) ∈ U := τ.im_pos
  rw [wronskian, (ofComplex_eventuallyEq hz).deriv_eq, (ofComplex_eventuallyEq hz).deriv_eq]

open scoped Manifold in
/-- **Completeness and uniqueness for a basis of global solutions.** Let `G₁`, `G₂` be solutions
of the monic Serre equation whose restrictions `Ψ₁`, `Ψ₂` to the upper half-plane are linearly
independent. At every `τ₀` the Wronskian `W = W(Ψ₁, Ψ₂)(τ₀)` is nonzero, and for every
holomorphic solution `F` of the Serre equation on the upper half-plane, `F = u Ψ₁ + v Ψ₂` holds
exactly for `u = W(F, Ψ₂)(τ₀) / W` and `v = W(Ψ₁, F)(τ₀) / W`. -/
theorem wronskian_ne_zero_and_eq_iff (β : ℂ) {G₁ G₂ : ℂ → ℂ}
    (h₁ : (serreEquation β).IsSolution G₁) (h₂ : (serreEquation β).IsSolution G₂)
    (hli : LinearIndependent ℂ ![fun τ : UpperHalfPlane ↦ G₁ τ, fun τ ↦ G₂ τ])
    (τ₀ : UpperHalfPlane) :
    wronskian (fun τ ↦ G₁ τ) (fun τ ↦ G₂ τ) τ₀ ≠ 0 ∧
      ∀ F : UpperHalfPlane → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F →
        (∀ τ, secondOrderSerreOperator 12 (B₁ β) B₀ F τ = 0) → ∀ u v : ℂ,
          ((∀ τ, F τ = u * G₁ τ + v * G₂ τ) ↔
            u = wronskian F (fun τ ↦ G₂ τ) τ₀ / wronskian (fun τ ↦ G₁ τ) (fun τ ↦ G₂ τ) τ₀ ∧
              v = wronskian (fun τ ↦ G₁ τ) F τ₀ /
                wronskian (fun τ ↦ G₁ τ) (fun τ ↦ G₂ τ) τ₀) := by
  have hz₀ : (τ₀ : ℂ) ∈ U := τ₀.im_pos
  have hW := wronskian_ne_zero β h₁ h₂ hli hz₀
  rw [wronskian_eq]
  refine ⟨hW, fun F hF hS ↦ ?_⟩
  have hY := isSolution_comp_ofComplex β hF hS
  have hrep := eqOn_wronskian_combination β h₁ h₂ hY hz₀ hW
  have hFτ : ∀ τ : UpperHalfPlane, (F ∘ UpperHalfPlane.ofComplex) τ = F τ := fun τ ↦ by
    simp [UpperHalfPlane.ofComplex_apply]
  have hrep' : ∀ τ : UpperHalfPlane, F τ =
      wronskian F (fun τ ↦ G₂ τ) τ₀ / (G₁ τ₀ * deriv G₂ τ₀ - deriv G₁ τ₀ * G₂ τ₀) * G₁ τ +
        wronskian (fun τ ↦ G₁ τ) F τ₀ / (G₁ τ₀ * deriv G₂ τ₀ - deriv G₁ τ₀ * G₂ τ₀) * G₂ τ := by
    intro τ
    have h := hrep (show (τ : ℂ) ∈ U from τ.im_pos)
    have hz : (τ₀ : ℂ) ∈ U := hz₀
    simp only [hFτ] at h
    rw [h, wronskian, wronskian, (ofComplex_eventuallyEq hz).deriv_eq,
      (ofComplex_eventuallyEq hz).deriv_eq]
  intro u v
  constructor
  · intro huv
    have hst := LinearIndependent.pair_iff.mp hli
      (u - wronskian F (fun τ ↦ G₂ τ) τ₀ / (G₁ τ₀ * deriv G₂ τ₀ - deriv G₁ τ₀ * G₂ τ₀))
      (v - wronskian (fun τ ↦ G₁ τ) F τ₀ / (G₁ τ₀ * deriv G₂ τ₀ - deriv G₁ τ₀ * G₂ τ₀))
      (funext fun τ ↦ by
        have h1 := huv τ
        have h2 := hrep' τ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination h2 - h1)
    exact ⟨sub_eq_zero.mp hst.1, sub_eq_zero.mp hst.2⟩
  · rintro ⟨rfl, rfl⟩
    exact hrep'

open scoped Manifold in
/-- **A complete basis of global logarithmic solutions.** Under the hypotheses of
`exists_global_log_solutions_ambient` and `c ≠ 0`, there are linearly independent solutions
`Ψ₁`, `Ψ₂` of the Serre equation on the whole upper half-plane, with translation matrix
`[[1, 2πi c], [0, 1]]`, such that at every `τ₀` their Wronskian is nonzero and every holomorphic
solution `F` is `u Ψ₁ + v Ψ₂` exactly for `u = W(F, Ψ₂)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)` and
`v = W(Ψ₁, F)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)`. -/
theorem exists_global_log_basis (β c : ℂ) (n₂ : ℕ) (b : ℕ → ℂ) (hc : c ≠ 0)
    (ha : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ a β s * q ^ s)
    (hb : ∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s)
    (hord : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ β) B₀
        (fun τ ↦ ordinarySolution β (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0)
    (hlog : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ β) B₀
        (fun τ ↦ logSolution β n₂ c b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    ∃ Ψ₁ Ψ₂ : UpperHalfPlane → ℂ,
      (∀ τ, secondOrderSerreOperator 12 (B₁ β) B₀ Ψ₁ τ = 0) ∧
      (∀ τ, secondOrderSerreOperator 12 (B₁ β) B₀ Ψ₂ τ = 0) ∧
      LinearIndependent ℂ ![Ψ₁, Ψ₂] ∧
      (∀ τ : UpperHalfPlane, Ψ₁ ((1 : ℝ) +ᵥ τ) = Ψ₁ τ ∧
        Ψ₂ ((1 : ℝ) +ᵥ τ) = Ψ₂ τ + 2 * π * I * c * Ψ₁ τ) ∧
      ∀ τ₀ : UpperHalfPlane, wronskian Ψ₁ Ψ₂ τ₀ ≠ 0 ∧
        ∀ F : UpperHalfPlane → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F →
          (∀ τ, secondOrderSerreOperator 12 (B₁ β) B₀ F τ = 0) → ∀ u v : ℂ,
            ((∀ τ, F τ = u * Ψ₁ τ + v * Ψ₂ τ) ↔
              u = wronskian F Ψ₂ τ₀ / wronskian Ψ₁ Ψ₂ τ₀ ∧
                v = wronskian Ψ₁ F τ₀ / wronskian Ψ₁ Ψ₂ τ₀) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hag, htr⟩ :=
    exists_global_log_solutions_ambient β c n₂ b ha hb hord hlog
  have htr' : ∀ τ : UpperHalfPlane, G₁ ((1 : ℝ) +ᵥ τ : UpperHalfPlane) = G₁ τ ∧
      G₂ ((1 : ℝ) +ᵥ τ : UpperHalfPlane) = G₂ τ + 2 * π * I * c * G₁ τ := fun τ ↦ by
    simp only [UpperHalfPlane.coe_vadd, ofReal_one]
    rw [add_comm (1 : ℂ)]
    exact htr _ τ.im_pos
  have hli := linearIndependent_global (Ψ₁ := fun τ ↦ G₁ τ) (Ψ₂ := fun τ ↦ G₂ τ) hc ha
    (fun τ hτ ↦ (hag τ hτ).1) htr'
  exact ⟨fun τ ↦ G₁ τ, fun τ ↦ G₂ τ, secondOrderSerreOperator_eq_zero_of_isSolution β hG₁,
    secondOrderSerreOperator_eq_zero_of_isSolution β hG₂, hli, htr',
    wronskian_ne_zero_and_eq_iff β hG₁ hG₂ hli⟩

open scoped Manifold in
/-- **Global solutions at the integer difference `β = 7 / 6`.** There are linearly independent
functions `Ψ₁`, `Ψ₂` on the whole upper half-plane solving the Serre equation everywhere, with
translation matrix `[[1, 8πi], [0, 1]]`. At every `τ₀` their Wronskian is nonzero, and every
holomorphic solution `F` is `u Ψ₁ + v Ψ₂` exactly for the Cramer coefficients
`u = W(F, Ψ₂)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)` and `v = W(Ψ₁, F)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)`. -/
theorem exists_global_resonant : ∃ Ψ₁ Ψ₂ : UpperHalfPlane → ℂ,
    (∀ τ, secondOrderSerreOperator 12 (B₁ (7 / 6)) B₀ Ψ₁ τ = 0) ∧
    (∀ τ, secondOrderSerreOperator 12 (B₁ (7 / 6)) B₀ Ψ₂ τ = 0) ∧
    LinearIndependent ℂ ![Ψ₁, Ψ₂] ∧
    (∀ τ : UpperHalfPlane, Ψ₁ ((1 : ℝ) +ᵥ τ) = Ψ₁ τ ∧
      Ψ₂ ((1 : ℝ) +ᵥ τ) = Ψ₂ τ + 8 * π * I * Ψ₁ τ) ∧
    ∀ τ₀ : UpperHalfPlane, wronskian Ψ₁ Ψ₂ τ₀ ≠ 0 ∧
      ∀ F : UpperHalfPlane → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F →
        (∀ τ, secondOrderSerreOperator 12 (B₁ (7 / 6)) B₀ F τ = 0) → ∀ u v : ℂ,
          ((∀ τ, F τ = u * Ψ₁ τ + v * Ψ₂ τ) ↔
            u = wronskian F Ψ₂ τ₀ / wronskian Ψ₁ Ψ₂ τ₀ ∧
              v = wronskian Ψ₁ F τ₀ / wronskian Ψ₁ Ψ₂ τ₀) := by
  obtain ⟨b, -, hb, hlog⟩ := exists_resonant_log_solution
  obtain ⟨ha, hord⟩ := ordinarySolution_spec (7 / 6) fun n hn ↦ indicialShift_seven_sixths hn
  obtain ⟨Ψ₁, Ψ₂, h₁, h₂, hli, htr, hcomp⟩ :=
    exists_global_log_basis (7 / 6) 4 0 b (by norm_num) ha hb hord (by simpa using hlog)
  exact ⟨Ψ₁, Ψ₂, h₁, h₂, hli, fun τ ↦ ⟨(htr τ).1, by rw [(htr τ).2]; ring⟩, hcomp⟩

open scoped Manifold in
/-- **Global solutions at the double root `β = 1 / 6`.** There are linearly independent functions
`Ψ₁`, `Ψ₂` on the whole upper half-plane solving the Serre equation everywhere, with translation
matrix `[[1, 2πi], [0, 1]]`. At every `τ₀` their Wronskian is nonzero, and every holomorphic
solution `F` is `u Ψ₁ + v Ψ₂` exactly for the Cramer coefficients
`u = W(F, Ψ₂)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)` and `v = W(Ψ₁, F)(τ₀) / W(Ψ₁, Ψ₂)(τ₀)`. -/
theorem exists_global_double : ∃ Ψ₁ Ψ₂ : UpperHalfPlane → ℂ,
    (∀ τ, secondOrderSerreOperator 12 (B₁ (1 / 6)) B₀ Ψ₁ τ = 0) ∧
    (∀ τ, secondOrderSerreOperator 12 (B₁ (1 / 6)) B₀ Ψ₂ τ = 0) ∧
    LinearIndependent ℂ ![Ψ₁, Ψ₂] ∧
    (∀ τ : UpperHalfPlane, Ψ₁ ((1 : ℝ) +ᵥ τ) = Ψ₁ τ ∧
      Ψ₂ ((1 : ℝ) +ᵥ τ) = Ψ₂ τ + 2 * π * I * Ψ₁ τ) ∧
    ∀ τ₀ : UpperHalfPlane, wronskian Ψ₁ Ψ₂ τ₀ ≠ 0 ∧
      ∀ F : UpperHalfPlane → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F →
        (∀ τ, secondOrderSerreOperator 12 (B₁ (1 / 6)) B₀ F τ = 0) → ∀ u v : ℂ,
          ((∀ τ, F τ = u * Ψ₁ τ + v * Ψ₂ τ) ↔
            u = wronskian F Ψ₂ τ₀ / wronskian Ψ₁ Ψ₂ τ₀ ∧
              v = wronskian Ψ₁ F τ₀ / wronskian Ψ₁ Ψ₂ τ₀) := by
  obtain ⟨b, -, hb, hlog⟩ := exists_double_log_solution
  obtain ⟨ha, hord⟩ := ordinarySolution_spec (1 / 6) fun n hn ↦ indicialShift_one_sixth hn
  obtain ⟨Ψ₁, Ψ₂, h₁, h₂, hli, htr, hcomp⟩ :=
    exists_global_log_basis (1 / 6) 1 1 b one_ne_zero ha hb hord (by simpa using hlog)
  exact ⟨Ψ₁, Ψ₂, h₁, h₂, hli, fun τ ↦ ⟨(htr τ).1, by rw [(htr τ).2]; ring⟩, hcomp⟩

end TauCeti.ModularCovariantDifferentialEquations.ResonantE2
