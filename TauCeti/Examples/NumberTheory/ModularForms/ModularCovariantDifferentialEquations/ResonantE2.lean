/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.SecondOrderFrobenius
import TauCeti.Algebra.BigOperators.TriangularInversion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.CuspFunction

/-!
# Two logarithmic Frobenius solutions for second-order Serre equations

For the weight-12 second-order Serre operator with constant first coefficient β and zero
zeroth coefficient, the cusp-coordinate indicial roots are 1 and 7 / 6 − β. Resonance occurs
when β − 1 / 6 is an integer. For β = N + 1 / 6 with N a natural number the roots are 1 and
1 − N; the logarithmic solution is constructed for every such N at once
(`exists_log_solution_natCast_add_one_sixth`) and specialized to β = 7 / 6 (roots 0 and 1) and
β = 1 / 6 (double root 1).

On the slit disc of radius 1 / 2, the normalized solution at the root 1 is q times a convergent
power series. The second solution is q^(1 − N) times a convergent power series ∑ bₛ qˢ plus
c times the first solution times the principal logarithm. For N ≥ 1 it is normalized by b₀ = 1
and b_N = 0, and the logarithmic coefficient c is then determined by the recursion; for
β = 7 / 6 (N = 1) this gives b₁ = 0 and c = 4. At the double root β = 1 / 6 (N = 0) the
normalization is b₀ = 0 and c = 1. The equations are evaluated at the principal lifts of points
in the slit disc.

These examples exercise `regularSingular_log_modular_solution` for every N ≥ 0, which covers
both a positive integer difference of the roots and a double root.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  <https://arxiv.org/abs/1310.4458>, §2.4, equation (15), for the Serre derivative.
* NIST Digital Library of Mathematical Functions, §2.7(i), equations (2.7.4)–(2.7.6),
  <https://dlmf.nist.gov/2.7.i>, for the local Frobenius normalization.
-/

public section

open Complex PowerSeries
open scoped Real

namespace TauCeti.ModularCovariantDifferentialEquations.ResonantE2

/-- The cusp function of `E₂`. -/
private noncomputable abbrev e : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2

/-- The first Serre coefficient, the constant `β`. -/
noncomputable abbrev B₁ (β : ℂ) : UpperHalfPlane → ℂ := fun _ ↦ β

/-- The zeroth Serre coefficient, zero. -/
noncomputable abbrev B₀ : UpperHalfPlane → ℂ := fun _ ↦ 0

/-- `q` times the first coefficient of the ordinary equation, extended across `q = 0`:
`1 + β - 13 / 6 e(q)`. -/
private noncomputable def φ (β q : ℂ) : ℂ := 1 + (β - (12 + 1) / 6 * e q)

/-- `q²` times the zeroth coefficient of the ordinary equation, extended across `q = 0`:
`-β e(q) + 7 / 6 e(q)² - θ e(q)`. -/
private noncomputable def ψ (β q : ℂ) : ℂ :=
  0 - 12 / 12 * β * e q + 12 * (12 + 2) / 144 * e q ^ 2 - 12 / 12 * (q * deriv e q)

private theorem analyticAt_φ (β : ℂ) {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ (φ β) q := by
  have he := TauCeti.EisensteinSeries.analyticAt_cuspFunction_E2 hq
  unfold φ
  fun_prop

private theorem analyticAt_ψ (β : ℂ) {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ (ψ β) q := by
  have he := TauCeti.EisensteinSeries.analyticAt_cuspFunction_E2 hq
  unfold ψ
  fun_prop

private theorem φ_eq (β : ℂ) {q : ℂ} (hq : q ≠ 0) :
    φ β q = q * modularOrdinaryFirstCoeff 12 (B₁ β) q := by
  rw [mul_modularOrdinaryFirstCoeff hq, UpperHalfPlane.cuspFunction_const, φ]
  ring

private theorem ψ_eq (β : ℂ) {q : ℂ} (hq : q ≠ 0) :
    ψ β q = q ^ 2 * modularOrdinaryZeroCoeff 12 (B₁ β) B₀ q := by
  rw [sq_mul_modularOrdinaryZeroCoeff hq, UpperHalfPlane.cuspFunction_const,
    UpperHalfPlane.cuspFunction_const, eulerDeriv_apply, ψ, smul_eq_mul]

private theorem deriv_ψ_zero (β : ℂ) : deriv (ψ β) 0 = 24 * β - 32 := by
  have he := TauCeti.EisensteinSeries.analyticAt_cuspFunction_E2 (q := 0) (by simp)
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
  rw [hψ'.deriv, e, TauCeti.EisensteinSeries.deriv_cuspFunction_E2_zero,
    TauCeti.EisensteinSeries.cuspFunction_E2_zero]
  norm_num
  ring

/-! ### Coefficient series on the disc of radius `1 / 2` -/

/-- The radius `1 / 2` of the disc on which the coefficient series are expanded. -/
private noncomputable def r₀ : NNReal := ⟨1 / 2, by norm_num⟩

private theorem coe_r₀ : (r₀ : ℝ) = 1 / 2 := by
  rw [r₀]
  rfl

/-- The power series of `φ β` on the closed disc of radius `1 / 2`. -/
private noncomputable def pφ (β : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries (φ β) 0 r₀

/-- The power series of `ψ β` on the closed disc of radius `1 / 2`. -/
private noncomputable def pψ (β : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries (ψ β) 0 r₀

private theorem norm_lt_one_of_mem_closedBall {q : ℂ}
    (hq : q ∈ Metric.closedBall (0 : ℂ) r₀) : ‖q‖ < 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, coe_r₀] at hq
  linarith

private theorem hasFPowerSeriesOnBall_φ (β : ℂ) : HasFPowerSeriesOnBall (φ β) (pφ β) 0 r₀ :=
  DifferentiableOn.hasFPowerSeriesOnBall (fun _ hq ↦
    (analyticAt_φ β (norm_lt_one_of_mem_closedBall hq)).differentiableAt.differentiableWithinAt)
    (by rw [← NNReal.coe_pos, coe_r₀]; norm_num)

private theorem hasFPowerSeriesOnBall_ψ (β : ℂ) : HasFPowerSeriesOnBall (ψ β) (pψ β) 0 r₀ :=
  DifferentiableOn.hasFPowerSeriesOnBall (fun _ hq ↦
    (analyticAt_ψ β (norm_lt_one_of_mem_closedBall hq)).differentiableAt.differentiableWithinAt)
    (by rw [← NNReal.coe_pos, coe_r₀]; norm_num)

private theorem hasSum_coeff_mul_pow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesOnBall f p 0 r₀) {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ p.coeff n * q ^ n) (f q) := by
  have h : ‖q‖ₑ < r₀ := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, coe_r₀]
    exact hq
  have hf' : HasFPowerSeriesOnBall f (.ofScalars ℂ p.coeff) 0 r₀ := by
    rwa [FormalMultilinearSeries.ofScalars_coeff]
  exact hf'.hasSum_ofScalars h

/-- The coefficients of `q` times the first ordinary coefficient. -/
private noncomputable def fs (β : ℂ) (n : ℕ) : ℂ := (pφ β).coeff n

/-- The coefficients of `q²` times the zeroth ordinary coefficient. -/
private noncomputable def gs (β : ℂ) (n : ℕ) : ℂ := (pψ β).coeff n

private theorem hasSum_fs (β : ℂ) {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ fs β n * q ^ n) (q * modularOrdinaryFirstCoeff 12 (B₁ β) q) := by
  rw [← φ_eq β (norm_pos_iff.mp hq0)]
  exact hasSum_coeff_mul_pow (hasFPowerSeriesOnBall_φ β) hq

private theorem hasSum_gs (β : ℂ) {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n ↦ gs β n * q ^ n) (q ^ 2 * modularOrdinaryZeroCoeff 12 (B₁ β) B₀ q) := by
  rw [← ψ_eq β (norm_pos_iff.mp hq0)]
  exact hasSum_coeff_mul_pow (hasFPowerSeriesOnBall_ψ β) hq

private theorem fs_zero (β : ℂ) : fs β 0 = β - 7 / 6 := by
  rw [(coeff_zero_eq_and_tendsto_cuspFunction_of_hasSum_mul_modularOrdinaryFirstCoeff
    (r := 1 / 2) (by norm_num) 12 (B₁ β) (fs β) (fun _ h0 h ↦ hasSum_fs β h0 h)).1,
    UpperHalfPlane.cuspFunction_const]
  ring

private theorem gs_zero (β : ℂ) : gs β 0 = 7 / 6 - β := by
  rw [coeff_zero_eq_of_hasSum_sq_mul_modularOrdinaryZeroCoeff (r := 1 / 2) (by norm_num) 12
    (B₁ β) B₀ (fs β) (gs β) (fun _ h0 h ↦ hasSum_fs β h0 h) (fun _ h0 h ↦ hasSum_gs β h0 h),
    UpperHalfPlane.cuspFunction_const, UpperHalfPlane.cuspFunction_const]
  ring

private theorem gs_one (β : ℂ) : gs β 1 = 24 * β - 32 := by
  rw [← deriv_ψ_zero, (hasFPowerSeriesOnBall_ψ β).hasFPowerSeriesAt.deriv]
  -- Both coefficient formulas evaluate the first multilinear map on the constant tuple 1.
  rfl

/-- The two roots of the weight-12 modular indicial polynomial are 1 and 7 / 6 − β. -/
theorem modularIndicialPolynomial_eq (β α : ℂ) :
    modularIndicialPolynomial 12 β 0 α = (α - 1) * (α - (7 / 6 - β)) := by
  rw [modularIndicialPolynomial_def]
  ring

private theorem ordinaryIndicial_eq (β α : ℂ) :
    α * (α - 1) + fs β 0 * α + gs β 0 = (α - 1) * (α - (7 / 6 - β)) := by
  rw [regularSingular_indicial_eq_modular_of_coefficients (r := 1 / 2) (by norm_num) 12 α (B₁ β) B₀
    (fs β) (gs β) (fun _ h0 h ↦ hasSum_fs β h0 h) (fun _ h0 h ↦ hasSum_gs β h0 h),
    UpperHalfPlane.cuspFunction_const, UpperHalfPlane.cuspFunction_const,
    modularIndicialPolynomial_eq]

private theorem modularIndicialPolynomial_one (β : ℂ) : modularIndicialPolynomial 12
    (UpperHalfPlane.cuspFunction 1 (B₁ β) 0) (UpperHalfPlane.cuspFunction 1 B₀ 0) 1 = 0 := by
  rw [UpperHalfPlane.cuspFunction_const, UpperHalfPlane.cuspFunction_const,
    modularIndicialPolynomial_eq]
  simp

/-! ### The Frobenius solution at the root `1` -/

/-- The indicial value at the shifted root 1 + n. -/
noncomputable def indicialShift (β : ℂ) (n : ℕ) : ℂ :=
  modularIndicialPolynomial 12 β 0 (1 + n)

theorem indicialShift_def (β : ℂ) (n : ℕ) :
    indicialShift β n = modularIndicialPolynomial 12 β 0 (1 + n) := (rfl)

/-- The Frobenius coefficients at the indicial root `1`: the solution of the triangular Frobenius
recursion with `a₀ = 1`, taking the value `1` at any other index where the indicial shift
vanishes. -/
noncomputable def a (β : ℂ) : ℕ → ℂ :=
  triangularSolve (indicialShift β) (fun s j ↦ (1 + j) * fs β (s - j) + gs β (s - j)) 0 1

@[simp] theorem a_zero (β : ℂ) : a β 0 = 1 :=
  triangularSolve_of_eq_zero _ _ _ (by simp [indicialShift_def, modularIndicialPolynomial_eq])

private theorem a_rec (β : ℂ) {s : ℕ} (hI : indicialShift β s ≠ 0) :
    ((1 + s) * (1 + s - 1) + fs β 0 * (1 + s) + gs β 0) * a β s =
      -∑ j ∈ Finset.range s, ((1 + j) * fs β (s - j) + gs β (s - j)) * a β j := by
  have h := triangularSolve_spec (fun s j ↦ (1 + (j : ℂ)) * fs β (s - j) + gs β (s - j)) 0 1 hI
  rw [show (1 + s) * (1 + s - 1) + fs β 0 * (1 + s) + gs β 0 = indicialShift β s by
      rw [ordinaryIndicial_eq, indicialShift_def, modularIndicialPolynomial_eq]]
  simp only [Pi.zero_apply, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The Frobenius expression at the root `1`. -/
noncomputable def ordinarySolution (β q : ℂ) : ℂ := q ^ (1 : ℂ) * ∑' s, a β s * q ^ s

theorem ordinarySolution_apply (β q : ℂ) :
    ordinarySolution β q = q ^ (1 : ℂ) * ∑' s, a β s * q ^ s := (rfl)

/-- The logarithmic Frobenius expression `q ^ α₂ * ∑ bₛ qˢ + c * y₁(q) * log q`, with exponent
`α₂`, coefficients `b`, logarithmic coefficient `c`, and `y₁ = ordinarySolution β`. -/
noncomputable def logSolution (β α₂ c : ℂ) (b : ℕ → ℂ) (q : ℂ) : ℂ :=
  q ^ α₂ * (∑' s, b s * q ^ s) + c * (ordinarySolution β q * Complex.log q)

theorem logSolution_apply (β α₂ c : ℂ) (b : ℕ → ℂ) (q : ℂ) :
    logSolution β α₂ c b q =
      q ^ α₂ * (∑' s, b s * q ^ s) + c * (ordinarySolution β q * Complex.log q) := (rfl)

/-- The Frobenius solution at the root `1` converges on the disc of radius `1 / 2` and solves the
Serre equation at the principal lift `invQParam 1 q` of each point of the slit disc, whenever
no shifted root `1 + n`, `n ≥ 1`, is resonant. -/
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
    (fun s hs ↦ a_rec β (hI s hs)) fun q hq _ hq1 ↦
      UpperHalfPlane.cuspFunction_comp_qParam one_pos (ordinarySolution β)
        (slitPlane_ne_zero hq) hq1
  exact ⟨h.1, fun q hq hq2 ↦ h.2.2 q hq hq2 (by linarith)⟩

/-! ### Resonance at `β = N + 1 / 6`

For `β = N + 1 / 6` with `N` a natural number the indicial roots are `α₁ = 1` and `α₂ = 1 - N`,
which differ by `N`. The argument below treats every such `N` at once. -/

/-- For `β = N + 1 / 6` the indicial value at the shifted root `1 + n` is `n (n + N)`, so no
shifted root with `n ≥ 1` is resonant. -/
theorem indicialShift_natCast_add_one_sixth_ne_zero (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    indicialShift (N + 1 / 6) n ≠ 0 := by
  rw [indicialShift_def, modularIndicialPolynomial_eq,
    show (1 + (n : ℂ) - 1) * (1 + n - (7 / 6 - (N + 1 / 6))) = ((n * (n + N) : ℕ) : ℂ) by
      push_cast; ring]
  exact_mod_cast (Nat.mul_pos (by omega) (by omega)).ne'

/-- The resonant coefficients `(b, c)` at the root `1 - N` for `β = N + 1 / 6`, with the
normalization of DLMF (2.7.6): `c = 1` and `b₀ = 0` when `N = 0`, and `b₀ = 1`, `b_N = 0`
otherwise. -/
private theorem exists_log_coeff (N : ℕ) : ∃ (b : ℕ → ℂ) (c : ℂ),
    (N = 0 → c = 1 ∧ b 0 = 0) ∧ (N ≠ 0 → b 0 = 1 ∧ b N = 0) ∧
    (∀ s < N, ((1 - N + s) * (1 - N + s - 1) + fs (N + 1 / 6) 0 * (1 - N + s) +
        gs (N + 1 / 6) 0) * b s =
      -∑ k ∈ Finset.range s, ((1 - N + k) * fs (N + 1 / 6) (s - k) + gs (N + 1 / 6) (s - k)) *
        b k) ∧
    ∀ s : ℕ, ((1 + s) * (1 + s - 1) + fs (N + 1 / 6) 0 * (1 + s) + gs (N + 1 / 6) 0) * b (s + N) =
      -∑ k ∈ Finset.range (s + N),
          ((1 - N + k) * fs (N + 1 / 6) (s + N - k) + gs (N + 1 / 6) (s + N - k)) * b k -
        c * ((2 * (1 + s) - 1) * a (N + 1 / 6) s +
          ∑ k ∈ Finset.range (s + 1), fs (N + 1 / 6) (s - k) * a (N + 1 / 6) k) := by
  obtain ⟨⟨b, c⟩, h, -⟩ :=
    existsUnique_regularSingular_log_coeff (α₁ := 1) (α₂ := 1 - N) (N := N)
      (fs := fs (N + 1 / 6)) (gs := gs (N + 1 / 6)) (a := a (N + 1 / 6))
      (fun α ↦ by rw [ordinaryIndicial_eq]; ring) (by ring) (by rw [a_zero]; exact one_ne_zero)
  exact ⟨b, c, h⟩

/-- Coefficients `(b, c)` solving the recursions of the logarithmic solution at the root `1 - N`
for `β = N + 1 / 6` give a series converging on the disc of radius `1 / 2` and a solution of the
Serre equation at the principal lift of each point of the slit disc of radius `1 / 2`. -/
private theorem log_solution_of_coeff (N : ℕ) {b : ℕ → ℂ} {c : ℂ}
    (hb : ∀ s < N, ((1 - N + s) * (1 - N + s - 1) + fs (N + 1 / 6) 0 * (1 - N + s) +
        gs (N + 1 / 6) 0) * b s =
      -∑ k ∈ Finset.range s, ((1 - N + k) * fs (N + 1 / 6) (s - k) + gs (N + 1 / 6) (s - k)) *
        b k)
    (hb' : ∀ s : ℕ, ((1 + s) * (1 + s - 1) + fs (N + 1 / 6) 0 * (1 + s) + gs (N + 1 / 6) 0) *
        b (s + N) =
      -∑ k ∈ Finset.range (s + N),
          ((1 - N + k) * fs (N + 1 / 6) (s + N - k) + gs (N + 1 / 6) (s + N - k)) * b k -
        c * ((2 * (1 + s) - 1) * a (N + 1 / 6) s +
          ∑ k ∈ Finset.range (s + 1), fs (N + 1 / 6) (s - k) * a (N + 1 / 6) k)) :
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ (N + 1 / 6)) B₀
        (fun τ ↦ logSolution (N + 1 / 6) (1 - N) c b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  have hlog := regularSingular_log_modular_solution 12 1 (1 - N) c N (B₁ := B₁ (N + 1 / 6))
    (B₀ := B₀)
    (F := fun τ ↦ logSolution (N + 1 / 6) (1 - N) c b (Function.Periodic.qParam 1 τ))
    (r := 1 / 2) (fs := fs (N + 1 / 6)) (gs := gs (N + 1 / 6)) (a := a (N + 1 / 6)) (b := b)
    (fun q h0 h ↦ hasSum_fs _ h0 h) (fun q h0 h ↦ hasSum_gs _ h0 h)
    (fun _ ↦ modularIndicialPolynomial_one _) (by ring)
    (fun _ hs ↦ a_rec _ (indicialShift_natCast_add_one_sixth_ne_zero N hs)) hb hb'
    fun q hq _ hq1 ↦ UpperHalfPlane.cuspFunction_comp_qParam one_pos _ (slitPlane_ne_zero hq) hq1
  exact ⟨hlog.1, fun q hq hq2 ↦ hlog.2.2 q hq hq2 (by linarith)⟩

/-- **Logarithmic solutions at every resonance `β = N + 1 / 6`.** There are coefficients `b` and a
logarithmic coefficient `c`, with the normalization of DLMF (2.7.6) (`c = 1` and `b₀ = 0` when
`N = 0`; `b₀ = 1` and `b_N = 0` otherwise), such that `∑ bₛ qˢ` converges on the disc of radius
`1 / 2` and `τ ↦ q^(1 - N) ∑ bₛ qˢ + c q (∑ aₛ qˢ) log q` solves the Serre equation at the
principal lift `invQParam 1 q` of each point of the slit disc of radius `1 / 2`. -/
theorem exists_log_solution_natCast_add_one_sixth (N : ℕ) : ∃ (b : ℕ → ℂ) (c : ℂ),
    (N = 0 → c = 1 ∧ b 0 = 0) ∧ (N ≠ 0 → b 0 = 1 ∧ b N = 0) ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ (N + 1 / 6)) B₀
        (fun τ ↦ logSolution (N + 1 / 6) (1 - N) c b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  obtain ⟨b, c, h₀, h₁, hb, hb'⟩ := exists_log_coeff N
  exact ⟨b, c, h₀, h₁, log_solution_of_coeff N hb hb'⟩

/-! ### The integer difference: `β = 7 / 6` -/

/-- **An actual resonant logarithmic solution at an integer difference.** For `β = 7 / 6`
there are coefficients `b` with `b₀ = 1` and `b₁ = 0`, convergent on the disc of radius `1 / 2`,
such that
`τ ↦ ∑ bₛ qˢ + 4 q (∑ aₛ qˢ) log q` solves the Serre equation at the principal lift `invQParam 1 q`
of each point of the slit disc of radius `1 / 2`. This is the case `N = 1` of
`exists_log_solution_natCast_add_one_sixth`, where the recurrence forces `c = 4`. -/
theorem exists_log_solution_seven_sixths : ∃ b : ℕ → ℂ, b 0 = 1 ∧ b 1 = 0 ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ (7 / 6)) B₀
        (fun τ ↦ logSolution (7 / 6) 0 4 b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  obtain ⟨b, c, -, hnorm, hb, hb'⟩ := exists_log_coeff 1
  obtain ⟨hb0, hb1⟩ := hnorm one_ne_zero
  have hβ : ((1 : ℕ) : ℂ) + 1 / 6 = 7 / 6 := by norm_num
  have hc : c = 4 := by
    have h := hb' 0
    rw [hβ] at h
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add, sub_self, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, fs_zero, gs_zero, a_zero, gs_one,
      mul_one, zero_mul] at h
    linear_combination h + 4 * hb0
  subst hc
  have hsol := log_solution_of_coeff 1 hb hb'
  rw [hβ, Nat.cast_one, sub_self] at hsol
  exact ⟨b, hb0, hb1, hsol⟩

/-! ### The double root: `β = 1 / 6` -/

/-- **An actual logarithmic solution at a double root.** For `β = 1 / 6` there are coefficients
`b` with `b₀ = 0`, convergent on the disc of radius `1 / 2`, such that
`τ ↦ q ∑ bₛ qˢ + q (∑ aₛ qˢ) log q` solves the Serre equation at the principal lift `invQParam 1 q`
of each point of the slit disc of radius `1 / 2`. This is the case `N = 0` of
`exists_log_solution_natCast_add_one_sixth`. -/
theorem exists_log_solution_one_sixth : ∃ b : ℕ → ℂ, b 0 = 0 ∧
    (∀ q : ℂ, ‖q‖ < 1 / 2 → Summable fun s ↦ b s * q ^ s) ∧
    ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < 1 / 2 →
      secondOrderSerreOperator 12 (B₁ (1 / 6)) B₀
        (fun τ ↦ logSolution (1 / 6) 1 1 b (Function.Periodic.qParam 1 τ))
        (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0 := by
  obtain ⟨b, c, hnorm, -, hsum, hsol⟩ := exists_log_solution_natCast_add_one_sixth 0
  obtain ⟨rfl, hb0⟩ := hnorm rfl
  simp only [Nat.cast_zero, zero_add, sub_zero] at hsol
  exact ⟨b, hb0, hsum, hsol⟩

end TauCeti.ModularCovariantDifferentialEquations.ResonantE2
