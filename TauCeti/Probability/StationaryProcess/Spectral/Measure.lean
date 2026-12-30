/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.BochnerTheorem
public import TauCeti.Analysis.PositiveDefinite.Inner
public import TauCeti.MeasureTheory.Function.L2Space.PlaneWave
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.Operations
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# The spectral measure of a stationary family

A family `X : ℝ → E` of vectors in a complex inner product space is *stationary*
(`TauCeti.IsInnerStationary ℂ X`) when `⟪X s, X t⟫` depends only on `t - s`; for centred
square-integrable random variables, with `E = L²`, this is second-order stationarity of a
continuous-time process. Its *autocovariance* is `C(τ) = ⟪X 0, X τ⟫` (`TauCeti.autocov`), so that
`⟪X s, X t⟫ = C(t - s)`, and mean-square continuity is the hypothesis `ContinuousAt X 0`, which
for a stationary family gives continuity everywhere
(`TauCeti.IsInnerStationary.continuous_of_continuousAt_zero`).

The *spectral measure* `TauCeti.spectralMeasure X` is the Bochner measure of the time-reversed
autocovariance `τ ↦ C(-τ) = ⟪X τ, X 0⟫`. For a stationary family continuous at `0` it is the
unique finite measure `μ` on the line of (ordinary) frequencies with
`C(τ) = ∫ exp (2πiτξ) dμ(ξ)`, and its total mass is `‖X 0‖²`. The time reversal places the atom
of the tone `exp (2πiνt) • z` at its frequency `ν` (`TauCeti.spectralMeasure_exp_smul`); the
Bochner measure of `C` itself would place it at `-ν`.

For `E` a Hilbert space the representation gives the *spectral isometry*
(`TauCeti.IsInnerStationary.spectralIsometry`): a linear isometry from `L²(μ)` into `E` sending
the exponential `e_t(ξ) = exp (2πitξ)` to `X t`, whose range is the closed linear span of the
family. The exponentials and the family have the same inner products, `⟪e_s, e_t⟫ = C(t - s)`,
and the exponentials span a dense subspace of `L²(μ)`, so `e_t ↦ X t` extends uniquely to a
linear isometry (`TauCeti.linearIsometryOfInnerEq`). This isometry replaces the orthogonal random
measure `Z` and the stochastic integrals `∫ g dZ` of the classical spectral representation
`X t = ∫ exp (2πitξ) dZ(ξ)`.

## Main definitions

* `TauCeti.autocov X`: the autocovariance `τ ↦ ⟪X 0, X τ⟫`.
* `TauCeti.spectralMeasure X`: the Bochner measure of `τ ↦ autocov X (-τ)`.
* `TauCeti.IsInnerStationary.spectralIsometry`: the spectral isometry `L²(μ) →ₗᵢ[ℂ] E`.

## Main results

* `TauCeti.IsInnerStationary.norm_sub_sq_eq_autocov`: the autocovariance gives the increments,
  `‖X t - X s‖² = 2 (‖X 0‖² - Re C(t - s))`.
* `TauCeti.IsInnerStationary.autocov_zero_eq_zero_iff`: a stationary family is zero exactly when
  its autocovariance vanishes at lag `0`.
* `TauCeti.IsInnerStationary.continuousAt_autocov_zero_iff`: a stationary family is continuous
  at `0` exactly when its autocovariance is.
* `TauCeti.IsInnerStationary.autocov_eq_integral_spectralMeasure`: the spectral measure
  represents the autocovariance, `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)`.
* `TauCeti.IsInnerStationary.charFun_spectralMeasure`: the characteristic function of the
  spectral measure at `2πτ` is `autocov X τ`.
* `MeasureTheory.Measure.eq_spectralMeasure` and
  `TauCeti.IsInnerStationary.autocov_eq_integral_iff_eq_spectralMeasure`: it is the only finite
  measure doing so.
* `TauCeti.map_spectralMeasure_of_autocov_eq_charFun`: the measure representing the autocovariance
  in angular frequency is the image of the spectral measure under `ξ ↦ 2πξ`.
* `TauCeti.IsInnerStationary.spectralMeasure_real_univ`: its total mass is `‖X 0‖²`.
* `TauCeti.spectralMeasure_exp_smul`: the tone `exp (2πiνt) • z` has spectral measure `‖z‖² δ_ν`,
  and `TauCeti.IsInnerStationary.spectralMeasure_eq_smul_dirac_iff`: among the stationary families
  continuous at `0`, only the tones do.
* `MeasureTheory.Measure.spectralMeasure_expLp`: the exponentials in `L²(μ)` have spectral
  measure `μ`, so every finite measure is a spectral measure.
* `TauCeti.IsInnerStationary.spectralIsometry_expLp`,
  `TauCeti.IsInnerStationary.spectralIsometry_of_ae_eq`: the spectral isometry sends `e_t` to
  `X t`.
* `TauCeti.IsInnerStationary.range_spectralIsometry`: its range is the closed linear span of the
  family.
* `TauCeti.IsInnerStationary.eq_spectralIsometry`: it is the only linear isometry with these
  values.
* `TauCeti.IsInnerStationary.norm_spectralIsometry_indicatorConstLp_sq`: the image of the indicator
  of a measurable set `s` has squared norm `μ(s)`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:3, p. 83 (the representation of the autocovariance, in angular frequency) and
  the proof of Theorem 4:6, pp. 91–93 (the spectral isometry).
-/

public section

noncomputable section

open MeasureTheory Complex Real
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The **autocovariance** `τ ↦ ⟪X 0, X τ⟫` of a family `X : ℝ → E`. For a stationary family it
determines every inner product: `⟪X s, X t⟫ = autocov X (t - s)`. -/
def autocov (X : ℝ → E) (τ : ℝ) : ℂ :=
  ⟪X 0, X τ⟫_ℂ

theorem autocov_def (X : ℝ → E) (τ : ℝ) : autocov X τ = ⟪X 0, X τ⟫_ℂ := by
  rw [autocov]

/-- The **spectral measure** of a family `X : ℝ → E`: the Bochner measure of the time-reversed
autocovariance `τ ↦ autocov X (-τ)`. For a stationary family continuous at `0` it is the unique
finite measure `μ` with `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)`
(`TauCeti.IsInnerStationary.autocov_eq_integral_iff_eq_spectralMeasure`). When the
time-reversed autocovariance is not continuous and positive definite it is the zero measure; this
can happen only for a family that is not stationary or not continuous at `0`. -/
def spectralMeasure (X : ℝ → E) : Measure ℝ :=
  bochnerMeasure fun τ => autocov X (-τ)

theorem spectralMeasure_def (X : ℝ → E) :
    spectralMeasure X = bochnerMeasure fun τ => autocov X (-τ) := by
  rw [spectralMeasure]

instance isFiniteMeasure_spectralMeasure (X : ℝ → E) : IsFiniteMeasure (spectralMeasure X) := by
  rw [spectralMeasure_def]
  infer_instance

/-- At lag `0` the autocovariance is the squared norm of the family at time `0`. -/
@[simp]
theorem autocov_zero (X : ℝ → E) : autocov X 0 = (‖X 0‖ : ℂ) ^ 2 := by
  rw [autocov_def, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The autocovariance of a continuous family is continuous. -/
theorem _root_.Continuous.autocov (hX : Continuous X) : Continuous (autocov X) := by
  simp_rw [funext (autocov_def X)]
  fun_prop

/-- For a stationary family every inner product is a value of the autocovariance. -/
theorem IsInnerStationary.inner_eq_autocov (hX : IsInnerStationary ℂ X) (s t : ℝ) :
    ⟪X s, X t⟫_ℂ = autocov X (t - s) := by
  rw [isInnerStationary_iff.1 hX s t, autocov_def]

/-- The squared increments of a stationary family are given by its autocovariance:
`‖X t - X s‖² = 2 (‖X 0‖² - Re C(t - s))`. -/
theorem IsInnerStationary.norm_sub_sq_eq_autocov (hX : IsInnerStationary ℂ X) (s t : ℝ) :
    ‖X t - X s‖ ^ 2 = 2 * (‖X 0‖ ^ 2 - (autocov X (t - s)).re) := by
  rw [norm_sub_rev, @norm_sub_sq ℂ, hX.inner_eq_autocov, hX.norm_apply_eq s, hX.norm_apply_eq t,
    RCLike.re_eq_complex_re]
  ring

/-- Reversing time conjugates the autocovariance of a stationary family. -/
@[simp]
theorem IsInnerStationary.autocov_neg (hX : IsInnerStationary ℂ X) (τ : ℝ) :
    autocov X (-τ) = conj (autocov X τ) := by
  simp only [autocov_def, hX.inner_neg]

/-- **Mean-square continuity in terms of the autocovariance.** A stationary family is continuous at
`0` exactly when its autocovariance is: its norm is constant, so `X τ` converges to `X 0` as soon as
`⟪X 0, X τ⟫` converges to `⟪X 0, X 0⟫`. -/
theorem IsInnerStationary.continuousAt_autocov_zero_iff (hX : IsInnerStationary ℂ X) :
    ContinuousAt (autocov X) 0 ↔ ContinuousAt X 0 := by
  refine ⟨fun h => ?_, fun h => (hX.continuous_of_continuousAt_zero h).autocov.continuousAt⟩
  exact tendsto_of_tendsto_inner_of_norm_eq (𝕜 := ℂ) (.of_forall hX.norm_apply_eq)
    (by simpa only [ContinuousAt, funext (autocov_def X)] using h)

/-- The time-reversed autocovariance of a stationary family is positive definite. -/
theorem IsInnerStationary.isPositiveDefiniteSub_autocov_neg (hX : IsInnerStationary ℂ X) :
    IsPositiveDefiniteSub fun τ => autocov X (-τ) := by
  simp_rw [autocov_def]
  exact hX.isPositiveDefiniteSub.comp_neg

/-- The time-reversed autocovariance of a stationary family continuous at `0` is continuous. -/
theorem IsInnerStationary.continuous_autocov_neg (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) : Continuous fun τ => autocov X (-τ) :=
  (hX.continuous_of_continuousAt_zero hc).autocov.comp continuous_neg

/-- **Uniqueness of the spectral measure.** A finite measure that represents the autocovariance
as `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)` is the spectral measure; no hypothesis on `X` is
needed. -/
theorem _root_.MeasureTheory.Measure.eq_spectralMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hrep : ∀ τ, autocov X τ = ∫ ξ, Complex.exp (2 * π * ξ * τ * I) ∂μ) :
    μ = spectralMeasure X := by
  rw [spectralMeasure_def]
  refine eq_bochnerMeasure μ fun v => ?_
  simp_rw [hrep, ← fourierAtom_neg_real, neg_neg]

/-- **Change to angular frequency.** If a finite measure `σ` represents the autocovariance in
angular frequency, `autocov X t = ∫ exp (itω) dσ(ω)`, then `σ` is the image of the spectral measure
under `ξ ↦ 2πξ`; no hypothesis on `X` is needed. -/
theorem map_spectralMeasure_of_autocov_eq_charFun {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hσ : ∀ t, autocov X t = charFun σ t) : (spectralMeasure X).map (2 * π * ·) = σ := by
  have h : σ.map ((2 * π)⁻¹ * ·) = spectralMeasure X := by
    refine Measure.eq_spectralMeasure _ fun τ => ?_
    have hτ : charFun (σ.map ((2 * π)⁻¹ * ·)) (2 * π * τ) = autocov X τ := by
      rw [charFun_map_mul, inv_mul_cancel_left₀ two_pi_pos.ne', hσ]
    rw [← hτ, charFun_apply_real]
    congr! 3 with ξ
    push_cast
    ring
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_inv_cancel_left₀ two_pi_pos.ne', Measure.map_id']

/-- **The spectral measure represents the autocovariance**: for a stationary family continuous
at `0`, `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)` with `μ` the spectral measure. -/
theorem IsInnerStationary.autocov_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (τ : ℝ) :
    autocov X τ = ∫ ξ, Complex.exp (2 * π * ξ * τ * I) ∂(spectralMeasure X) := by
  simp_rw [← fourierAtom_neg_real, spectralMeasure_def, integral_fourierAtom_bochnerMeasure
    (hX.continuous_autocov_neg hc) hX.isPositiveDefiniteSub_autocov_neg, neg_neg]

/-- The autocovariance at lag `τ` is the characteristic function of the spectral measure at the
angular lag `2πτ`. -/
theorem IsInnerStationary.autocov_eq_charFun_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (τ : ℝ) : autocov X τ = charFun (spectralMeasure X) (2 * π * τ) := by
  rw [hX.autocov_eq_integral_spectralMeasure hc, charFun_apply_real]
  congr! 3 with ξ
  push_cast
  ring

/-- **Characterisation of the spectral measure.** For a stationary family continuous at `0`, a
finite measure `μ` represents the autocovariance as `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)` exactly
when it is the spectral measure. -/
theorem IsInnerStationary.autocov_eq_integral_iff_eq_spectralMeasure
    (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ τ, autocov X τ = ∫ ξ, Complex.exp (2 * π * ξ * τ * I) ∂μ) ↔ μ = spectralMeasure X := by
  refine ⟨μ.eq_spectralMeasure, ?_⟩
  rintro rfl
  exact hX.autocov_eq_integral_spectralMeasure hc

/-- The total mass of the spectral measure is the squared norm `‖X 0‖ ^ 2`. -/
@[simp]
theorem IsInnerStationary.spectralMeasure_real_univ (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) : (spectralMeasure X).real Set.univ = ‖X 0‖ ^ 2 := by
  rw [spectralMeasure_def, bochnerMeasure_real_univ (hX.continuous_autocov_neg hc)
    hX.isPositiveDefiniteSub_autocov_neg, neg_zero, autocov_zero, ← ofReal_pow, ofReal_re]

/-- The total mass of the spectral measure, as an extended nonnegative real. -/
@[simp]
theorem IsInnerStationary.spectralMeasure_univ (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) : spectralMeasure X Set.univ = ENNReal.ofReal (‖X 0‖ ^ 2) := by
  rw [spectralMeasure_def, bochnerMeasure_univ (hX.continuous_autocov_neg hc)
    hX.isPositiveDefiniteSub_autocov_neg, neg_zero, autocov_zero, ← ofReal_pow, ofReal_re]

/-! ### Examples -/

/-- The **tone** `t ↦ exp (2πiνt) • z` is stationary. -/
theorem isInnerStationary_exp_smul (ν : ℝ) (z : E) :
    IsInnerStationary ℂ fun t : ℝ => Complex.exp (2 * π * ν * t * I) • z := by
  refine isInnerStationary_iff.2 fun s t => ?_
  have h := exp_mul_conj_exp_inner (2 * π * ν) t s
  simp only [RCLike.inner_apply', conj_trivial, ofReal_mul, ofReal_sub, ofReal_ofNat] at h
  simp only [inner_smul_left, inner_smul_right, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, map_one, one_mul, ofReal_sub, ← h]
  ring_nf

/-- The spectral measure of the tone `t ↦ exp (2πiνt) • z` is the point mass `‖z‖² δ_ν` at its
frequency `ν`. -/
@[simp]
theorem spectralMeasure_exp_smul (ν : ℝ) (z : E) :
    spectralMeasure (fun t : ℝ => Complex.exp (2 * π * ν * t * I) • z) =
      ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac ν := by
  have h : (fun τ => autocov (fun t : ℝ => Complex.exp (2 * π * ν * t * I) • z) (-τ)) =
      fun τ => ((‖z‖ ^ 2 : ℝ) : ℂ) * fourierAtom τ ν := by
    funext τ
    rw [autocov_def, ← neg_neg τ, fourierAtom_neg_real, neg_neg]
    simp only [inner_smul_left, inner_smul_right, ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, map_one, one_mul, inner_self_eq_norm_sq_to_K, ofReal_pow]
    rw [RCLike.ofReal_eq_complex_ofReal, mul_comm]
  rw [spectralMeasure_def, h, bochnerMeasure_const_mul _ (by positivity),
    bochnerMeasure_fourierAtom]

/-- The exponentials `t ↦ (ξ ↦ exp (2πitξ))` in `L²(μ)` of a finite measure form a stationary
family. -/
theorem _root_.MeasureTheory.Measure.isInnerStationary_expLp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsInnerStationary ℂ fun t : ℝ => μ.expLp (2 * π * t) := by
  refine isInnerStationary_iff.2 fun s t => ?_
  simp only [Measure.inner_expLp_expLp, mul_zero, sub_zero, mul_sub]

/-- Every finite measure is a spectral measure: the family of exponentials
`t ↦ (ξ ↦ exp (2πitξ))` in `L²(μ)` has spectral measure `μ`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.spectralMeasure_expLp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    spectralMeasure (fun t : ℝ => μ.expLp (2 * π * t)) = μ := by
  refine (μ.eq_spectralMeasure fun τ => ?_).symm
  rw [autocov_def, Measure.inner_expLp_two_pi_mul, sub_zero]

/-! ### The spectral isometry -/

/-- The exponentials `ξ ↦ exp (2πitξ)` in `L²` of the spectral measure have the inner products
of the family: `⟪e_s, e_t⟫ = ⟪X s, X t⟫`. -/
theorem IsInnerStationary.inner_expLp_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (s t : ℝ) :
    ⟪(spectralMeasure X).expLp (2 * π * s), (spectralMeasure X).expLp (2 * π * t)⟫_ℂ =
      ⟪X s, X t⟫_ℂ := by
  rw [Measure.inner_expLp_two_pi_mul, hX.inner_eq_autocov,
    hX.autocov_eq_integral_spectralMeasure hc]

/-- The characteristic function of the spectral measure of a stationary family continuous at `0` is
the autocovariance, in angular units: its value at `2πτ` is `autocov X τ`. -/
theorem IsInnerStationary.charFun_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (τ : ℝ) :
    charFun (spectralMeasure X) (2 * π * τ) = autocov X τ := by
  rw [autocov_def]
  simpa only [Measure.inner_expLp_expLp, mul_zero, sub_zero] using
    hX.inner_expLp_spectralMeasure hc 0 τ

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- A stationary family with values in a normed space is the zero family if and only if its
autocovariance vanishes at lag `0`. It is a `simp↓` lemma so that it applies before
`TauCeti.autocov_zero` rewrites the left side. -/
@[simp↓]
theorem IsInnerStationary.autocov_zero_eq_zero_iff (hX : IsInnerStationary ℂ X) :
    autocov X 0 = 0 ↔ X = 0 := by
  rw [autocov_def, inner_self_eq_zero]
  refine ⟨fun h ↦ funext fun t ↦ norm_eq_zero.1 ?_, fun h ↦ congrFun h 0⟩
  rw [hX.norm_apply_eq, h, norm_zero]

/-- **Only tones have a point mass as spectral measure.** A stationary family continuous at `0` has
the spectral measure `‖X 0‖² δ_ν` exactly when it is the tone `X t = exp (2πiνt) • X 0`. -/
theorem IsInnerStationary.spectralMeasure_eq_smul_dirac_iff (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (ν : ℝ) :
    spectralMeasure X = ENNReal.ofReal (‖X 0‖ ^ 2) • Measure.dirac ν ↔
      ∀ t : ℝ, X t = Complex.exp (2 * π * ν * t * I) • X 0 := by
  refine ⟨fun h t => ?_, fun h =>
    (congrArg spectralMeasure (funext h)).trans (spectralMeasure_exp_smul ν (X 0))⟩
  have hinner : ⟪X 0, X t⟫_ℂ = ‖X 0‖ ^ 2 * Complex.exp (2 * π * ν * t * I) := by
    rw [← autocov_def, hX.autocov_eq_integral_spectralMeasure hc, h, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (by positivity), real_smul, ofReal_pow]
  have hnorm : ‖Complex.exp (2 * π * ν * t * I)‖ = 1 := by
    simpa using norm_exp_ofReal_mul_I (2 * π * ν * t)
  -- `exp (2πiνt) • X 0` and `X t` have the same norm, and their inner product is its square.
  refine (eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) ?_ ?_).symm
  · rw [norm_smul, hnorm, one_mul, hX.norm_apply_eq t]
  · rw [inner_smul_left, hinner, hX.norm_apply_eq t, mul_left_comm, conj_mul', hnorm]
    simp [← ofReal_pow]

end Normed

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : ℝ → E}

/-- The **spectral isometry** of a stationary family `X` continuous at `0`, for `E` complete: the
linear isometry from `L²` of the spectral measure into `E` sending the exponential
`ξ ↦ exp (2πitξ)` to `X t` for every `t`
(`TauCeti.IsInnerStationary.spectralIsometry_expLp`). Its range is the closed linear span of the
family (`TauCeti.IsInnerStationary.range_spectralIsometry`), and it is the only linear isometry
with these values (`TauCeti.IsInnerStationary.eq_spectralIsometry`). -/
def IsInnerStationary.spectralIsometry (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Lp ℂ 2 (spectralMeasure X) →ₗᵢ[ℂ] E :=
  linearIsometryOfInnerEq (Measure.span_expLp_two_pi_mul_closure_eq_top (spectralMeasure X))
    (hX.inner_expLp_spectralMeasure hc)

/-- The spectral isometry sends the exponential `ξ ↦ exp (2πitξ)` to `X t`. -/
@[simp]
theorem IsInnerStationary.spectralIsometry_expLp (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (t : ℝ) :
    hX.spectralIsometry hc ((spectralMeasure X).expLp (2 * π * t)) = X t := by
  rw [spectralIsometry]
  exact linearIsometryOfInnerEq_apply _ (hX.inner_expLp_spectralMeasure hc) t

/-- The spectral isometry sends every class almost everywhere equal to the exponential
`ξ ↦ exp (2πitξ)` to `X t`. -/
theorem IsInnerStationary.spectralIsometry_of_ae_eq (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {t : ℝ} {f : Lp ℂ 2 (spectralMeasure X)}
    (hf : f =ᵐ[spectralMeasure X] fun ξ => Complex.exp (2 * π * ξ * t * I)) :
    hX.spectralIsometry hc f = X t := by
  rw [← hX.spectralIsometry_expLp hc t]
  congr 1
  refine Lp.ext (hf.trans ?_)
  filter_upwards [(spectralMeasure X).coeFn_expLp (2 * π * t)] with ξ hξ
  rw [hξ]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- The spectral isometry is the only linear isometry from `L²` of the spectral measure into `E`
sending each exponential `ξ ↦ exp (2πitξ)` to `X t`. -/
theorem IsInnerStationary.eq_spectralIsometry (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {L : Lp ℂ 2 (spectralMeasure X) →ₗᵢ[ℂ] E}
    (hL : ∀ t, L ((spectralMeasure X).expLp (2 * π * t)) = X t) :
    L = hX.spectralIsometry hc := by
  rw [spectralIsometry]
  exact eq_linearIsometryOfInnerEq _ _ hL

/-- The range of the spectral isometry is the closed linear span of the family. -/
theorem IsInnerStationary.range_spectralIsometry (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) :
    LinearMap.range (hX.spectralIsometry hc).toLinearMap =
      (Submodule.span ℂ (Set.range X)).topologicalClosure := by
  have hUe : hX.spectralIsometry hc ∘ (fun t : ℝ => (spectralMeasure X).expLp (2 * π * t)) = X :=
    funext (hX.spectralIsometry_expLp hc)
  rw [(hX.spectralIsometry hc).range_eq_topologicalClosure_span_comp
    (Measure.span_expLp_two_pi_mul_closure_eq_top (spectralMeasure X)), hUe]

/-- The image under the spectral isometry of the indicator of a measurable set `s` has squared norm
the spectral mass of `s`. In the classical notation it is the value `Z(s)` of the orthogonal random
measure, and this is `‖Z(s)‖² = μ(s)`. -/
theorem IsInnerStationary.norm_spectralIsometry_indicatorConstLp_sq (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {s : Set ℝ} (hs : MeasurableSet s) :
    ‖hX.spectralIsometry hc (indicatorConstLp 2 hs (measure_ne_top _ _) 1)‖ ^ 2 =
      (spectralMeasure X).real s := by
  rw [LinearIsometry.norm_map, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
    norm_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

end Isometry

end TauCeti
