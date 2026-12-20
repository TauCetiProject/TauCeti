/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.BochnerTheorem
public import TauCeti.Analysis.PositiveDefinite.Inner
public import TauCeti.MeasureTheory.Function.L2Space.PlaneWave
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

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

For `E` complete the representation gives the *spectral isometry*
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

* `TauCeti.IsInnerStationary.autocov_eq_integral_spectralMeasure`: the spectral measure
  represents the autocovariance, `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)`.
* `TauCeti.eq_spectralMeasure` and
  `TauCeti.IsInnerStationary.autocov_eq_integral_iff_eq_spectralMeasure`: it is the only finite
  measure doing so.
* `TauCeti.IsInnerStationary.spectralMeasure_real_univ`: its total mass is `‖X 0‖²`.
* `TauCeti.spectralMeasure_exp_smul`: the tone `exp (2πiνt) • z` has spectral measure `‖z‖² δ_ν`.
* `TauCeti.spectralMeasure_expLp`: the exponentials in `L²(μ)` have spectral measure `μ`, so every
  finite measure is a spectral measure.
* `TauCeti.IsInnerStationary.spectralIsometry_expLp`,
  `TauCeti.IsInnerStationary.spectralIsometry_of_ae_eq`: the spectral isometry sends `e_t` to
  `X t`.
* `TauCeti.IsInnerStationary.range_spectralIsometry`: its range is the closed linear span of the
  family.
* `TauCeti.IsInnerStationary.eq_spectralIsometry`: it is the only linear isometry with these
  values.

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The **autocovariance** `τ ↦ ⟪X 0, X τ⟫` of a family `X : ℝ → E`. For a stationary family it
determines every inner product: `⟪X s, X t⟫ = autocov X (t - s)`. -/
def autocov (X : ℝ → E) (τ : ℝ) : ℂ :=
  ⟪X 0, X τ⟫_ℂ

theorem autocov_def (X : ℝ → E) (τ : ℝ) : autocov X τ = ⟪X 0, X τ⟫_ℂ := by
  rw [autocov]

/-- The **spectral measure** of a family `X : ℝ → E`: the Bochner measure of the time-reversed
autocovariance `τ ↦ autocov X (-τ)`. For a stationary family continuous at `0` it is the unique
finite measure `μ` with `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)`
(`TauCeti.IsInnerStationary.autocov_eq_integral_iff_eq_spectralMeasure`); otherwise it is the
zero measure. -/
def spectralMeasure (X : ℝ → E) : Measure ℝ :=
  bochnerMeasure fun τ => autocov X (-τ)

theorem spectralMeasure_def (X : ℝ → E) :
    spectralMeasure X = bochnerMeasure fun τ => autocov X (-τ) := by
  rw [spectralMeasure]

instance isFiniteMeasure_spectralMeasure (X : ℝ → E) : IsFiniteMeasure (spectralMeasure X) := by
  rw [spectralMeasure_def]
  infer_instance

/-- At lag `0` the autocovariance is the squared norm of the family at time `0`. -/
theorem autocov_zero (X : ℝ → E) : autocov X 0 = (‖X 0‖ : ℂ) ^ 2 := by
  rw [autocov_def, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The autocovariance of a continuous family is continuous. -/
theorem continuous_autocov (hX : Continuous X) : Continuous (autocov X) := by
  simp_rw [funext (autocov_def X)]
  fun_prop

/-- For a stationary family every inner product is a value of the autocovariance. -/
theorem IsInnerStationary.inner_eq_autocov (hX : IsInnerStationary ℂ X) (s t : ℝ) :
    ⟪X s, X t⟫_ℂ = autocov X (t - s) := by
  rw [isInnerStationary_iff.1 hX s t, autocov_def]

/-- Reversing time conjugates the autocovariance of a stationary family. -/
theorem IsInnerStationary.autocov_neg (hX : IsInnerStationary ℂ X) (τ : ℝ) :
    autocov X (-τ) = conj (autocov X τ) := by
  simp only [autocov_def, hX.inner_neg]

/-- The time-reversed autocovariance of a stationary family is positive definite. -/
theorem IsInnerStationary.isPositiveDefiniteSub_autocov_neg (hX : IsInnerStationary ℂ X) :
    IsPositiveDefiniteSub fun τ => autocov X (-τ) := by
  simp_rw [autocov_def]
  exact hX.isPositiveDefiniteSub.comp_neg

/-- The Fourier atom at a reversed time is the positive-frequency exponential. -/
private theorem fourierAtom_neg_real (τ ξ : ℝ) :
    fourierAtom (-τ) ξ = Complex.exp (2 * π * ξ * τ * I) := by
  rw [fourierAtom_neg_eq_fourierChar, Real.fourierChar_apply]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_ofNat]
  ring

/-- **Uniqueness of the spectral measure.** A finite measure that represents the autocovariance
as `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)` is the spectral measure; no hypothesis on `X` is
needed. -/
theorem eq_spectralMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hrep : ∀ τ, autocov X τ = ∫ ξ, Complex.exp (2 * π * ξ * τ * I) ∂μ) :
    μ = spectralMeasure X := by
  rw [spectralMeasure_def]
  refine eq_bochnerMeasure μ fun v => ?_
  simp_rw [hrep, ← fourierAtom_neg_real, neg_neg]

/-- **The spectral measure represents the autocovariance**: for a stationary family continuous
at `0`, `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)` with `μ` the spectral measure. -/
theorem IsInnerStationary.autocov_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (τ : ℝ) :
    autocov X τ = ∫ ξ, Complex.exp (2 * π * ξ * τ * I) ∂(spectralMeasure X) := by
  have hcont : Continuous fun τ => autocov X (-τ) :=
    (continuous_autocov (hX.continuous_of_continuousAt_zero hc)).comp continuous_neg
  simp_rw [← fourierAtom_neg_real, spectralMeasure_def,
    integral_fourierAtom_bochnerMeasure hcont hX.isPositiveDefiniteSub_autocov_neg, neg_neg]

/-- **Characterisation of the spectral measure.** For a stationary family continuous at `0`, a
finite measure `μ` represents the autocovariance as `autocov X τ = ∫ exp (2πiτξ) dμ(ξ)` exactly
when it is the spectral measure. -/
theorem IsInnerStationary.autocov_eq_integral_iff_eq_spectralMeasure
    (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ τ, autocov X τ = ∫ ξ, Complex.exp (2 * π * ξ * τ * I) ∂μ) ↔ μ = spectralMeasure X := by
  refine ⟨eq_spectralMeasure μ, ?_⟩
  rintro rfl
  exact hX.autocov_eq_integral_spectralMeasure hc

/-- The total mass of the spectral measure is the squared norm `‖X 0‖ ^ 2`. -/
theorem IsInnerStationary.spectralMeasure_real_univ (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) : (spectralMeasure X).real Set.univ = ‖X 0‖ ^ 2 := by
  have h := hX.autocov_eq_integral_spectralMeasure hc 0
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, integral_const, autocov_zero,
    Complex.real_smul, mul_one] at h
  exact_mod_cast h.symm

/-- The total mass of the spectral measure, as an extended nonnegative real. -/
theorem IsInnerStationary.spectralMeasure_univ (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) : spectralMeasure X Set.univ = ENNReal.ofReal (‖X 0‖ ^ 2) := by
  rw [← hX.spectralMeasure_real_univ hc, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### Examples -/

/-- The **tone** `t ↦ exp (2πiνt) • z` is stationary, with autocovariance
`τ ↦ ‖z‖² exp (2πiντ)`. -/
theorem isInnerStationary_exp_smul (ν : ℝ) (z : E) :
    IsInnerStationary ℂ fun t : ℝ => Complex.exp (2 * π * ν * t * I) • z := by
  refine isInnerStationary_iff.2 fun s t => ?_
  simp only [inner_smul_left, inner_smul_right, ← Complex.exp_conj, map_mul, conj_ofReal,
    conj_I, map_ofNat, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, map_one, mul_one,
    ofReal_sub, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The spectral measure of the tone `t ↦ exp (2πiνt) • z` is the point mass `‖z‖² δ_ν` at its
frequency `ν`. -/
theorem spectralMeasure_exp_smul (ν : ℝ) (z : E) :
    spectralMeasure (fun t : ℝ => Complex.exp (2 * π * ν * t * I) • z) =
      ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac ν := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac ν) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine (eq_spectralMeasure _ fun τ => ?_).symm
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), autocov_def]
  simp only [inner_smul_left, inner_smul_right, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, map_one, one_mul, Complex.real_smul]
  rw [inner_self_eq_norm_sq_to_K, mul_comm]
  norm_cast

/-- The exponentials `t ↦ (ξ ↦ exp (2πitξ))` in `L²(μ)` of a finite measure form a stationary
family. -/
theorem isInnerStationary_expLp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsInnerStationary ℂ fun t : ℝ => μ.expLp (2 * π * t) := by
  refine isInnerStationary_iff.2 fun s t => ?_
  simp only [Measure.inner_expLp_expLp, mul_zero, sub_zero, mul_sub]

/-- Every finite measure is a spectral measure: the family of exponentials
`t ↦ (ξ ↦ exp (2πitξ))` in `L²(μ)` has spectral measure `μ`. -/
theorem spectralMeasure_expLp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    spectralMeasure (fun t : ℝ => μ.expLp (2 * π * t)) = μ := by
  refine (eq_spectralMeasure _ fun τ => ?_).symm
  rw [autocov_def, Measure.inner_expLp_expLp, charFun_apply_real]
  congr 1
  funext ξ
  push_cast
  ring_nf

/-! ### The spectral isometry -/

/-- The exponentials `ξ ↦ exp (2πitξ)` in `L²` of the spectral measure have the inner products
of the family: `⟪e_s, e_t⟫ = ⟪X s, X t⟫`. -/
theorem IsInnerStationary.inner_expLp_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (s t : ℝ) :
    ⟪(spectralMeasure X).expLp (2 * π * s), (spectralMeasure X).expLp (2 * π * t)⟫_ℂ =
      ⟪X s, X t⟫_ℂ := by
  rw [Measure.inner_expLp_expLp, charFun_apply_real, hX.inner_eq_autocov,
    hX.autocov_eq_integral_spectralMeasure hc]
  congr 1
  funext ξ
  push_cast
  ring_nf

/-- The exponentials `ξ ↦ exp (2πitξ)` span a dense subspace of `L²` of any finite measure on
the line. -/
private theorem span_expLp_two_pi_mul_closure_eq_top (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (Submodule.span ℂ (Set.range fun t : ℝ => μ.expLp (2 * π * t))).topologicalClosure = ⊤ := by
  have hsurj : Function.Surjective fun t : ℝ => 2 * π * t := mul_left_surjective₀ (by positivity)
  rw [show (fun t : ℝ => μ.expLp (2 * π * t)) = μ.expLp ∘ fun t : ℝ => 2 * π * t from rfl,
    hsurj.range_comp]
  exact Measure.span_expLp_closure_eq_top μ

variable [CompleteSpace E]

/-- The **spectral isometry** of a stationary family `X` continuous at `0`, for `E` complete: the
linear isometry from `L²` of the spectral measure into `E` sending the exponential
`ξ ↦ exp (2πitξ)` to `X t` for every `t`
(`TauCeti.IsInnerStationary.spectralIsometry_expLp`). Its range is the closed linear span of the
family (`TauCeti.IsInnerStationary.range_spectralIsometry`), and it is the only linear isometry
with these values (`TauCeti.IsInnerStationary.eq_spectralIsometry`). -/
def IsInnerStationary.spectralIsometry (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Lp ℂ 2 (spectralMeasure X) →ₗᵢ[ℂ] E :=
  linearIsometryOfInnerEq (span_expLp_two_pi_mul_closure_eq_top (spectralMeasure X))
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
  set U := hX.spectralIsometry hc
  set e : ℝ → Lp ℂ 2 (spectralMeasure X) := fun t => (spectralMeasure X).expLp (2 * π * t)
  have hUe : U ∘ e = X := funext (hX.spectralIsometry_expLp hc)
  refine le_antisymm ?_ ?_
  · -- `U` maps the closure of the span of the exponentials, which is everything, into the
    -- closure of the image of that span, which is the span of the family.
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ closure (Submodule.span ℂ (Set.range e) : Set _) := by
      rw [← Submodule.topologicalClosure_coe, span_expLp_two_pi_mul_closure_eq_top]
      trivial
    have hrange : Set.range X = U '' Set.range e := by rw [← Set.range_comp, hUe]
    have hmap : U '' (Submodule.span ℂ (Set.range e) : Set _) ⊆ Submodule.span ℂ (Set.range X) := by
      rintro _ ⟨g, hg, rfl⟩
      rw [hrange, ← LinearIsometry.coe_toLinearMap, ← Submodule.map_span]
      exact ⟨g, hg, rfl⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact closure_mono hmap (image_closure_subset_closure_image U.continuous ⟨f, hf, rfl⟩)
  · -- The range of an isometry from a complete space is closed and contains every `X t`.
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨e t, hX.spectralIsometry_expLp hc t⟩
    · rw [LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
      exact U.isometry.isClosedEmbedding.isClosed_range

end TauCeti
