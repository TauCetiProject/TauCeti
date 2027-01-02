/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CondVar

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2

/-!
# Conditional variance: total variance and best prediction

For σ-algebras `m₁ ≤ m₂ ≤ m₀` and a square-integrable real random variable `X`, the conditional
variance of `X` given the coarser information `m₁` splits into the expected residual variance
given the finer information `m₂` and the variance of the finer conditional mean:

`Var[X | m₁] = E[Var[X | m₂] | m₁] + Var[E[X | m₂] | m₁]` almost everywhere.

For this identity `X` is assumed square integrable, but the measure need not be finite. Two junk
cases of Mathlib's conditional expectation then occur, and the identity holds in both. If the
trim of the measure to the coarser σ-algebra is not σ-finite, every conditional expectation
given it is `0`, so all three terms vanish. If `X` is square integrable but not integrable (on an
infinite measure), the conditional mean `E[X | m]` is `0`, while the conditional second moment
`E[X² | m]` of the integrable `X²` need not vanish. On a probability space,
the specialization `m₁ = ⊥` corresponds to Mathlib's scalar law of total variance
`integral_condVar_add_variance_condExp`.

On a finite measure, the expected conditional variance is also the least mean squared error of an
`m`-measurable predictor of `X`, and it is attained only by the conditional mean.

## Main statements

* `ProbabilityTheory.condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq`: the conditional variance is
  the conditional expectation of `(X - Y) ^ 2` whenever `Y` is a.e. the conditional mean.
* `ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp'`: `Var[X | m] = E[X² | m] - E[X | m]²`
  almost everywhere, for a square-integrable `X` and an arbitrary measure.
* `ProbabilityTheory.condVar_ae_eq_condExp_condVar_add_condVar_condExp`: the conditional law of
  total variance for nested σ-algebras and a square-integrable `X`.
* `ProbabilityTheory.variance_condExp_le`: on a probability space, conditioning does not increase
  variance.
* `ProbabilityTheory.integral_sq_sub_eq_integral_condVar_add`: for a finite measure, the mean
  squared error of a square-integrable `m`-measurable predictor `t` of `X` is
  `E Var[X | m] + E(E[X | m] - t)²`, and it is least exactly when `t = E[X | m]` almost everywhere.
* `ProbabilityTheory.integral_condVar`: the expected conditional variance of `X` is
  `E(X - E[X | m])²`.
* `ProbabilityTheory.integral_sq_sub_eq_integral_sq_condExp_sub_add`: for a finite measure, the
  mean square difference `E(X - Y)²` of two square-integrable variables is that of their
  conditional means, plus the two expected conditional variances, minus twice the expected product
  of the residuals `X - E[X | m]` and `Y - E[Y | m]`.
* `TauCeti.half_integral_sq_sub_of_condExp`: the half mean square difference of two conditionally
  uncorrelated observations.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley, 2019,
  equations (10.9)–(10.10), p. 233 (the specialization to observed and complete data).
* P. J. Diggle and P. J. Ribeiro, *Model-based Geostatistics*, Springer, 2007, Theorem 6.1, p. 135
  (the best predictor).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {X : Ω → ℝ}

/-- If the conditional mean of `X` is almost everywhere equal to `Y`, then the conditional variance
of `X` is the conditional expectation of the squared deviation `(X - Y) ^ 2`, almost everywhere. -/
theorem condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq {Y : Ω → ℝ} (h : μ[X | m] =ᵐ[μ] Y) :
    Var[X; μ | m] =ᵐ[μ] μ[(X - Y) ^ 2 | m] := by
  -- `condVar` is by definition `μ[(X - μ[X | m]) ^ 2 | m]`.
  rw [condVar]
  exact condExp_congr_ae (h.mono fun ω hω ↦ by simp only [Pi.pow_apply, Pi.sub_apply, hω])

/-- The conditional variance of a square-integrable `X` is the conditional second moment minus the
square of the conditional mean, `μ`-almost everywhere, for an arbitrary measure `μ`. This is
Mathlib's `condVar_ae_eq_condExp_sq_sub_sq_condExp` without its finiteness assumption on `μ`. -/
theorem condVar_ae_eq_condExp_sq_sub_sq_condExp' (hm : m ≤ m₀) (hX : MemLp X 2 μ) :
    Var[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 := by
  by_cases hσ : SigmaFinite (μ.trim hm); swap
  · simp [condVar_of_not_sigmaFinite hσ, condExp_of_not_sigmaFinite hm hσ]
  by_cases hXi : Integrable X μ; swap
  -- Then `μ[X | m] = 0`, so both sides are `μ[X ^ 2 | m]`.
  · filter_upwards [condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq (m := m)
      (Y := 0) (condExp_of_not_integrable hXi).eventuallyEq] with ω hω
    simp [hω, condExp_of_not_integrable hXi]
  -- On each finite-measure spanning set of `μ.trim hm`, apply Mathlib's finite-measure identity.
  have hsq : Integrable ((X - μ[X | m]) ^ 2) μ := (hX.sub (hX.condExp one_le_two)).integrable_sq
  refine (isCountablySpanning_spanningSets (μ.trim hm)).null_of_forall_restrict_null ?_ ?_ <;>
    rintro - ⟨n, rfl⟩
  · exact hm _ (measurableSet_spanningSets (μ.trim hm) n)
  have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) := inferInstance
  set s := spanningSets (μ.trim hm) n
  have hs : MeasurableSet[m] s := measurableSet_spanningSets _ n
  have hmean := condExp_restrict_ae_eq_restrict hm hs hXi
  have hvar : Var[X; μ.restrict s | m] =ᵐ[μ.restrict s] Var[X; μ | m] :=
    (condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq hmean).trans
      (condExp_restrict_ae_eq_restrict hm hs hsq)
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hm (hX.restrict s), hmean, hvar,
    condExp_restrict_ae_eq_restrict (f := X ^ 2) hm hs hX.integrable_sq] with ω h₁ h₂ h₃ h₄
  rw [Pi.sub_apply, Pi.pow_apply] at h₁ ⊢
  rw [← h₃, h₁, h₂, h₄]

/-- **Conditional law of total variance**: for nested σ-algebras `m₁ ≤ m₂ ≤ m₀` and a
square-integrable `X`, `μ`-almost everywhere, the conditional variance given `m₁` is the
conditional expectation given `m₁` of the conditional variance given `m₂`, plus the conditional
variance given `m₁` of the conditional expectation given `m₂`. The measure `μ` is arbitrary.

With `m₂` the complete-data and `m₁` the observed-data σ-algebra of a missing-data model, this is
the variance decomposition of Little and Rubin, *Statistical Analysis with Missing Data*, 3rd ed.,
equations (10.9)–(10.10), p. 233. -/
theorem condVar_ae_eq_condExp_condVar_add_condVar_condExp
    (h₁₂ : m₁ ≤ m₂) (h₂₀ : m₂ ≤ m₀) (hX : MemLp X 2 μ) :
    Var[X; μ | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁] := by
  have h₁₀ := h₁₂.trans h₂₀
  by_cases hσ : SigmaFinite (μ.trim h₁₀); swap
  · simp [condVar_of_not_sigmaFinite hσ, condExp_of_not_sigmaFinite h₁₀ hσ]
  have : SigmaFinite (μ.trim h₂₀) := sigmaFiniteTrim_mono h₂₀ h₁₂
  have hY : MemLp μ[X | m₂] 2 μ := hX.condExp one_le_two
  have hYsq : Integrable (μ[X | m₂] ^ 2) μ := hY.integrable_sq
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp' h₁₀ hX,
    condVar_ae_eq_condExp_sq_sub_sq_condExp' h₁₀ hY,
    condExp_congr_ae (m := m₁) (condVar_ae_eq_condExp_sq_sub_sq_condExp' h₂₀ hX),
    condExp_sub (m := m₁) (integrable_condExp (f := X ^ 2)) hYsq,
    condExp_condExp_of_le (f := X ^ 2) h₁₂ h₂₀, condExp_condExp_of_le (f := X) h₁₂ h₂₀]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- Conditioning does not increase variance: on a probability space, the variance of the
conditional expectation of a square-integrable `X` is at most the variance of `X`. -/
theorem variance_condExp_le [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    Var[μ[X | m]; μ] ≤ Var[X; μ] := by
  by_cases hm : m ≤ m₀; swap
  · simp [condExp_of_not_le hm, variance_nonneg]
  have htotal := integral_condVar_add_variance_condExp hm hX
  have hcondVar : 0 ≤ μ[Var[X; μ | m]] :=
    integral_nonneg_of_ae (condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _))
  linarith

/-- The expected conditional variance of `X` is the mean squared error `E(X - E[X | m])²` of the
conditional mean, for a measure that is σ-finite on `m`. If `X - E[X | m]` is not square integrable,
both integrals are `0` by convention. -/
theorem integral_condVar (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] :
    ∫ ω, Var[X; μ | m] ω ∂μ = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ := by
  simp only [condVar, integral_condExp hm, Pi.pow_apply, Pi.sub_apply]

/-- **The conditional mean is the best predictor.** Let `μ` be a finite measure, `X` square
integrable and `t` square integrable and a.e. `m`-measurable. Then
`E(X - t)² = E Var[X | m] + E(E[X | m] - t)²`, and `t` has the least mean squared error among all
square integrable `m`-measurable predictors of `X` if and only if `t = E[X | m]` almost
everywhere. -/
theorem integral_sq_sub_eq_integral_condVar_add [IsFiniteMeasure μ] (hm : m ≤ m₀) {t : Ω → ℝ}
    (hX : MemLp X 2 μ) (ht : AEStronglyMeasurable[m] t μ) (ht₂ : MemLp t 2 μ) :
    ∫ ω, (X ω - t ω) ^ 2 ∂μ =
        ∫ ω, Var[X; μ | m] ω ∂μ + ∫ ω, (μ[X | m] ω - t ω) ^ 2 ∂μ ∧
      ((∀ s : Ω → ℝ, StronglyMeasurable[m] s → MemLp s 2 μ →
        ∫ ω, (X ω - t ω) ^ 2 ∂μ ≤ ∫ ω, (X ω - s ω) ^ 2 ∂μ) ↔ t =ᵐ[μ] μ[X | m]) := by
  have hcomm (u v : Ω → ℝ) : ∫ ω, (u ω - v ω) ^ 2 ∂μ = ∫ ω, ‖v ω - u ω‖ ^ 2 ∂μ := by
    simp only [norm_sub_rev (v _), Real.norm_eq_abs, sq_abs]
  simp only [integral_condVar hm, hcomm]
  exact ⟨(TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp hm ht ht₂ hX).trans
      (add_comm _ _),
    TauCeti.MeasureTheory.forall_integral_norm_sub_sq_le_iff_ae_eq_condExp hm ht ht₂ hX⟩

/-- **Mean square difference through conditional moments.** For a finite measure and
square-integrable `X` and `Y`,
`E(X - Y)² = E(E[X | m] - E[Y | m])² + (E Var[X | m] + E Var[Y | m])
  - 2 E(X - E[X | m])(Y - E[Y | m])`. -/
theorem integral_sq_sub_eq_integral_sq_condExp_sub_add [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂μ =
      ∫ ω, (μ[X | m] ω - μ[Y | m] ω) ^ 2 ∂μ +
        (∫ ω, Var[X; μ | m] ω ∂μ + ∫ ω, Var[Y; μ | m] ω ∂μ) -
        2 * ∫ ω, (X ω - μ[X | m] ω) * (Y ω - μ[Y | m] ω) ∂μ := by
  have hsub : μ[X - Y | m] =ᵐ[μ] μ[X | m] - μ[Y | m] :=
    condExp_sub (hX.integrable one_le_two) (hY.integrable one_le_two) m
  have hRX : MemLp (fun ω ↦ X ω - μ[X | m] ω) 2 μ := hX.sub (hX.condExp one_le_two)
  have hRY : MemLp (fun ω ↦ Y ω - μ[Y | m] ω) 2 μ := hY.sub (hY.condExp one_le_two)
  have hsq : Integrable (fun ω ↦ (X ω - μ[X | m] ω) ^ 2 + (Y ω - μ[Y | m] ω) ^ 2) μ :=
    hRX.integrable_sq.add hRY.integrable_sq
  have hRXY : Integrable (fun ω ↦ 2 * ((X ω - μ[X | m] ω) * (Y ω - μ[Y | m] ω))) μ :=
    (hRX.integrable_mul hRY).const_mul 2
  -- Predict `X - Y` by `0`, and expand the square of its residual.
  have h0 := (integral_sq_sub_eq_integral_condVar_add hm (hX.sub hY)
    aestronglyMeasurable_const (memLp_const (0 : ℝ))).1
  have hres : ∫ ω, ((X - Y) ω - μ[X - Y | m] ω) ^ 2 ∂μ =
      ∫ ω, ((X ω - μ[X | m] ω) ^ 2 + (Y ω - μ[Y | m] ω) ^ 2 -
        2 * ((X ω - μ[X | m] ω) * (Y ω - μ[Y | m] ω))) ∂μ :=
    integral_congr_ae (hsub.mono fun ω hω ↦ by simp only [hω, Pi.sub_apply]; ring)
  have hmean : ∫ ω, μ[X - Y | m] ω ^ 2 ∂μ = ∫ ω, (μ[X | m] ω - μ[Y | m] ω) ^ 2 ∂μ :=
    integral_congr_ae (hsub.mono fun ω hω ↦ by simp only [hω, Pi.sub_apply])
  rw [integral_condVar hm, hres, integral_sub hsq hRXY,
    integral_add hRX.integrable_sq hRY.integrable_sq, integral_const_mul] at h0
  simp only [sub_zero, hmean, Pi.sub_apply] at h0
  rw [integral_condVar hm, integral_condVar hm, h0]
  ring

end ProbabilityTheory

open ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {X Y : Ω → ℝ}

/-- **Variogram of a conditionally specified model.** If, given a sub-σ-algebra `m`, the
square-integrable observations `X` and `Y` have conditional means `μ` and `ν` and conditional
variances `V` and `W`, and are conditionally uncorrelated, then
`½ E(X - Y)² = ½ E(μ - ν)² + ½ (E V + E W)`. -/
theorem half_integral_sq_sub_of_condExp [IsFiniteMeasure P] (hm : m ≤ m₀) {μ ν V W : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXmean : P[X | m] =ᵐ[P] μ) (hYmean : P[Y | m] =ᵐ[P] ν)
    (hXvar : P[fun ω ↦ (X ω - μ ω) ^ 2 | m] =ᵐ[P] V)
    (hYvar : P[fun ω ↦ (Y ω - ν ω) ^ 2 | m] =ᵐ[P] W)
    (hcorr : P[fun ω ↦ (X ω - μ ω) * (Y ω - ν ω) | m] =ᵐ[P] 0) :
    (1 / 2) * ∫ ω, (X ω - Y ω) ^ 2 ∂P =
      (1 / 2) * ∫ ω, (μ ω - ν ω) ^ 2 ∂P + (1 / 2) * (∫ ω, V ω ∂P + ∫ ω, W ω ∂P) := by
  have hmeans : ∫ ω, (P[X | m] ω - P[Y | m] ω) ^ 2 ∂P = ∫ ω, (μ ω - ν ω) ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [hXmean, hYmean] with ω h₁ h₂ using by rw [h₁, h₂])
  have hresid : ∫ ω, (X ω - P[X | m] ω) * (Y ω - P[Y | m] ω) ∂P = 0 := by
    calc
      _ = ∫ ω, (X ω - μ ω) * (Y ω - ν ω) ∂P :=
        integral_congr_ae (by filter_upwards [hXmean, hYmean] with ω h₁ h₂ using by rw [h₁, h₂])
      _ = 0 := by rw [← integral_condExp hm, integral_eq_zero_of_ae hcorr]
  rw [integral_sq_sub_eq_integral_sq_condExp_sub_add hm hX hY, hmeans, hresid,
    integral_congr_ae ((condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq hXmean).trans hXvar),
    integral_congr_ae ((condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq hYmean).trans hYvar)]
  ring

end TauCeti
