/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Calculus.Morse.HessianMatrix
import TauCeti.Analysis.Calculus.Morse.PositiveDefinite
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Laplace's method at an interior minimum

Let `φ` be a real function on a set `U` in a finite-dimensional real normed space `E` of dimension
`m`, with a minimum at an interior point `x₀` of `U` that is strict in the uniform sense: for every
`ε > 0` there is `η > 0` with `φ(x) ≥ φ(x₀) + η` for all `x ∈ U` with `‖x - x₀‖ ≥ ε`. Let `φ` be
almost everywhere strongly measurable on `U` and differentiable at `x₀` with positive definite
Hessian quadratic form `Q`, and let `A` be continuous at `x₀`. If `e^{-λ₀ φ} A` is integrable on `U`
for one `λ₀`, then, as `λ → ∞` through the reals,

`λ^{m/2} e^{λ φ(x₀)} ∫_U e^{-λ φ(x)} A(x) dx → (∫ e^{-Q(v)/2} dv) A(x₀)`.

For `E = ℝ^m` with Lebesgue measure, the Gaussian integral is `(2π)^{m/2} (det H)^{-1/2}`, where `H`
is the Hessian matrix of `φ` at `x₀`.

The part of the integral over `‖x - x₀‖ ≥ ε` is `O(e^{-λ (φ(x₀) + η)})` by comparison with the
integrand at `λ₀`. In the part over the ball of radius `ε`, put `x = x₀ + v / √λ`. Then
`λ (φ(x₀ + v / √λ) - φ(x₀)) → Q(v) / 2` by Taylor's formula, and this quantity is at least
`σ ‖v‖²` for some `σ > 0` if `ε` is small, so dominated convergence applies. Taylor's formula
requires only differentiability of `φ` at `x₀` and positive definiteness of the Hessian there.
At this critical point the latter implies that `fderiv ℝ φ` has injective derivative, so it is
nonzero on a punctured neighbourhood and `φ` is differentiable throughout the neighbourhood.

The file `TauCeti.Analysis.Asymptotics.LaplaceMethod.Multivariate` treats, along the natural
numbers, sequences of functions with a global algebraic majorant; here the parameter is real and the
global hypotheses are almost everywhere strong measurability of `φ` on `U`, integrability for
one `λ₀` and uniform strictness of the minimum.

## Main results

* `MeasureTheory.Measure.tendsto_rpow_mul_exp_smul_setIntegral_exp_neg_mul`: the leading term
  for an additive Haar measure on `E` and a vector-valued `A`.
* `TauCeti.tendsto_laplace_leadingTerm`: the leading term on `ℝ^m`, with the determinant of the
  Hessian matrix.

## References

* R. Wong, *Asymptotic Approximations of Integrals*, Chapter IX, §5, formula (5.3) and Exercise 5.
-/

public section

open Asymptotics Filter MeasureTheory Metric Module Real Set
open scoped Matrix Topology

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace MeasureTheory.Measure

/-- If the phase is a.e. strongly measurable and the integrand is a.e. strongly measurable
at `lam₀`, the shifted integrand is a.e. strongly measurable for every `lam`. -/
private theorem aestronglyMeasurable_laplace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {phi : X → ℝ} {A : X → F} {lam₀ : ℝ} (hphi : AEStronglyMeasurable phi μ)
    (h : AEStronglyMeasurable (fun x => exp (-(lam₀ * phi x)) • A x) μ) (lam c : ℝ) :
    AEStronglyMeasurable (fun x => exp (-(lam * (phi x - c))) • A x) μ := by
  have h' := (continuous_exp.comp_aestronglyMeasurable
    ((hphi.const_mul (lam₀ - lam)).add_const (lam * c))).smul h
  refine h'.congr (.of_forall fun x => ?_)
  simp only [Pi.smul_apply', smul_smul, ← exp_add]
  congr 2
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The substitution `x = x₀ + v / √λ` in an integral over a set. -/
private theorem rpow_smul_setIntegral_eq (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}
    (hS : MeasurableSet S) (g : E → F) (x₀ : E) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ ((finrank ℝ E : ℝ) / 2) • ∫ x in S, g x ∂μ =
      ∫ v, S.indicator g (x₀ + (√lam)⁻¹ • v) ∂μ := by
  rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun v => S.indicator g (x₀ + v)) (sqrt_nonneg _),
    integral_add_left_eq_self (S.indicator g) x₀, integral_indicator hS, sqrt_eq_rpow,
    ← rpow_natCast, ← rpow_mul hlam]
  ring_nf

/-- The part of the integral over a small ball around the minimum, by dominated convergence. -/
private theorem tendsto_rpow_smul_setIntegral_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {phi : E → ℝ} {A : E → F} {x₀ : E} {r σ C : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hphi : DifferentiableAt ℝ phi x₀) (hH : (hessianQuadraticForm phi x₀).PosDef)
    (hA : ContinuousAt A x₀) (hgrowth : ∀ x ∈ ball x₀ r, phi x₀ + σ * ‖x - x₀‖ ^ 2 ≤ phi x)
    (hC : ∀ x ∈ ball x₀ r, ‖A x‖ ≤ C)
    (hm : ∀ lam : ℝ, AEStronglyMeasurable (fun x => exp (-(lam * (phi x - phi x₀))) • A x)
      (μ.restrict (ball x₀ r))) :
    Tendsto (fun lam : ℝ => lam ^ ((finrank ℝ E : ℝ) / 2) •
        ∫ x in ball x₀ r, exp (-(lam * (phi x - phi x₀))) • A x ∂μ) atTop
      (𝓝 (∫ v, exp (-(hessianQuadraticForm phi x₀ v / 2)) • A x₀ ∂μ)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x₀ (mem_ball_self hr))
  have hcrit : fderiv ℝ phi x₀ = 0 := IsLocalMin.fderiv_eq_zero <| eventually_of_mem
    (ball_mem_nhds x₀ hr) fun x hx => (le_add_of_nonneg_right (by positivity)).trans (hgrowth x hx)
  have hs (v : E) : Tendsto (fun lam : ℝ => x₀ + (√lam)⁻¹ • v) atTop (𝓝 x₀) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).smul_const v).const_add x₀
  -- The majorant `C e^{-σ ‖v‖²}` is replaced by `C e^{σ/4} e^{-σ ‖v‖}`.
  have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := (atTop : Filter ℝ))
    (F := fun lam v => (ball x₀ r).indicator
      (fun x => exp (-(lam * (phi x - phi x₀))) • A x) (x₀ + (√lam)⁻¹ • v))
    (f := fun v => exp (-(hessianQuadraticForm phi x₀ v / 2)) • A x₀)
    (fun v => C * exp (σ / 4) * exp (-(σ * ‖v‖))) ?_ ?_
    ((integrable_exp_neg_mul_norm μ hσ).const_mul _) (.of_forall fun v => ?_)
  · refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with lam hlam
    exact (μ.rpow_smul_setIntegral_eq measurableSet_ball _ x₀ hlam).symm
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact ((aestronglyMeasurable_indicator_iff measurableSet_ball).mpr (hm lam))
      |>.comp_quasiMeasurePreserving ((measurePreserving_add_left μ x₀).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero (sqrt_pos.mpr hlam).ne')))
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    refine .of_forall fun v => ?_
    by_cases hx : x₀ + (√lam)⁻¹ • v ∈ ball x₀ r
    swap
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
    rw [indicator_of_mem hx]
    have hg := mul_le_mul_of_nonneg_left (hgrowth _ hx) hlam.le
    rw [add_sub_cancel_left, norm_inv_sqrt_smul_sq hlam.le] at hg
    have hsq : lam * (σ * (‖v‖ ^ 2 / lam)) = σ * ‖v‖ ^ 2 := by field_simp
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, mul_comm, mul_assoc, ← exp_add]
    refine mul_le_mul (hC _ hx) (exp_le_exp.mpr ?_) (exp_pos _).le hC0
    nlinarith [mul_nonneg hσ.le (sq_nonneg (‖v‖ - 1 / 2))]
  · refine (((tendsto_mul_sub_inv_sqrt_smul hphi hcrit hH v).neg.rexp).smul
      (hA.tendsto.comp (hs v))).congr' ?_
    filter_upwards [hs v (ball_mem_nhds x₀ hr)] with lam hx
    rw [indicator_of_mem (mem_preimage.mp hx)]
    rfl

/-- **Laplace's method at an interior minimum: the leading term.** Let `x₀` be an interior point
of the set `U` in a finite-dimensional real normed space, let `phi` be almost everywhere strongly
measurable on `U` and differentiable at `x₀` with positive definite Hessian quadratic form (which
includes that `fderiv ℝ phi` is differentiable at `x₀`), and let `A` be continuous at `x₀`.
Suppose that for every `ε > 0` there is `η > 0` with `phi x₀ + η ≤ phi x` for all `x ∈ U` with
`ε ≤ ‖x - x₀‖`, and that `exp (-(lam₀ * phi x)) • A x` is integrable on `U` for some `lam₀`. Then
`lam ^ (m / 2) * exp (lam * phi x₀) • ∫ x in U, exp (-(lam * phi x)) • A x` converges to
`(∫ v, exp (-(Q v / 2))) • A x₀` as `lam → ∞`, where `m` is the dimension and `Q` is the Hessian
quadratic form of `phi` at `x₀`. -/
theorem tendsto_rpow_mul_exp_smul_setIntegral_exp_neg_mul [CompleteSpace F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {U : Set E} {phi : E → ℝ} {A : E → F} {x₀ : E} {lam₀ : ℝ}
    (hx₀ : U ∈ 𝓝 x₀) (hphiU : AEStronglyMeasurable phi (μ.restrict U))
    (hphi : DifferentiableAt ℝ phi x₀) (hA : ContinuousAt A x₀)
    (hH : (hessianQuadraticForm phi x₀).PosDef)
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ x ∈ U, ε ≤ ‖x - x₀‖ → phi x₀ + η ≤ phi x)
    (hint : IntegrableOn (fun x => exp (-(lam₀ * phi x)) • A x) U μ) :
    Tendsto (fun lam : ℝ => (lam ^ ((finrank ℝ E : ℝ) / 2) * exp (lam * phi x₀)) •
        ∫ x in U, exp (-(lam * phi x)) • A x ∂μ) atTop
      (𝓝 ((∫ v, exp (-(hessianQuadraticForm phi x₀ v / 2)) ∂μ) • A x₀)) := by
  have hle : ∀ x ∈ U, phi x₀ ≤ phi x := fun x hx => by
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    obtain ⟨η, hη, h⟩ := hsep _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    linarith [h x hx le_rfl]
  have hcrit : fderiv ℝ phi x₀ = 0 := IsLocalMin.fderiv_eq_zero (mem_of_superset hx₀ hle)
  obtain ⟨σ, hσ, hgrowth⟩ := exists_quadratic_growth_of_posDef hphi hcrit hH
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hgrowth.and
    ((hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A x₀‖))).and hx₀))
  have hrU : ball x₀ r ⊆ U := fun x hx => (hball x hx).2.2
  have hm (lam : ℝ) := aestronglyMeasurable_laplace hphiU hint.aestronglyMeasurable lam (phi x₀)
  obtain ⟨η, hη, hfar⟩ := hsep r hr
  have hnear := μ.tendsto_rpow_smul_setIntegral_ball hr hσ hphi hH hA
    (fun x hx => (hball x hx).1) (fun x hx => (hball x hx).2.1.le)
    fun lam => (hm lam).mono_measure (Measure.restrict_mono hrU le_rfl)
  -- `U` need not be measurable: the sets where the bounds hold are null measurable
  have hfar' := tendsto_rpow_smul_integral_of_add_le (μ := μ.restrict (U \ ball x₀ r)) (A := A) hη
    ((ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const (hphiU.mono_measure
      (Measure.restrict_mono sdiff_subset le_rfl)).aemeasurable)).2 (.of_forall fun x hx =>
        hfar x hx.1 (by simpa [dist_eq_norm] using hx.2))) ((finrank ℝ E : ℝ) / 2)
  have hleU : ∀ᵐ x ∂μ.restrict U, phi x₀ ≤ phi x :=
    (ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const hphiU.aemeasurable)).2
      (.of_forall hle)
  have h := hnear.add hfar'
  rw [add_zero, integral_smul_const] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop lam₀] with lam hlam
  -- The integrand is integrable on `U` for `lam₀ ≤ lam`, since `phi` is bounded below by `phi x₀`.
  have hintlam : IntegrableOn (fun x => exp (-(lam * (phi x - phi x₀))) • A x) U μ := by
    refine (hint.norm.const_mul (exp (lam₀ * phi x₀))).mono' (hm lam)
      (hleU.mono fun x hx => ?_)
    simpa using norm_exp_neg_mul_sub_smul_le hlam (c := phi x₀) (η := 0)
      (by simpa using hx : phi x₀ + 0 ≤ phi x) (A x)
  rw [← smul_add, ← inter_eq_self_of_subset_right hrU, sdiff_self_inter,
    integral_inter_add_sdiff measurableSet_ball hintlam, mul_smul, ← integral_smul (exp _)]
  congr 2
  funext x
  rw [smul_smul, ← exp_add]
  ring_nf

end MeasureTheory.Measure

namespace TauCeti

variable {m : ℕ}

/-- **Laplace's method at an interior minimum on `ℝ^m`: the leading term.** Let `x₀` be an interior
point of `U`, let `phi` be almost everywhere strongly measurable on `U` and differentiable at `x₀`,
with positive definite Hessian matrix `H` at `x₀`, and let `A` be continuous at `x₀`. Suppose that
for every `ε > 0` there is `η > 0` with `phi x₀ + η ≤ phi x` for all `x ∈ U` with `ε ≤ ‖x - x₀‖`,
and that `exp (-(lam₀ * phi x)) • A x` is integrable on `U` for some `lam₀`. Then
`lam ^ (m / 2) * exp (lam * phi x₀) • ∫ x in U, exp (-(lam * phi x)) • A x` converges to
`(2π) ^ (m / 2) * (det H) ^ (-1 / 2) * A x₀` as `lam → ∞`. -/
theorem tendsto_laplace_leadingTerm {U : Set (Fin m → ℝ)} {phi : (Fin m → ℝ) → ℝ}
    {A : (Fin m → ℝ) → ℂ} {x₀ : Fin m → ℝ} {lam₀ : ℝ} (hx₀ : U ∈ 𝓝 x₀)
    (hphiU : AEStronglyMeasurable phi (volume.restrict U)) (hphi : DifferentiableAt ℝ phi x₀)
    (hA : ContinuousAt A x₀)
    (hH : (hessianMatrix phi x₀).PosDef)
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ x ∈ U, ε ≤ ‖x - x₀‖ → phi x₀ + η ≤ phi x)
    (hint : IntegrableOn (fun x => Real.exp (-(lam₀ * phi x)) • A x) U) :
    Tendsto (fun lam : ℝ => (lam ^ ((m : ℝ) / 2) * Real.exp (lam * phi x₀)) •
        ∫ x in U, Real.exp (-(lam * phi x)) • A x) atTop
      (𝓝 ((((2 * π) ^ ((m : ℝ) / 2) * (hessianMatrix phi x₀).det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        A x₀)) := by
  have h := volume.tendsto_rpow_mul_exp_smul_setIntegral_exp_neg_mul hx₀ hphiU hphi hA
    (fun v hv => by
      rw [← dotProduct_mulVec_hessianMatrix]
      simpa using hH.dotProduct_mulVec_pos hv) hsep hint
  simp only [← dotProduct_mulVec_hessianMatrix] at h
  rwa [Probability.integral_exp_neg_dotProduct_mulVec_div_two hH, Fintype.card_fin,
    finrank_fin_fun, Complex.real_smul] at h

end TauCeti
