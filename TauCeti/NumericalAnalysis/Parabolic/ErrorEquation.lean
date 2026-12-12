/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Measurable

/-!
# Smoothing estimate for the parabolic error equation

For a symmetric positive semidefinite operator `T` on a real inner product space, the equation
`T e' + e = ρ` with `T (e 0) = 0` controls the pointwise error by the forcing and its
time-weighted derivative. No invertibility of `T` or differentiability at time zero is required.
This is useful for estimating Galerkin errors with nonsmooth initial data.

The energy argument uses the shifted weight `s - a` on `[a, t]`, with `a > 0`, and then passes
to `a = 0`. This avoids requiring a boundary value or continuity of the defect `ρ` at zero.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.3, p. 41 (the time-weighted energy argument).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {e ρ : ℝ → H}

/-- Differential identity for the shifted energy of two differentiable curves satisfying
the error equation at a time `s`, for a symmetric operator `T`. -/
private theorem hasDerivAt_errorEnergy (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    {a s : ℝ} {e' ρ' : H} (he : HasDerivAt e e' s) (hρ : HasDerivAt ρ ρ' s)
    (heq : T e' + e s = ρ s) :
    HasDerivAt
      (fun x ↦ (x - a) * (‖e x‖ ^ 2 - 2 * ⟪ρ x, e x⟫_ℝ) + ⟪T (e x), e x⟫_ℝ)
      (-‖e s‖ ^ 2 - 2 * (s - a) * ⟪ρ', e s⟫_ℝ - 2 * (s - a) * ⟪T e', e'⟫_ℝ) s := by
  have hd := ((hasDerivAt_id s).sub_const a).mul
    (he.norm_sq.sub ((hρ.inner ℝ he).const_mul 2))
  have hE := (T.hasFDerivAt.comp_hasDerivAt s he).inner ℝ he
  have h₁ : ⟪ρ s, e s⟫_ℝ = ⟪T e', e s⟫_ℝ + ‖e s‖ ^ 2 := by
    rw [← heq, inner_add_left, real_inner_self_eq_norm_sq]
  have h₂ : ⟪ρ s, e'⟫_ℝ = ⟪T e', e'⟫_ℝ + ⟪e s, e'⟫_ℝ := by
    rw [← heq, inner_add_left]
  have hh := hd.add hE
  simp only [Pi.sub_apply, id_eq, Function.comp_apply] at hh
  convert hh using 1
  rw [hT.apply_clm (e s) e', real_inner_comm (T e') (e s), h₁, h₂]
  ring

/-- The shifted energy derivative is bounded by the squared time-weighted defect derivative. -/
private theorem errorEnergy_deriv_le {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s)
    (hTpos : 0 ≤ ⟪T (deriv e s), deriv e s⟫_ℝ) :
    -‖e s‖ ^ 2 - 2 * (s - a) * ⟪deriv ρ s, e s⟫_ℝ -
      2 * (s - a) * ⟪T (deriv e s), deriv e s⟫_ℝ ≤ s ^ 2 * ‖deriv ρ s‖ ^ 2 := by
  have hw : 0 ≤ s - a := sub_nonneg.mpr has
  have hsq := sq_nonneg ‖(s - a) • deriv ρ s + e s‖
  simp only [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hw, mul_pow] at hsq
  have hww : (s - a) ^ 2 ≤ s ^ 2 := by nlinarith
  have hl := mul_le_mul_of_nonneg_right hww (sq_nonneg ‖deriv ρ s‖)
  nlinarith [mul_nonneg hw hTpos]

/-- For a symmetric positive semidefinite operator and differentiable error and defect satisfying
the error equation at positive times, the shifted energy on `[a,t]` with `0 < a ≤ t` increases
by at most the integral of an integrable majorant of `s² ‖ρ' (s)‖²`. -/
private theorem errorEnergy_sub_le_integral (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hed : ∀ s, 0 < s → DifferentiableAt ℝ e s)
    (hρ : ∀ s, 0 < s → DifferentiableAt ℝ ρ s)
    (heq : ∀ s, 0 < s → T (deriv e s) + e s = ρ s)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a t))
    (hge : ∀ s ∈ Ioo a t, s ^ 2 * ‖deriv ρ s‖ ^ 2 ≤ g s) :
    (t - a) * (‖e t‖ ^ 2 - 2 * ⟪ρ t, e t⟫_ℝ) + ⟪T (e t), e t⟫_ℝ -
      ⟪T (e a), e a⟫_ℝ ≤ ∫ s in a..t, g s := by
  have hec : ContinuousOn e (Icc a t) := fun s hs ↦
    (hed s (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have hρc : ContinuousOn ρ (Icc a t) := fun s hs ↦
    (hρ s (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hat
    (g := fun x ↦ (x - a) * (‖e x‖ ^ 2 - 2 * ⟪ρ x, e x⟫_ℝ) + ⟪T (e x), e x⟫_ℝ)
    (by fun_prop)
    (fun s hs ↦
      (hasDerivAt_errorEnergy hT (a := a) (hed s (ha.trans hs.1)).hasDerivAt
        (hρ s (ha.trans hs.1)).hasDerivAt (heq s (ha.trans hs.1))).hasDerivWithinAt)
    hg
    (fun s hs ↦ (errorEnergy_deriv_le ha.le hs.1.le (hTpos (deriv e s))).trans (hge s hs))
  simpa only [sub_self, zero_mul, zero_add] using h

/-- For the parabolic error equation with a symmetric positive semidefinite operator, continuous
error at zero, differentiable error and defect at positive times, and `T (e 0) = 0`, the
time-weighted squared error at positive `t` is bounded by `4t ‖ρ(t)‖²` plus twice the integral of
any integrable majorant of `s² ‖ρ'(s)‖²` on `(0,t]`. -/
theorem mul_norm_sq_le_of_errorEquation (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (he : ContinuousOn e (Ici 0))
    (hed : ∀ s, 0 < s → DifferentiableAt ℝ e s)
    (hρ : ∀ s, 0 < s → DifferentiableAt ℝ ρ s)
    (heq : ∀ s, 0 < s → T (deriv e s) + e s = ρ s) (h0 : T (e 0) = 0)
    {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hint : IntegrableOn g (Ioc 0 t))
    (hge : ∀ s ∈ Ioc 0 t, s ^ 2 * ‖deriv ρ s‖ ^ 2 ≤ g s) :
    t * ‖e t‖ ^ 2 ≤ 4 * t * ‖ρ t‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, g s := by
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] g := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with s hs
    exact (by positivity : 0 ≤ s ^ 2 * ‖deriv ρ s‖ ^ 2).trans (hge s hs)
  have hgc : IntegrableOn g (Icc 0 t) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr hint
  have hgi : IntervalIntegrable g volume 0 t :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le |>.mpr hint
  have hec : ContinuousOn e (closure (Ioc 0 t)) := by
    rw [closure_Ioc ht.ne]
    exact he.mono Icc_subset_Ici_self
  have hbound := le_on_closure
    (s := Ioc 0 t)
    (f := fun a ↦ (t - a) * (‖e t‖ ^ 2 - 2 * ⟪ρ t, e t⟫_ℝ) - ⟪T (e a), e a⟫_ℝ)
    (g := fun _ ↦ ∫ s in (0 : ℝ)..t, g s)
    (by
      intro a ha
      have h := errorEnergy_sub_le_integral hT hTpos ha.1 ha.2 hed hρ heq
        (hgc.mono_set (Icc_subset_Icc_left ha.1.le))
        (fun s hs ↦ hge s ⟨ha.1.trans hs.1, hs.2.le⟩)
      have hi := intervalIntegral.integral_mono_interval ha.1.le ha.2 le_rfl hg0 hgi
      linarith [hTpos (e t)])
    (by fun_prop) continuousOn_const
    (x := 0) (by rw [closure_Ioc ht.ne]; exact left_mem_Icc.mpr ht.le)
  simp only [sub_zero, h0, inner_zero_left] at hbound
  have hsq := sq_nonneg ‖e t - (2 : ℝ) • ρ t‖
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_two : 0 ≤ (2 : ℝ)), mul_pow] at hsq
  rw [real_inner_comm (e t) (ρ t)] at hbound
  nlinarith [mul_nonneg ht.le hsq]

/-- Smoothing estimate for the parabolic error equation `T e' + e = ρ` at positive times,
where `T` is symmetric positive semidefinite, `e` is continuous on nonnegative times, both
`e` and `ρ` are differentiable at positive times, and `T (e 0) = 0`. The bound at `t > 0`
uses the lower Lebesgue integral, so no integrability assumption on the forcing is needed. -/
theorem norm_sq_le_of_errorEquation (T : H →L[ℝ] H) (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hTpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (he : ContinuousOn e (Ici 0))
    (hed : ∀ s, 0 < s → DifferentiableAt ℝ e s)
    (hρ : ∀ s, 0 < s → DifferentiableAt ℝ ρ s)
    (heq : ∀ s, 0 < s → T (deriv e s) + e s = ρ s)
    (h0 : T (e 0) = 0) {t : ℝ} (ht : 0 < t) :
    ‖e t‖ₑ ^ 2 ≤ 8 * (‖ρ t‖ₑ ^ 2 + (ENNReal.ofReal t)⁻¹ *
      ∫⁻ s in Ioc 0 t, (‖ρ s‖ₑ ^ 2 + ENNReal.ofReal (s ^ 2) * ‖deriv ρ s‖ₑ ^ 2)) := by
  let g : ℝ → ℝ := fun s ↦ ‖ρ s‖ ^ 2 + s ^ 2 * ‖deriv ρ s‖ ^ 2
  have hg0 (s : ℝ) : 0 ≤ g s := by dsimp [g]; positivity
  have hgE (s : ℝ) : ENNReal.ofReal (g s) =
      ‖ρ s‖ₑ ^ 2 + ENNReal.ofReal (s ^ 2) * ‖deriv ρ s‖ₑ ^ 2 := by
    dsimp [g]
    rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (sq_nonneg s)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  simp_rw [← hgE]
  by_cases hfin : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (g s) = ∞
  · have ht0 : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
    simp [hfin, ht0]
  have hρd : DifferentiableOn ℝ ρ (Ioi 0) := fun s hs ↦
    (hρ s hs).differentiableWithinAt
  have hρc : ContinuousOn ρ (Ioc 0 t) := hρd.continuousOn.mono Ioc_subset_Ioi_self
  have hρm : AEStronglyMeasurable (deriv ρ) (volume.restrict (Ioc 0 t)) :=
    (hρd.aestronglyMeasurable_deriv isOpen_Ioi).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hgM : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) :=
    ((hρc.aestronglyMeasurable measurableSet_Ioc).norm.pow 2).add
      ((continuous_pow 2).aestronglyMeasurable.mul (hρm.norm.pow 2))
  have hgi : IntegrableOn g (Ioc 0 t) := ⟨hgM,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).mpr (lt_top_iff_ne_top.mpr hfin)⟩
  have hi0 : 0 ≤ ∫ s in Ioc 0 t, g s :=
    integral_nonneg (fun s ↦ hg0 s)
  have h := mul_norm_sq_le_of_errorEquation hT hTpos he hed hρ heq h0 ht hgi
    (fun s _ ↦ le_add_of_nonneg_left (sq_nonneg ‖ρ s‖))
  rw [intervalIntegral.integral_of_le ht.le] at h
  have hreal : ‖e t‖ ^ 2 ≤ 8 * (‖ρ t‖ ^ 2 + (∫ s in Ioc 0 t, g s) / t) := by
    calc
      ‖e t‖ ^ 2 ≤ (8 * (‖ρ t‖ ^ 2 * t + ∫ s in Ioc 0 t, g s)) / t :=
        (le_div_iff₀ ht).mpr (by nlinarith [mul_nonneg ht.le (sq_nonneg ‖ρ t‖)])
      _ = 8 * (‖ρ t‖ ^ 2 + (∫ s in Ioc 0 t, g s) / t) := by
        rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ ht.ne']
  simpa only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)),
    ENNReal.ofReal_add (sq_nonneg _) (div_nonneg hi0 ht.le),
    ENNReal.ofReal_div_of_pos ht, ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
    ENNReal.div_eq_inv_mul] using ENNReal.ofReal_le_ofReal hreal

end TauCeti
