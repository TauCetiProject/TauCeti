/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.ODE.VariationOfConstants
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo

/-!
# Forced eigenmodes of weak parabolic solutions

An adjoint eigenmode in the test slot of a Gelfand-triple evolution gives a
scalar weak ODE. Its continuous representative has the prescribed pivot trace
and is given by the exponential and the integral of the scalar forcing.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J : V →L[ℝ] H} {a b : ℝ} {u : ℝ → V} {u' f : ℝ → StrongDual ℝ V}
  {w : ℝ → H} {A : V →L[ℝ] StrongDual ℝ V}

/-- Testing a weak parabolic solution against an adjoint eigenmode gives the scalar
integral equation. Only the test-slot eigenvector identity is needed; the form need
not be symmetric. -/
theorem HasWeakLineDerivOn.inner_eq_add_intervalIntegral_of_eigenmode
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {z : V} {μ : ℝ} (heig : ∀ v, A v z = μ * ⟪J v, J z⟫_ℝ)
    (hf : IntegrableOn (fun r ↦ f r z) (Ioo a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪w t, J z⟫_ℝ = ⟪w s, J z⟫_ℝ + ∫ r in s..t, (-μ * ⟪w r, J z⟫_ℝ + f r z) := by
  have hcoef : (fun r ↦ u' r z) =ᵐ[volume.restrict (Ioo a b)]
      (fun r ↦ -μ * ⟪w r, J z⟫_ℝ + f r z) := by
    filter_upwards [heq, hae] with r her hir
    have key : u' r z + A (u r) z = f r z := congrArg (fun g : StrongDual ℝ V ↦ g z) her
    rw [heig, hir] at key
    linarith
  have hwc : ContinuousOn (fun r ↦ ⟪w r, J z⟫_ℝ) (Icc a b) := hw.inner continuousOn_const
  have hwz : IntegrableOn (fun r ↦ ⟪w r, J z⟫_ℝ) (Ioo a b) :=
    (hwc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hu'z : IntegrableOn (fun r ↦ u' r z) (Ioo a b) :=
    ((hwz.const_mul (-μ)).add hf).congr hcoef.symm
  let eval : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  have htrace := (h.clm_comp eval).integral_eq_sub
    (by simpa only [eval, ContinuousLinearMap.apply_apply] using hu'z)
    hwc (by
      filter_upwards [hae] with r hr
      simp only [eval, ContinuousLinearMap.apply_apply, ContinuousLinearMap.gelfandDual_apply, hr])
    hs ht
  simp only [eval, ContinuousLinearMap.apply_apply] at htrace
  rw [intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_uIoc_of_ae_restrict_Ioo hs ht hcoef)] at htrace
  linarith

/-- For an adjoint eigenmode, the continuous pivot coefficient is the propagated initial
coefficient plus the integral of the scalar forcing at that mode. The formula holds at both
endpoints and for eigenvalue zero. -/
theorem HasWeakLineDerivOn.inner_eq_exp_mul_add_integral_of_eigenmode
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {z : V} {μ : ℝ} (heig : ∀ v, A v z = μ * ⟪J v, J z⟫_ℝ)
    (hf : IntegrableOn (fun r ↦ f r z) (Ioo a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪w t, J z⟫_ℝ = Real.exp (-μ * (t - s)) * ⟪w s, J z⟫_ℝ +
      ∫ r in s..t, Real.exp (-μ * (t - r)) * f r z := by
  let P : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-μ) • 1
  have hfz : IntegrableOn (fun r ↦ f r z) (Icc a b) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := fun r ↦ f r z)).2 hf
  have hsol := eq_propagator_apply_add_integral (P := P) (integrableOn_const measure_Icc_lt_top.ne)
    hfz hs ht (hw.inner continuousOn_const) fun r hr ↦ by
      simpa [P, smul_eq_mul] using
        h.inner_eq_add_intervalIntegral_of_eigenmode hw hae heq heig hf hs hr
  have hP (r v : ℝ) : propagator P t r v = Real.exp (-μ * (t - r)) * v := by
    have hcont : ContinuousOn (fun _ : ℝ ↦ -μ) (uIcc r t) := continuousOn_const
    have hprop : propagator P t r = Real.exp (∫ _ in r..t, -μ) • 1 := by
      simpa only [P, RCLike.ofReal_real_eq_id, id_eq] using
        hcont.propagator_ofReal_smul_one (𝕜 := ℝ) (E := ℝ)
    rw [hprop]
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - r)]
  simpa only [hP] using hsol

end TauCeti
