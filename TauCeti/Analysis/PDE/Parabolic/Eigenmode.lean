/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
public import TauCeti.Analysis.ODE.ScalarLinear.Forcing

/-!
# Forced eigenmodes of weak parabolic solutions

An adjoint eigenmode in the test slot of a Gelfand-triple evolution gives a
scalar weak ODE. Its continuous representative has the prescribed pivot trace
and is given by the exponential and the integral of the scalar forcing
(`HasWeakLineDerivOn.inner_eq_spectralMode`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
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
  let eval : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  have htrace := ((h.clm_comp eval).congr_ae_deriv hcoef).integral_eq_sub
    ((hwz.const_mul (-μ)).add hf) hwc (by
      filter_upwards [hae] with r hr
      simp only [eval, ContinuousLinearMap.apply_apply, ContinuousLinearMap.gelfandDual_apply, hr])
    hs ht
  linarith

/-- For an adjoint eigenmode, the continuous pivot coefficient is the propagated initial
coefficient plus the integral of the scalar forcing at that mode. The formula holds at both
endpoints and for eigenvalue zero. -/
theorem HasWeakLineDerivOn.inner_eq_exp_mul_add_intervalIntegral_of_eigenmode
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {z : V} {μ : ℝ} (heig : ∀ v, A v z = μ * ⟪J v, J z⟫_ℝ)
    (hf : IntegrableOn (fun r ↦ f r z) (Ioo a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪w t, J z⟫_ℝ = Real.exp (-μ * (t - s)) * ⟪w s, J z⟫_ℝ +
      ∫ r in s..t, Real.exp (-μ * (t - r)) * f r z := by
  have hsub := uIcc_subset_Icc hs ht
  have hsol := ScalarLinear.eqOn_spectralMode_of_eq_add_integral_sub_mul
    (lambda := μ) (a := s) (T := t) (c := ⟪w s, J z⟫_ℝ)
    (u := fun r ↦ ⟪w r, J z⟫_ℝ) (f := fun r ↦ f r z)
    (hf.intervalIntegrable_of_mem_Icc hs ht)
    ((hw.inner continuousOn_const).mono hsub) (fun r hr ↦ by
      simpa only [sub_eq_add_neg, neg_mul, add_comm] using
        h.inner_eq_add_intervalIntegral_of_eigenmode hw hae heq heig hf hs (hsub hr))
  simpa only [ScalarLinear.spectralMode_eq_exp_mul_add_integral] using hsol right_mem_uIcc

/-- At each time in the closed interval, the pivot coefficient of a continuous weak-solution
representative is the scalar variation-of-constants coefficient for that mode. -/
theorem HasWeakLineDerivOn.inner_eq_spectralMode
    {q : V} {μq : ℝ} (hmode : ∀ v, A v q = μq * ⟪J v, J q⟫_ℝ)
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hf : IntegrableOn (fun r ↦ f r q) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ⟪J q, w t⟫_ℝ = ScalarLinear.spectralMode μq a ⟪J q, w a⟫_ℝ (fun s ↦ f s q) t := by
  simpa only [ScalarLinear.spectralMode_eq_exp_mul_add_integral,
    real_inner_comm (w t), real_inner_comm (w a)] using
    h.inner_eq_exp_mul_add_intervalIntegral_of_eigenmode hw hae heq hmode hf
      (left_mem_Icc.2 (ht.1.trans ht.2)) ht

end TauCeti
