/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Integral
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# First variation with a common compact bound

The parameter space may be any real normed space. A family equal to the reference
outside a common compact set near the parameter has an ordinary Fréchet derivative
of its integral, provided the family and its parameter derivative are jointly
continuous. Testing on a line gives the pairing with an arbitrary test field.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function Set
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s v : S → E}

theorem contDiff_uncurry_verticalDeriv (h : densities b) :
    ContDiff ℝ ∞ (uncurry (verticalDeriv b h)) := by
  let f : S × E → E → ℝ := fun p ↦ h.val p.1
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (mem_densities_iff.mp h.property).1.comp (contDiff_fst.fst.prodMk contDiff_snd)
  simp only [show uncurry (verticalDeriv b h) =
      fun p : S × E ↦ fderiv ℝ (f p) p.2 from funext fun _ ↦ verticalDeriv_apply _ _ _]
  exact hf.fderiv contDiff_snd (by simp)

private theorem eval_support {P : Type*} (h : densities b) {u : P → S → E}
    {K : Set S} {U : Set P} (hK : IsCompact K)
    (hs : ∀ t ∈ U, ∀ x ∉ K, u t x = b x) :
    ∃ L : Set S, IsCompact L ∧ ∀ t ∈ U, ∀ x ∉ L, h.val x (u t x) = 0 := by
  refine ⟨K ∪ tsupport (fun x ↦ h.val x (b x)), hK.union (mem_densities_iff.mp h.property).2, ?_⟩
  intro t ht x hx
  rw [hs t ht x (fun h ↦ hx (Or.inl h))]
  have hn : x ∉ tsupport (fun y ↦ h.val y (b y)) := fun hy ↦ hx (Or.inr hy)
  exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ h.val y (b y)) hn

variable [MeasurableSpace S] [OpensMeasurableSpace S]
  (μ : Measure S) [IsFiniteMeasureOnCompacts μ]

/-- First variation for a family with a locally common compact perturbation bound. -/
theorem hasFDerivAt_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : densities b) {u : P → S → E} {du : P → S → P →L[ℝ] E}
    {t : P} {U : Set P} (hU : U ∈ 𝓝 t) {K : Set S} (hK : IsCompact K)
    (hs : ∀ r ∈ U, ∀ x ∉ K, u r x = b x)
    (hu : ContinuousOn (uncurry u) (U ×ˢ univ))
    (hd : ContinuousOn (uncurry du) (U ×ˢ univ))
    (hdiff : ∀ r ∈ U, ∀ x, HasFDerivAt (u · x) (du r x) r) :
    HasFDerivAt (fun r ↦ ∫ x, h.val x (u r x) ∂μ)
      (∫ x, (verticalDeriv b h x (u t x)).comp (du t x) ∂μ) t := by
  obtain ⟨L, hL, hsup⟩ := eval_support h hK hs
  let D := fun r x ↦ h.val x (u r x)
  let D₁ := fun r x ↦ (verticalDeriv b h x (u r x)).comp (du r x)
  refine TauCeti.hasFDerivAt_integral_of_compact_support (D := D) (D₁ := D₁)
    hU hL ?_ ?_ ?_ hsup
  · intro r hr
    have hu' : Continuous (u r) := hu.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hr, mem_univ _⟩)
    exact (mem_densities_iff.mp h.property).1.continuous.comp (continuous_id.prodMk hu')
  · exact ((contDiff_uncurry_verticalDeriv h).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hu)).clm_comp hd
  · intro r hr x
    have hh := ((contDiff_fiber h x).differentiable (by simp) (u r x)).hasFDerivAt
    dsimp only [D₁]
    rw [verticalDeriv_apply]
    exact hh.comp r (hdiff r hr x)

/-- The derivative at zero of `t ↦ ∫ x, h x (s x + t • v x) ∂μ` is the integral of
the vertical derivative of `h` at `(x, s x)` applied to the compact variation `v x`. -/
theorem hasDerivAt_integral_add_smul (h : densities b) (hs : Continuous s)
    (hc : HasCompactSupport (s - b)) (hv : Continuous v) (hk : HasCompactSupport v) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, h.val x (s x + t • v x) ∂μ)
      (∫ x, verticalDeriv b h x (s x) (v x) ∂μ) 0 := by
  let u := fun (t : ℝ) (x : S) ↦ s x + t • v x
  have hu : Continuous (uncurry u) :=
    (hs.comp continuous_snd).add (continuous_fst.smul (hv.comp continuous_snd))
  have hb : ∀ t ∈ (univ : Set ℝ), ∀ x ∉ tsupport (s - b) ∪ tsupport v, u t x = b x := by
    intro t _ x hx
    have h₁ : (s - b) x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h))
    have h₂ : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr h))
    simpa only [u, h₂, smul_zero, add_zero] using sub_eq_zero.mp h₁
  let du := fun (_ : ℝ) (x : S) ↦ ContinuousLinearMap.toSpanSingleton ℝ (v x)
  have hd : Continuous (uncurry du) := by
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp
      (hv.comp continuous_snd)
  have hdiff (t : ℝ) (_ : t ∈ univ) (x : S) : HasFDerivAt (u · x) (du t x) t := by
    apply HasDerivAt.hasFDerivAt
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v x)).const_add (s x)
  have hF := hasFDerivAt_integral μ h (t := (0 : ℝ)) univ_mem (hc.union hk) hb
    hu.continuousOn hd.continuousOn hdiff
  have hi := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).integral_comp_comm
    (μ := μ) (fun x ↦ verticalDeriv b h x (s x) (v x))
  rw [hasDerivAt_iff_hasFDerivAt]
  change (∫ x, ContinuousLinearMap.toSpanSingleton ℝ (verticalDeriv b h x (s x) (v x)) ∂μ) =
    ContinuousLinearMap.toSpanSingleton ℝ _ at hi
  simpa only [u, du, zero_smul, add_zero, ContinuousLinearMap.comp_toSpanSingleton, hi] using hF

end TauCeti.OrderZero
