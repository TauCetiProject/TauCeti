/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Support

/-!
# Invariances of weak solutions of conservation laws

The weak solutions of `∂ₜu + ∂ₓf(u) = 0` on `(0, ∞) × ℝ` with an initial datum, in the sense of
`TauCeti.IsWeakConservationLaw`, are invariant under the symmetries of the equation:

* translation in space: `u(t, x - c)` is a weak solution with datum `u₀(x - c)`;
* the change to a frame moving with speed `a`, which adds `a u + b` to the flux:
  `u(t, x - a t)` is a weak solution for the flux `f(u) + a u + b`, with the same datum;
* the scaling `u(λ t, λ x)` for `λ > 0`, with datum `u₀(λ x)`.

Each is proved by pulling the test function back along the inverse transformation; the moving
frame turns `∂ₜφ` into `∂ₜφ + a ∂ₓφ`, and the constant `b` contributes the integral of `∂ₓφ`
over each time slice, which vanishes.

## Main statements

* `TauCeti.IsWeakConservationLaw.galilean`: the moving frame and the space translation together.
* `TauCeti.isWeakConservationLaw_comp_sub_iff`: invariance under space translations.
* `TauCeti.isWeakConservationLaw_add_smul_add_iff`: adding `a u + b` to the flux corresponds to
  the frame moving with speed `a`.
* `TauCeti.isWeakConservationLaw_comp_mul_iff`: invariance under the scaling `(t, x) ↦ (λ t, λ x)`.

## Provenance

Written for Tau Ceti; PDEAtlas has no counterpart for these statements.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {u₀ : ℝ → E}
  {u : ℝ → ℝ → E}

omit [NormedSpace ℝ E] in
/-- Measurability and essential boundedness of a solution on the half-plane pass to its
composition with a quasi-measure-preserving map of the half-plane. -/
private theorem regularity_comp {T : ℝ × ℝ → ℝ × ℝ}
    (hT : QuasiMeasurePreserving T ((volume.restrict (Ioi 0)).prod volume)
      ((volume.restrict (Ioi 0)).prod volume))
    (hm : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hb : ∃ M : ℝ, ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖u z.1 z.2‖ ≤ M) :
    AEStronglyMeasurable (fun z ↦ u (T z).1 (T z).2) ((volume.restrict (Ioi 0)).prod volume) ∧
      ∃ M : ℝ, ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖u (T z).1 (T z).2‖ ≤ M :=
  ⟨hm.comp_quasiMeasurePreserving hT, hb.imp fun _ h ↦ hT.ae h⟩

/-- Adding a function with integral zero does not change an integral, whether or not the other
summand is integrable. -/
private theorem integral_add_of_integral_eq_zero {g h : ℝ → E} (hh : Integrable h)
    (h0 : ∫ y, h y = 0) : ∫ y, (g y + h y) = ∫ y, g y := by
  by_cases hg : Integrable g
  · rw [integral_add hg hh, h0, add_zero]
  · rw [integral_undef hg,
      integral_undef fun h' ↦ hg ((h'.sub hh).congr (.of_forall fun y ↦ by simp))]

/-- On each time slice, the space derivative of a compactly supported `C¹` function, times a
constant vector, has integral zero. -/
private theorem integral_fderiv_snd_smul_eq_zero {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {t : ℝ} (hslice : Integrable fun x ↦ fderiv ℝ ψ (t, x) (0, 1))
    (b : E) : ∫ x, fderiv ℝ ψ (t, x) (0, 1) • b = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  rw [integral_smul_const, integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ hasDerivAt_slice_right ((hψ.differentiable one_ne_zero) (t, x))) hslice
    ((hψ.continuous.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
      (hψc.comp_prodMk_right t)), zero_smul]

/-- **Translation and the moving frame.** If `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` with
datum `u₀`, then `u(t, x - (c + a t))` is a weak solution of the conservation law with flux
`f(u) + a u + b` and datum `u₀(x - c)`. -/
theorem IsWeakConservationLaw.galilean (h : IsWeakConservationLaw f u₀ u) (a c : ℝ) (b : E) :
    IsWeakConservationLaw (fun w ↦ f w + a • w + b) (fun x ↦ u₀ (x - c))
      (fun t x ↦ u t (x - (c + a * t))) := by
  obtain ⟨h₀, hm, hb, hw⟩ := isWeakConservationLaw_iff.1 h
  have hT : MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.2 - (c + a * z.1)))
      ((volume.restrict (Ioi 0)).prod volume) ((volume.restrict (Ioi 0)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun t x ↦ x - (c + a * t)) (by fun_prop)
      (.of_forall fun t ↦ (measurePreserving_sub_right volume _).map_eq)
  have hreg := regularity_comp hT.quasiMeasurePreserving hm hb
  refine isWeakConservationLaw_iff.2 ⟨?_, hreg.1, hreg.2, fun φ hφ hφc ↦ ?_⟩
  · have hmap : (volume : Measure ℝ).map (Homeomorph.subRight c) = volume :=
      (measurePreserving_sub_right volume c).map_eq
    exact (locallyIntegrable_map_homeomorph (Homeomorph.subRight c)).1 (hmap.symm ▸ h₀)
  -- Pull `φ` back along the inverse map `S`.
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ +
      a • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + (c + a * p.1))
  have hS (p : ℝ × ℝ) : HasFDerivAt S L p :=
    (L.hasFDerivAt.add_const ((0 : ℝ), c)).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp [S, L]; ring)
  have hψ (p : ℝ × ℝ) : HasFDerivAt (φ ∘ S) ((fderiv ℝ φ (S p)).comp L) p :=
    ((hφ.differentiable one_ne_zero) (S p)).hasFDerivAt.comp p (hS p)
  have hψC : ContDiff ℝ 1 (φ ∘ S) := hφ.comp (by fun_prop)
  have hψc : HasCompactSupport (φ ∘ S) :=
    HasCompactSupport.intro (hφc.isCompact.image (f := fun z : ℝ × ℝ ↦ (z.1, z.2 - (c + a * z.1)))
      (by fun_prop)) fun p hp ↦ image_eq_zero_of_notMem_tsupport (f := φ) (x := S p) fun h ↦
        hp ⟨S p, h, by simp [S]⟩
  have hd₁ (p : ℝ × ℝ) : fderiv ℝ (φ ∘ S) p (1, 0) =
      fderiv ℝ φ (S p) (1, 0) + a * fderiv ℝ φ (S p) (0, 1) := by
    have hv : L (1, 0) = ((1 : ℝ), (0 : ℝ)) + a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [L]
    rw [(hψ p).fderiv, ContinuousLinearMap.comp_apply, hv, map_add, map_smul, smul_eq_mul]
  have hd₂ (p : ℝ × ℝ) : fderiv ℝ (φ ∘ S) p (0, 1) = fderiv ℝ φ (S p) (0, 1) := by
    simp [(hψ p).fderiv, L]
  rw [← hw (φ ∘ S) hψC hψc]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hslice : Integrable fun x ↦ fderiv ℝ (φ ∘ S) (t, x) (0, 1) :=
      ((hψC.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.comp
        (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
        ((hψc.fderiv_apply ℝ _).comp_prodMk_right t)
    rw [← integral_add_right_eq_self (μ := volume) _ (c + a * t)]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      (integral_add_of_integral_eq_zero (hslice.smul_const b)
        (integral_fderiv_snd_smul_eq_zero hψC hψc hslice b))
    simp only [hd₁, hd₂, S, add_sub_cancel_right]
    module
  · rw [← integral_add_right_eq_self (μ := volume) _ c]
    simp [S]

/-- **Invariance under space translations.** `u(t, x - c)` is a weak solution of
`∂ₜu + ∂ₓf(u) = 0` with datum `u₀(x - c)` exactly when `u` is one with datum `u₀`. -/
theorem isWeakConservationLaw_comp_sub_iff (c : ℝ) :
    IsWeakConservationLaw f (fun x ↦ u₀ (x - c)) (fun t x ↦ u t (x - c)) ↔
      IsWeakConservationLaw f u₀ u :=
  ⟨fun h ↦ by simpa using h.galilean 0 (-c) 0, fun h ↦ by simpa using h.galilean 0 c 0⟩

/-- **The moving frame.** `u(t, x - a t)` is a weak solution of the conservation law with flux
`f(u) + a u + b` exactly when `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0`, with the same datum. -/
theorem isWeakConservationLaw_add_smul_add_iff (a : ℝ) (b : E) :
    IsWeakConservationLaw (fun w ↦ f w + a • w + b) u₀ (fun t x ↦ u t (x - a * t)) ↔
      IsWeakConservationLaw f u₀ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using h.galilean a 0 b⟩
  have hf : (fun w ↦ f w + a • w + b + (-a) • w + -b) = f := by
    funext w
    module
  have hu : (fun t x ↦ u t (x - (0 + -a * t) - a * t)) = u := by
    funext t x
    ring_nf
  simpa only [hf, hu, sub_zero] using h.galilean (-a) 0 (-b)

/-- **Invariance under scaling.** For `r > 0`, if `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0`
with datum `u₀`, then `u(r t, r x)` is a weak solution with datum `u₀(r x)`. -/
theorem IsWeakConservationLaw.comp_mul (h : IsWeakConservationLaw f u₀ u) {r : ℝ} (hr : 0 < r) :
    IsWeakConservationLaw f (fun x ↦ u₀ (r * x)) (fun t x ↦ u (r * t) (r * x)) := by
  obtain ⟨h₀, hm, hb, hw⟩ := isWeakConservationLaw_iff.1 h
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hT : QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ (r * z.1, r * z.2))
      ((volume.restrict (Ioi 0)).prod volume) ((volume.restrict (Ioi 0)).prod volume) := by
    rw [hμ]
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    exact (Measure.quasiMeasurePreserving_smul volume hr.ne').restrict
      fun z hz ↦ ⟨mul_pos hr hz.1, mem_univ _⟩
  have hreg := regularity_comp hT hm hb
  refine isWeakConservationLaw_iff.2 ⟨h₀.comp_smul hr.ne', hreg.1, hreg.2, fun φ hφ hφc ↦ ?_⟩
  -- Pull `φ` back along `p ↦ r⁻¹ • p`.
  let ψ : ℝ × ℝ → ℝ := fun p ↦ φ (r⁻¹ • p)
  have hψ (p : ℝ × ℝ) : HasFDerivAt ψ ((fderiv ℝ φ (r⁻¹ • p)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp p
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.const_smul r⁻¹)
  have hψd (p v : ℝ × ℝ) : fderiv ℝ ψ p v = r⁻¹ * fderiv ℝ φ (r⁻¹ • p) v := by
    simp [(hψ p).fderiv]
  have hψC : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const_smul _)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.smulOfNeZero _
    (inv_ne_zero hr.ne'))
  set K : ℝ → ℝ → E := fun τ y ↦ fderiv ℝ ψ (τ, y) (1, 0) • u τ y +
    fderiv ℝ ψ (τ, y) (0, 1) • f (u τ y)
  have hpt (t x : ℝ) : r⁻¹ • ((r * t, r * x) : ℝ × ℝ) = (t, x) := by
    ext <;> simp [← mul_assoc, inv_mul_cancel₀ hr.ne']
  have hin (t : ℝ) : ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u (r * t) (r * x) +
      fderiv ℝ φ (t, x) (0, 1) • f (u (r * t) (r * x))) = ∫ y, K (r * t) y := by
    have hK (x : ℝ) : fderiv ℝ φ (t, x) (1, 0) • u (r * t) (r * x) +
        fderiv ℝ φ (t, x) (0, 1) • f (u (r * t) (r * x)) = r • K (r * t) (r * x) := by
      simp only [K, hψd, hpt, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    simp_rw [hK]
    rw [integral_smul, Measure.integral_comp_mul_left (K (r * t)) r, abs_inv, abs_of_pos hr,
      smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h₀' : ∫ x, φ (0, x) • u₀ (r * x) = r⁻¹ • ∫ y, ψ (0, y) • u₀ y := by
    have hx (x : ℝ) : φ (0, x) • u₀ (r * x) = (fun y ↦ ψ (0, y) • u₀ y) (r * x) := by
      simp [ψ, ← mul_assoc, inv_mul_cancel₀ hr.ne']
    simp_rw [hx]
    rw [Measure.integral_comp_mul_left (fun y ↦ ψ (0, y) • u₀ y) r, abs_inv, abs_of_pos hr]
  simp_rw [hin]
  rw [integral_comp_mul_left_Ioi (fun τ ↦ ∫ y, K τ y) 0 hr, mul_zero, h₀', ← smul_add,
    hw ψ hψC hψc, smul_zero]

/-- **Invariance under scaling.** For `r > 0`, `u(r t, r x)` is a weak solution of
`∂ₜu + ∂ₓf(u) = 0` with datum `u₀(r x)` exactly when `u` is one with datum `u₀`. -/
theorem isWeakConservationLaw_comp_mul_iff {r : ℝ} (hr : 0 < r) :
    IsWeakConservationLaw f (fun x ↦ u₀ (r * x)) (fun t x ↦ u (r * t) (r * x)) ↔
      IsWeakConservationLaw f u₀ u :=
  ⟨fun h ↦ by simpa [← mul_assoc, mul_inv_cancel₀ hr.ne'] using h.comp_mul (inv_pos.2 hr),
    fun h ↦ h.comp_mul hr⟩

end TauCeti
