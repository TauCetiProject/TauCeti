/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot

import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.Support

/-!
# Invariances of weak solutions of conservation laws

The weak solutions of `∂ₜu + ∂ₓf(u) = 0` on `(0, ∞) × ℝ` with an initial datum, in the sense of
`TauCeti.IsWeakConservationLaw`, are invariant under the symmetries of the equation:

* translation in space: `u(t, x - c)` is a weak solution with datum `u₀(x - c)`;
* translation in time: `u(t + s, x)` is a weak solution with datum `u₀` exactly when `u`
  satisfies the weak formulation on `(s, ∞) × ℝ` with initial term evaluated at time `s`;
* the change to a frame moving with speed `a`, which adds `a u + b` to the flux:
  `u(t, x - a t)` is a weak solution for the flux `f(u) + a u + b`, with the same datum;
* the scaling `u(λ t, λ x)` for `λ > 0`, with datum `u₀(λ x)`.

Each is proved by pulling the test function back along the inverse transformation; the moving
frame turns `∂ₜφ` into `∂ₜφ + a ∂ₓφ`, and the constant `b` contributes the integral of `∂ₓφ`
over each time slice, which vanishes.

## Main statements

* `TauCeti.IsWeakConservationLaw.galilean`: the moving frame and the space translation together.
* `TauCeti.isWeakConservationLaw_comp_sub_iff`: invariance under space translations.
* `TauCeti.isWeakConservationLaw_comp_add_right_iff`: invariance under time translations.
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

/-- **Translation and the moving frame.** If `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` with
datum `u₀`, then `u(t, x - (c + a t))` is a weak solution of the conservation law with flux
`f(u) + a u + b` and datum `u₀(x - c)`. -/
theorem IsWeakConservationLaw.galilean (h : IsWeakConservationLaw f u₀ u) (a c : ℝ) (b : E) :
    IsWeakConservationLaw (fun w ↦ f w + a • w + b) (fun x ↦ u₀ (x - c))
      (fun t x ↦ u t (x - (c + a * t))) := by
  obtain ⟨h₀, hm, hb, hw⟩ := isWeakConservationLaw_iff.1 h
  have hqmp := ((MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ)))).skew_product
    (g := fun t x ↦ x - (c + a * t)) (by fun_prop)
    (.of_forall fun t ↦ (measurePreserving_sub_right volume _).map_eq)).quasiMeasurePreserving
  refine isWeakConservationLaw_iff.2
    ⟨?_, hm.comp_quasiMeasurePreserving hqmp, hb.imp fun _ h ↦ hqmp.ae h, fun φ hφ hφc ↦ ?_⟩
  · exact (locallyIntegrable_map_homeomorph (Homeomorph.subRight c)).1
      ((measurePreserving_sub_right volume c).map_eq.symm ▸ h₀)
  -- Pull `φ` back along the space translation and the shear.
  let φ₁ : ℝ × ℝ → ℝ := fun p ↦ φ (p.1, p.2 + c)
  let ψ : ℝ × ℝ → ℝ := fun w ↦ φ₁ (w.1, w.2 + (a • ContinuousLinearMap.id ℝ ℝ) w.1)
  have hψC : ContDiff ℝ 1 ψ := hφ.comp (by fun_prop)
  have hψc : HasCompactSupport ψ :=
    (hφc.comp_homeomorph ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight c))).comp_homeomorph
      ((ContinuousLinearEquiv.refl ℝ ℝ).skewProd (.refl ℝ ℝ)
        (a • ContinuousLinearMap.id ℝ ℝ)).toHomeomorph
  have hd₁ (p : ℝ × ℝ) : fderiv ℝ ψ p (1, 0) =
      fderiv ℝ φ (p.1, p.2 + (a * p.1 + c)) (1, 0) +
        a * fderiv ℝ φ (p.1, p.2 + (a * p.1 + c)) (0, 1) := by
    rw [fderiv_comp_skewProd_apply_mk_zero]
    simp only [φ₁, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      fderiv_comp_add_snd, add_assoc]
    rw [show ((0 : ℝ), a) = a • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
  have hd₂ (p : ℝ × ℝ) : fderiv ℝ ψ p (0, 1) = fderiv ℝ φ (p.1, p.2 + (a * p.1 + c)) (0, 1) := by
    rw [fderiv_comp_skewProd_apply_zero_mk]
    simp only [φ₁, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, fderiv_comp_add_snd,
      add_assoc]
  rw [← hw ψ hψC hψc]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hgbC : ContDiff ℝ 1 (fun x ↦ ψ (t, x) • b) :=
      (hψC.comp (contDiff_prodMk_right t)).smul contDiff_const
    have hgbc : HasCompactSupport (fun x ↦ ψ (t, x) • b) := (hψc.comp_prodMk_right t).smul_right
    have hgb_eq (x : ℝ) : fderiv ℝ (fun y ↦ ψ (t, y) • b) x 1 = fderiv ℝ ψ (t, x) (0, 1) • b :=
      ((hasDerivAt_slice_right (hψC.differentiable one_ne_zero (t, x))).smul_const b).deriv
    rw [← integral_add_right_eq_self (μ := volume) _ (a * t + c)]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      (integral_add_of_integral_eq_zero
        (by simpa only [hgb_eq] using
          integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hgbC hgbc 1)
        (by simpa only [hgb_eq] using
          integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hgbC hgbc 1))
    simp only [hd₁, hd₂, show x + (a * t + c) - (c + a * t) = x by ring]
    module
  · rw [← integral_add_right_eq_self (μ := volume) _ c]
    simp [ψ, φ₁]

/-- **Invariance under space translations.** `u(t, x - c)` is a weak solution of
`∂ₜu + ∂ₓf(u) = 0` with datum `u₀(x - c)` exactly when `u` is one with datum `u₀`. -/
theorem isWeakConservationLaw_comp_sub_iff (c : ℝ) :
    IsWeakConservationLaw f (fun x ↦ u₀ (x - c)) (fun t x ↦ u t (x - c)) ↔
      IsWeakConservationLaw f u₀ u :=
  ⟨fun h ↦ by simpa using h.galilean 0 (-c) 0, fun h ↦ by simpa using h.galilean 0 c 0⟩

/-- **Translation in time.** `u(t + s, x)` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` on
`(0, ∞) × ℝ` with datum `u₀` exactly when `u` satisfies the weak formulation on `(s, ∞) × ℝ`
with the initial term evaluated at time `s` and datum `u₀`. -/
theorem isWeakConservationLaw_comp_add_right_iff (s : ℝ) :
    IsWeakConservationLaw f u₀ (fun t x ↦ u (t + s) x) ↔
      LocallyIntegrable u₀ volume ∧
      AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi s)).prod volume) ∧
      (∃ M : ℝ, ∀ᵐ z ∂((volume.restrict (Ioi s)).prod volume), ‖u z.1 z.2‖ ≤ M) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ t in Ioi s, ∫ x,
          (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x))) +
          ∫ x, φ (s, x) • u₀ x = 0 := by
  have hmp (a c : ℝ) :
      MeasurePreserving (Prod.map (· + c) (id : ℝ → ℝ)) ((volume.restrict (Ioi a)).prod volume)
        ((volume.restrict (Ioi (a + c))).prod volume) := by
    have h1 := (measurePreserving_add_right volume c).restrict_preimage_emb
      (measurableEmbedding_addRight c) (Ioi (a + c))
    rw [preimage_add_const_Ioi, add_sub_cancel_right] at h1
    exact h1.prod (MeasurePreserving.id volume)
  have hint (φ : ℝ × ℝ → ℝ) :
      (∫ t in Ioi 0, ∫ x, (fderiv ℝ (fun p ↦ φ (p + (s, 0))) (t, x) (1, 0) • u (t + s) x +
          fderiv ℝ (fun p ↦ φ (p + (s, 0))) (t, x) (0, 1) • f (u (t + s) x))) +
        ∫ x, φ ((0, x) + (s, 0)) • u₀ x =
      (∫ t in Ioi s, ∫ x,
          (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x))) +
        ∫ x, φ (s, x) • u₀ x := by
    simp only [fderiv_comp_add_right, Prod.mk_add_mk, add_zero, zero_add]
    rw [TauCeti.integral_comp_add_right_Ioi
      (fun t ↦ ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x))) 0 s,
      zero_add]
  rw [isWeakConservationLaw_iff]
  constructor
  · rintro ⟨h₀, hm, hb, hw⟩
    have hq : QuasiMeasurePreserving (Prod.map (· + -s) (id : ℝ → ℝ))
        ((volume.restrict (Ioi s)).prod volume) ((volume.restrict (Ioi 0)).prod volume) := by
      simpa only [add_neg_cancel] using (hmp s (-s)).quasiMeasurePreserving
    refine ⟨h₀, ?_, ?_, fun φ hφ hφc ↦ ?_⟩
    · simpa only [Function.comp_def, Function.uncurry_def, Prod.map, id_eq, add_assoc,
        neg_add_cancel, add_zero] using hm.comp_quasiMeasurePreserving hq
    · exact hb.imp fun _ h ↦ by
        simpa only [Prod.map, id_eq, add_assoc, neg_add_cancel, add_zero] using hq.ae h
    · rw [← hint φ]
      exact hw (fun p ↦ φ (p + (s, 0))) (hφ.comp (contDiff_id.add contDiff_const))
        (hφc.comp_homeomorph (Homeomorph.addRight (s, 0)))
  · rintro ⟨h₀, hm, hb, hw⟩
    have hq : QuasiMeasurePreserving (Prod.map (· + s) (id : ℝ → ℝ))
        ((volume.restrict (Ioi 0)).prod volume) ((volume.restrict (Ioi s)).prod volume) := by
      simpa only [zero_add] using (hmp 0 s).quasiMeasurePreserving
    refine ⟨h₀, hm.comp_quasiMeasurePreserving hq, hb.imp fun _ h ↦ hq.ae h, fun φ hφ hφc ↦ ?_⟩
    let ψ : ℝ × ℝ → ℝ := fun p ↦ φ (p + (-s, 0))
    have h : (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u (t + s) x +
          fderiv ℝ φ (t, x) (0, 1) • f (u (t + s) x))) +
        ∫ x, φ (0, x) • u₀ x =
      (∫ t in Ioi s, ∫ x,
          (fderiv ℝ ψ (t, x) (1, 0) • u t x + fderiv ℝ ψ (t, x) (0, 1) • f (u t x))) +
        ∫ x, ψ (s, x) • u₀ x := by
      simpa [ψ, add_assoc, ← Prod.zero_eq_mk] using hint ψ
    rw [h]
    exact hw ψ (hφ.comp (contDiff_id.add contDiff_const))
      (hφc.comp_homeomorph (Homeomorph.addRight (-s, 0)))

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
  refine isWeakConservationLaw_iff.2
    ⟨h₀.comp_smul hr.ne', hm.comp_quasiMeasurePreserving hT, hb.imp fun _ h ↦ hT.ae h,
      fun φ hφ hφc ↦ ?_⟩
  -- Pull `φ` back along `p ↦ r⁻¹ • p`.
  let ψ : ℝ × ℝ → ℝ := fun p ↦ φ (r⁻¹ • p)
  have hψd (p v : ℝ × ℝ) : fderiv ℝ ψ p v = r⁻¹ * fderiv ℝ φ (r⁻¹ • p) v := by
    simp [ψ, fderiv_comp_smul]
  have hψC : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const_smul _)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.smulOfNeZero _
    (inv_ne_zero hr.ne'))
  set K : ℝ → ℝ → E := fun τ y ↦ fderiv ℝ ψ (τ, y) (1, 0) • u τ y +
    fderiv ℝ ψ (τ, y) (0, 1) • f (u τ y)
  have hpt (t x : ℝ) : r⁻¹ • ((r * t, r * x) : ℝ × ℝ) = (t, x) := by
    simpa only [Prod.smul_mk, smul_eq_mul] using inv_smul_smul₀ hr.ne' (t, x)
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
