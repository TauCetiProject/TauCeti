/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
public import TauCeti.MeasureTheory.Function.BoundedBorel.Phase
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Phase factorization of spectral integrals

For any measurable complex symbol, its modulus has the same full second-moment
domain. The bounded phase integral gives both left and right factorizations on
that domain. The right product has precisely this domain, not all of the
Hilbert space. Both phase projections are the spectral projection of the
nonzero set, which identifies its initial and final spaces.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Taking the modulus preserves the full natural domain of a spectral integral. -/
theorem spectralIntegral_norm_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral (fun x => (‖f x‖ : ℂ))
      (Complex.measurable_ofReal.comp hf.norm)).domain =
      (P.spectralIntegral f hf).domain := by
  ext x
  simp [P.mem_spectralIntegral_domain_iff, ← ofReal_norm, Complex.norm_real]

private theorem spectralIntegral_phase_mul_norm (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    P.spectralIntegral
      ((BoundedBorelFunction.phase hf : X → ℂ) * (fun x => (‖f x‖ : ℂ)))
      ((BoundedBorelFunction.phase hf).measurable.mul
        (Complex.measurable_ofReal.comp hf.norm)) = P.spectralIntegral f hf := by
  exact P.spectralIntegral_congr_ae
    ((BoundedBorelFunction.phase hf).measurable.mul
      (Complex.measurable_ofReal.comp hf.norm)) hf
    (Filter.Eventually.of_forall fun x =>
      congrFun (BoundedBorelFunction.phase_mul_norm hf) x)

private theorem spectralIntegral_norm_mul_phase (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    P.spectralIntegral
      ((fun x => (‖f x‖ : ℂ)) * (BoundedBorelFunction.phase hf : X → ℂ))
      ((Complex.measurable_ofReal.comp hf.norm).mul
        (BoundedBorelFunction.phase hf).measurable) = P.spectralIntegral f hf := by
  exact (P.spectralIntegral_congr_ae
    ((Complex.measurable_ofReal.comp hf.norm).mul
      (BoundedBorelFunction.phase hf).measurable)
    ((BoundedBorelFunction.phase hf).measurable.mul
      (Complex.measurable_ofReal.comp hf.norm))
    (Filter.Eventually.of_forall fun x =>
      mul_comm (‖f x‖ : ℂ) (BoundedBorelFunction.phase hf x))).trans
    (spectralIntegral_phase_mul_norm P hf)

/-- The natural domain of modulus after bounded phase is the original full domain. -/
theorem integral_phase_mem_spectralIntegral_norm_domain_iff (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (x : H) :
    P.integral (BoundedBorelFunction.phase hf) x ∈
      (P.spectralIntegral (fun t => (‖f t‖ : ℂ))
        (Complex.measurable_ofReal.comp hf.norm)).domain ↔
      x ∈ (P.spectralIntegral f hf).domain := by
  let u := BoundedBorelFunction.phase hf
  have hx : x ∈ (P.spectralIntegral u u.measurable).domain := by
    rw [P.spectralIntegral_coe_boundedBorelFunction u]
    trivial
  have hn : Measurable (fun t => (‖f t‖ : ℂ)) :=
    Complex.measurable_ofReal.comp hf.norm
  have h := P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    hn u.measurable ⟨x, hx⟩
  change P.spectralIntegral u u.measurable ⟨x, hx⟩ ∈
    (P.spectralIntegral (fun t => (‖f t‖ : ℂ)) hn).domain ↔
      x ∈ (P.spectralIntegral
        ((fun t => (‖f t‖ : ℂ)) * (u : X → ℂ)) (hn.mul u.measurable)).domain at h
  have hp := spectralIntegral_norm_mul_phase P hf
  rw [hp] at h
  have hv : P.spectralIntegral u u.measurable ⟨x, hx⟩ = P.integral u x :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
      (g := u) (x := x) u.measurable (Filter.Eventually.of_forall fun _ => rfl)
  simpa only [hv] using h

/-- Bounded phase after modulus recovers the original integral on its full domain. -/
theorem integral_phase_apply_spectralIntegral_norm_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (x : (P.spectralIntegral (fun t => (‖f t‖ : ℂ))
      (Complex.measurable_ofReal.comp hf.norm)).domain) :
    P.integral (BoundedBorelFunction.phase hf)
      (P.spectralIntegral (fun t => (‖f t‖ : ℂ))
        (Complex.measurable_ofReal.comp hf.norm) x) =
      P.spectralIntegral f hf
        ⟨x, (P.spectralIntegral_norm_domain hf) ▸ x.property⟩ := by
  let u := BoundedBorelFunction.phase hf
  have hb := P.spectralIntegral_coe_boundedBorelFunction u
  have hx : P.spectralIntegral (fun t => (‖f t‖ : ℂ))
      (Complex.measurable_ofReal.comp hf.norm) x ∈
      (P.spectralIntegral u u.measurable).domain := by rw [hb]; trivial
  have h := P.spectralIntegral_apply_spectralIntegral_apply u.measurable
    (Complex.measurable_ofReal.comp hf.norm) x hx
  have hp := spectralIntegral_phase_mul_norm P hf
  exact (LinearPMap.congr_fun hb hx (by trivial)).symm.trans
    (h.trans (LinearPMap.congr_fun hp _ _))

/-- Modulus after bounded phase recovers the original integral on the entire natural domain. -/
theorem spectralIntegral_norm_apply_integral_phase_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral (fun t => (‖f t‖ : ℂ))
      (Complex.measurable_ofReal.comp hf.norm)
      ⟨P.integral (BoundedBorelFunction.phase hf) x,
        (P.integral_phase_mem_spectralIntegral_norm_domain_iff hf x).2 x.property⟩ =
      P.spectralIntegral f hf x := by
  let u := BoundedBorelFunction.phase hf
  have hb := P.spectralIntegral_coe_boundedBorelFunction u
  have hx : (x : H) ∈ (P.spectralIntegral u u.measurable).domain := by rw [hb]; trivial
  have hv : P.spectralIntegral u u.measurable ⟨x, hx⟩ = P.integral u x :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
      (g := u) (x := (x : H)) u.measurable (Filter.Eventually.of_forall fun _ => rfl)
  have hn : Measurable (fun t => (‖f t‖ : ℂ)) :=
    Complex.measurable_ofReal.comp hf.norm
  have ha : P.spectralIntegral u u.measurable ⟨x, hx⟩ ∈
      (P.spectralIntegral (fun t => (‖f t‖ : ℂ))
        (Complex.measurable_ofReal.comp hf.norm)).domain := by
    rw [hv]
    exact (P.integral_phase_mem_spectralIntegral_norm_domain_iff hf x).2 x.property
  have h := P.spectralIntegral_apply_spectralIntegral_apply
    hn u.measurable ⟨x, hx⟩ ha
  have hp := spectralIntegral_norm_mul_phase P hf
  simpa only [hv] using h.trans (LinearPMap.congr_fun hp _ x.property)

/-- The initial phase projection is the spectral projection of the nonzero set. -/
theorem star_integral_phase_mul_integral_phase (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    star (P.integral (BoundedBorelFunction.phase hf)) *
      P.integral (BoundedBorelFunction.phase hf) =
      P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl := by
  have hZ : MeasurableSet {t | f t = 0} := hf (measurableSet_singleton 0)
  change star (P.integral (BoundedBorelFunction.phase hf)) *
    P.integral (BoundedBorelFunction.phase hf) = P.proj {t | f t = 0}ᶜ hZ.compl
  rw [← map_star, ← map_mul]
  exact (congrArg P.integral (BoundedBorelFunction.star_phase_mul_phase hf)).trans
    (P.integral_indicator hZ.compl)

/-- The final phase projection equals the same spectral projection of the nonzero set. -/
theorem integral_phase_mul_star_integral_phase (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    P.integral (BoundedBorelFunction.phase hf) *
      star (P.integral (BoundedBorelFunction.phase hf)) =
      P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl := by
  calc
    _ = P.integral (BoundedBorelFunction.phase hf *
        star (BoundedBorelFunction.phase hf)) := by rw [map_mul, map_star]
    _ = P.integral (star (BoundedBorelFunction.phase hf) *
        BoundedBorelFunction.phase hf) := congrArg P.integral (mul_comm _ _)
    _ = star (P.integral (BoundedBorelFunction.phase hf)) *
        P.integral (BoundedBorelFunction.phase hf) := by rw [map_mul, map_star]
    _ = _ := P.star_integral_phase_mul_integral_phase hf

/-- The bounded phase integral is a partial isometry. -/
theorem isPartialIsometry_integral_phase (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.integral (BoundedBorelFunction.phase hf)).IsPartialIsometry := by
  apply ContinuousLinearMap.isPartialIsometry_iff_starMul.2
  exact TauCeti.IsPartialIsometry.of_star_mul_self_eq
    (P.isStarProjection_proj _ (hf (measurableSet_singleton 0)).compl)
    (P.star_integral_phase_mul_integral_phase hf)

/-- The initial space of the phase integral is the range of the nonzero projection. -/
theorem orthogonal_ker_integral_phase (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.integral (BoundedBorelFunction.phase hf)).kerᗮ =
      (P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl).range := by
  have h := (P.isPartialIsometry_integral_phase hf).adjoint_comp_self_eq_starProjection
  have hp := P.star_integral_phase_mul_integral_phase hf
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at hp
  have hr := congrArg (fun A : H →L[ℂ] H => A.range) (h.symm.trans hp)
  simpa only [Submodule.range_starProjection] using hr

/-- The final space of the phase integral is the same range of the nonzero projection. -/
theorem closure_range_integral_phase (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.integral (BoundedBorelFunction.phase hf)).range.topologicalClosure =
      (P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl).range := by
  have h := (P.isPartialIsometry_integral_phase hf).comp_adjoint_eq_starProjection
  have hp := P.integral_phase_mul_star_integral_phase hf
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at hp
  have hr := congrArg (fun A : H →L[ℂ] H => A.range) (h.symm.trans hp)
  simpa only [Submodule.range_starProjection] using hr

end TauCeti.ProjValMeasure
