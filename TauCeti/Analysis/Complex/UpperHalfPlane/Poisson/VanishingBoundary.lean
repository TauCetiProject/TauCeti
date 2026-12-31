/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.UpperHalfPlane.BoundaryIntegral
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.VagueLimit

/-!
# Nonnegative harmonic functions vanishing on the real line

A nonnegative harmonic function on the upper half-plane `ℂ₊` that tends to `0` at every real point
is `c Im z` for some `c ≥ 0`
(`InnerProductSpace.HarmonicOnNhd.exists_eq_mul_im_of_tendsto_zero`): in its representation
`c Im + P[ν]` the measure `ν` is the vague limit of `u(x + iy) dx` as `y → 0⁺`, which is `0`
(`ContinuousOn.tendsto_integral_smul_add_mul_I`).

Consequently a holomorphic function `φ` without zeros on `ℂ₊`, with `|φ| ≤ 1` there and `|φ| → 1` at
every real point, is `α e^{icz}` with `|α| = 1` and `c ≥ 0`
(`DifferentiableOn.exists_eqOn_const_mul_cexp_of_tendsto_norm`).

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter I, §3.
-/

public section

open Complex Filter MeasureTheory Set Topology InnerProductSpace
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace TauCeti

/-- **Nonnegative harmonic functions vanishing on the real line**: if `u` is harmonic and
nonnegative on the upper half-plane and tends to `0` at every real point, then `u(z) = c Im z` with
`c ≥ 0`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.exists_eq_mul_im_of_tendsto_zero {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u upperHalfPlaneSet) (hpos : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z)
    (h0 : ∀ x : ℝ, Tendsto u (𝓝[upperHalfPlaneSet] x) (𝓝 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ upperHalfPlaneSet, u z = c * z.im := by
  obtain ⟨c, ν, hc, hν, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hu hpos
  have := hν.isFiniteMeasureOnCompacts
  have hν0 : ν = 0 := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    have hlim := hu.continuousOn.tendsto_integral_smul_add_mul_I (g := fun _ ↦ 0) h0 φ.continuous
      φ.hasCompactSupport
    simp only [smul_eq_mul, mul_zero, integral_zero] at hlim
    rw [integral_zero_measure]
    exact tendsto_nhds_unique
      (tendsto_integral_mul_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hν hrep φ.continuous
        φ.hasCompactSupport) hlim
  exact ⟨c, hc, fun z hz ↦ by simp [hrep z hz, hν0, upperHalfPlanePoissonIntegral_def]⟩

/-- **Zero-free functions of modulus `1` on the real line**: if `φ` is holomorphic without zeros on
the upper half-plane, `|φ| ≤ 1` there and `|φ| → 1` at every real point, then `φ(z) = α e^{icz}`
with `|α| = 1` and `c ≥ 0`. -/
theorem _root_.DifferentiableOn.exists_eqOn_const_mul_cexp_of_tendsto_norm {φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ φ upperHalfPlaneSet) (hne : ∀ z ∈ upperHalfPlaneSet, φ z ≠ 0)
    (hb : ∀ z ∈ upperHalfPlaneSet, ‖φ z‖ ≤ 1)
    (h1 : ∀ x : ℝ, Tendsto (fun z ↦ ‖φ z‖) (𝓝[upperHalfPlaneSet] x) (𝓝 1)) :
    ∃ (α : ℂ) (c : ℝ), ‖α‖ = 1 ∧ 0 ≤ c ∧
      EqOn φ (fun z ↦ α * cexp (I * c * z)) upperHalfPlaneSet := by
  have hlog : HarmonicOnNhd (fun z ↦ -Real.log ‖φ z‖) upperHalfPlaneSet := fun z hz ↦
    ((hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).harmonicAt_log_norm (hne z hz)).neg
  obtain ⟨c, hc, hrep⟩ := hlog.exists_eq_mul_im_of_tendsto_zero
    (fun z hz ↦ neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (hb z hz))) fun x ↦ by
      simpa using ((h1 x).log one_ne_zero).neg
  -- `φ e^{-icz}` has modulus `1`, so it is constant by the maximum principle
  set g : ℂ → ℂ := fun z ↦ φ z * cexp (-(I * c * z))
  have hg : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ = 1 := fun z hz ↦ by
    have h2 : ‖cexp (-(I * c * z))‖ = Real.exp (c * z.im) := by simp [norm_exp]
    rw [norm_mul, h2, ← hrep z hz, Real.exp_neg, Real.exp_log (norm_pos_iff.2 (hne z hz))]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne z hz))
  have hI : I ∈ upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
  have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_halfSpace_im_gt 0).isPreconnected
    isOpen_upperHalfPlaneSet (hd.mul (by fun_prop : DifferentiableOn ℂ
      (fun z ↦ cexp (-(I * c * z))) upperHalfPlaneSet)) hI
    fun z hz ↦ ((hg z hz).trans (hg I hI).symm).le
  refine ⟨g I, c, hg I hI, hc, fun z hz ↦ ?_⟩
  have h3 : φ z * cexp (-(I * c * z)) = g I := hconst hz
  dsimp only
  rw [← h3, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

end TauCeti
