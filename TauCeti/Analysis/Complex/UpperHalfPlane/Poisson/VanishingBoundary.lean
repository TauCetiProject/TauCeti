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
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.VagueLimit

/-!
# Nonnegative harmonic functions vanishing on the real line

A nonnegative harmonic function on the upper half-plane `ℂ₊` that tends to `0` at every real point
is `c Im z` for some `c ≥ 0`
(`InnerProductSpace.HarmonicOnNhd.exists_eq_mul_im_of_tendsto_zero`): in its representation
`c Im + P[ν]` the measure `ν` is the vague limit of `u(x + iy) dx` as `y → 0⁺`, which is `0`.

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

/-- If `u` is continuous on `ℂ₊` and tends to `0` at every real point, then
`∫ φ(x) u(x + iy) dx → 0` as `y → 0⁺` for continuous compactly supported `φ`. -/
private theorem tendsto_integral_mul_zero {u : ℂ → ℝ} (hu : ContinuousOn u upperHalfPlaneSet)
    (h0 : ∀ x : ℝ, Tendsto u (𝓝[upperHalfPlaneSet] x) (𝓝 0)) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, φ x * u (x + y * I)) (𝓝[>] 0) (𝓝 0) := by
  classical
  -- `v` extends `u` by `0` to a continuous function on the closed half-plane
  set v : ℂ → ℝ := upperHalfPlaneSet.indicator u
  have hv : ContinuousOn v {z | 0 ≤ z.im} := by
    intro z hz
    rcases (show 0 ≤ z.im from hz).eq_or_lt with hz | hz
    · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [← hz])
      have hvz : v z = 0 := indicator_of_notMem (fun h : 0 < z.im ↦ h.ne hz) u
      rw [ContinuousWithinAt, hvz]
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      rw [hzx]
      exact (h0 z.re).if tendsto_const_nhds
    · have hzU := isOpen_upperHalfPlaneSet.mem_nhds hz
      exact ((hu.continuousAt hzU).congr
        ((eqOn_indicator (s := upperHalfPlaneSet) (f := u)).symm.eventuallyEq_of_mem hzU)
          ).continuousWithinAt
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ tsupport φ ×ˢ Icc (0 : ℝ) 1, ‖v (p.1 + p.2 * I)‖ ≤ M := by
    refine (hφc.isCompact.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ ↦ v (p.1 + p.2 * I)) (hv.comp (by fun_prop) fun p hp ↦ ?_)
    simpa using hp.2.1
  have hpt {y : ℝ} (hy : 0 < y) (x : ℝ) : (x : ℂ) + y * I ∈ upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have huv {y : ℝ} (hy : 0 < y) (x : ℝ) : u (x + y * I) = v (x + y * I) :=
    (indicator_of_mem (hpt hy x) u).symm
  suffices Tendsto (fun y : ℝ ↦ ∫ x : ℝ, φ x * u (x + y * I)) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) by
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖φ x‖ * M) ?_ ?_
    ((hφ.integrable_of_hasCompactSupport hφc).norm.mul_const M) (.of_forall fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hφ.mul (hu.comp_continuous (by fun_prop) (hpt hy))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ tsupport φ
    · rw [norm_mul, huv hy.1]
      gcongr
      exact hM (x, y) ⟨hx, hy.1.le, hy.2.le⟩
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · have h : Tendsto (fun y : ℝ ↦ (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[upperHalfPlaneSet] x) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy ↦ hpt hy x⟩
    simpa using ((h0 x).comp h).const_mul (φ x)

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
    have hcont : ContinuousOn u upperHalfPlaneSet := fun z hz ↦
      (hu z hz).1.continuousAt.continuousWithinAt
    rw [integral_zero_measure]
    exact tendsto_nhds_unique
      (tendsto_integral_mul_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hν hrep φ.continuous
        φ.hasCompactSupport)
      (tendsto_integral_mul_zero hcont h0 φ.continuous φ.hasCompactSupport)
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
