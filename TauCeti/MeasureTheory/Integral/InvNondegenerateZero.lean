/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local integrability of negative powers of `‖f‖` at nondegenerate zeros

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, and let `f` be a map from `E` to a real normed space `F`. If `f` vanishes at `x₀` and is
differentiable there with an injective derivative `L`, then `‖L h‖ ≥ m ‖h‖` for some `m > 0`, so
`‖f(x₀ + h)‖ ≥ (m / 2) ‖h‖` for small `h`, and for `0 ≤ α` the power `‖f‖^{−α}` is bounded near
`x₀` by a multiple of `‖x − x₀‖^{−α}`, which is integrable near `x₀` when `α < n`
(`TauCeti.integrableAtFilter_norm_rpow_neg_of_hasFDerivAt`). Consequently, for a continuous `f`
whose zeros all have injective derivatives, `‖f‖^{−α}` is locally integrable for `α < n`
(`TauCeti.locallyIntegrable_norm_rpow_neg_of_hasFDerivAt`). For `n ≥ 2` and a function `f : E → ℂ`
the case `α = 1` gives the local integrability of `1 / f`
(`TauCeti.integrableAtFilter_inv_of_hasFDerivAt`, `TauCeti.locallyIntegrable_inv_of_hasFDerivAt`).
Here `(f x)⁻¹ = 0` where `f x = 0`, and `‖f x‖^{−α} = 0` there if `α ≠ 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set Module
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **`‖f‖^{−α}` is integrable near a nondegenerate zero** for `α` below the dimension `n` of
`E`: if `f : E → F` vanishes at `x₀` and has an injective derivative there, then `‖f‖^{−α}` is
integrable on a neighbourhood of `x₀`. -/
theorem integrableAtFilter_norm_rpow_neg_of_hasFDerivAt {α : ℝ} (hα : α < finrank ℝ E) {f : E → F}
    {L : E →L[ℝ] F} {x₀ : E} (hf : HasFDerivAt f L x₀) (h0 : f x₀ = 0) (hL : Function.Injective L)
    (hmeas : AEStronglyMeasurable (fun x => ‖f x‖ ^ (-α)) μ) :
    IntegrableAtFilter (fun x => ‖f x‖ ^ (-α)) (𝓝 x₀) μ := by
  rcases le_or_gt α 0 with hα0 | hα0
  · exact (hf.continuousAt.norm.rpow_const (Or.inr (neg_nonneg.2 hα0))).integrableAtFilter
      ⟨univ, univ_mem, hmeas.restrict⟩ (μ.finiteAt_nhds x₀)
  -- A lower bound `‖L h‖ ≥ m ‖h‖`.
  obtain ⟨K, hK0, hK⟩ := (L : E →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hL)
  set m : ℝ := (K : ℝ)⁻¹
  have hm : 0 < m := inv_pos.2 (by exact_mod_cast hK0)
  have hLm (h : E) : m * ‖h‖ ≤ ‖L h‖ := by
    have := hK.le_mul_dist h 0
    simp only [dist_zero_right, ContinuousLinearMap.coe_coe, map_zero] at this
    rw [inv_mul_le_iff₀ (by exact_mod_cast hK0)]
    exact this
  -- Near `x₀`, `‖f x‖ ≥ (m / 2) ‖x − x₀‖`.
  have hlo := hf.isLittleO.def (half_pos hm)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hlo
  have hlower (y : E) (hy : y ∈ ball (0 : E) r) : m / 2 * ‖y‖ ≤ ‖f (x₀ + y)‖ := by
    have h := hball (x₀ + y) (by simpa [dist_eq_norm] using hy)
    simp only [h0, sub_zero, add_sub_cancel_left] at h
    have h2 := norm_sub_norm_le (L y) (L y - f (x₀ + y))
    rw [sub_sub_cancel] at h2
    have h3 : ‖L y - f (x₀ + y)‖ ≤ m / 2 * ‖y‖ := by rwa [norm_sub_rev]
    linarith [hLm y]
  -- Hence `‖f(x₀ + y)‖^{−α} ≤ (m / 2)^{−α} ‖y‖^{−α}` on the ball.
  have hdecay : ∀ y ∈ ball (0 : E) r,
      ‖‖f (x₀ + y)‖ ^ (-α)‖ ≤ (m / 2) ^ (-α) * ‖y‖ ^ (-α) := by
    intro y hy
    rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [h0]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hm) (norm_pos_iff.2 hy0)) (hlower y hy)
      (neg_nonpos.2 hα0.le)
  have hmp : MeasurePreserving (x₀ + ·) μ μ := measurePreserving_add_left μ x₀
  have hint : IntegrableOn (fun y => ‖f (x₀ + y)‖ ^ (-α)) (ball 0 r) μ := by
    refine integrableOn_ball_of_norm_le_rpow (Nat.cast_pos.1 (hα0.trans hα)) hα
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hdecay)) ?_
    exact hmeas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hpre : (x₀ + ·) ⁻¹' ball x₀ r = ball (0 : E) r := by
    ext y
    simp [dist_eq_norm]
  refine ⟨ball x₀ r, ball_mem_nhds x₀ hr, ?_⟩
  rw [← hmp.integrableOn_comp_preimage (MeasurableEquiv.addLeft x₀).measurableEmbedding, hpre]
  exact hint

/-- **`‖f‖^{−α}` is locally integrable when every zero is nondegenerate**, for `α` below the
dimension of `E`: if `f : E → F` is continuous and has an injective derivative at each of its
zeros, then `‖f‖^{−α}` is locally integrable. -/
theorem locallyIntegrable_norm_rpow_neg_of_hasFDerivAt {α : ℝ} (hα : α < finrank ℝ E) {f : E → F}
    (hf : Continuous f)
    (hzero : ∀ x, f x = 0 → ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ Function.Injective L) :
    LocallyIntegrable (fun x => ‖f x‖ ^ (-α)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => ‖f x‖ ^ (-α)) μ :=
    (hf.norm.measurable.pow_const _).aestronglyMeasurable
  intro x
  by_cases hx : f x = 0
  · obtain ⟨L, hL, hinj⟩ := hzero x hx
    exact integrableAtFilter_norm_rpow_neg_of_hasFDerivAt hα hL hx hinj hmeas
  · exact (hf.continuousAt.norm.rpow_const (Or.inl (norm_ne_zero_iff.2 hx))).integrableAtFilter
      ⟨univ, univ_mem, hmeas.restrict⟩ (μ.finiteAt_nhds x)

/-- **`1 / f` is integrable near a nondegenerate zero.** In dimension `n ≥ 2`, if `f : E → ℂ`
vanishes at `x₀` and has an injective real derivative there, then `1 / f` is integrable on a
neighbourhood of `x₀`. -/
theorem integrableAtFilter_inv_of_hasFDerivAt (hE : 2 ≤ finrank ℝ E) {f : E → ℂ}
    {L : E →L[ℝ] ℂ} {x₀ : E} (hf : HasFDerivAt f L x₀) (h0 : f x₀ = 0) (hL : Function.Injective L)
    (hmeas : AEStronglyMeasurable (fun x => (f x)⁻¹) μ) :
    IntegrableAtFilter (fun x => (f x)⁻¹) (𝓝 x₀) μ := by
  have hrpow : (fun x => ‖f x‖ ^ (-(1 : ℝ))) = fun x => ‖(f x)⁻¹‖ := by
    simp [Real.rpow_neg_one]
  obtain ⟨s, hs, hint⟩ := integrableAtFilter_norm_rpow_neg_of_hasFDerivAt (α := 1)
    (by exact_mod_cast hE) hf h0 hL (hrpow ▸ hmeas.norm)
  rw [hrpow] at hint
  exact ⟨s, hs, (integrable_norm_iff hmeas.restrict).1 hint⟩

/-- **`1 / f` is locally integrable when every zero is nondegenerate.** In dimension `n ≥ 2`, if
`f : E → ℂ` is continuous and has an injective real derivative at each of its zeros, then `1 / f`
is locally integrable. -/
theorem locallyIntegrable_inv_of_hasFDerivAt (hE : 2 ≤ finrank ℝ E) {f : E → ℂ}
    (hf : Continuous f)
    (hzero : ∀ x, f x = 0 → ∃ L : E →L[ℝ] ℂ, HasFDerivAt f L x ∧ Function.Injective L) :
    LocallyIntegrable (fun x => (f x)⁻¹) μ := by
  have h := locallyIntegrable_norm_rpow_neg_of_hasFDerivAt (μ := μ) (α := 1)
    (by exact_mod_cast hE) hf hzero
  refine h.mono hf.measurable.inv.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp [Real.rpow_neg_one]

end TauCeti
