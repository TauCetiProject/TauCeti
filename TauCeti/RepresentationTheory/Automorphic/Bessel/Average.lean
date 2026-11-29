/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bessel averages of matrix coefficients

A scalar matrix coefficient on `G` can be averaged along a homomorphism `j : S →* G`
against the inverse of a unitary action of `S`. The average is covariant for left
translation along `j`. An absolute orbital mass bound gives boundedness and justifies
interchanging the subgroup average with a reproducing right convolution. In the Bessel
model the action restricts to the Bessel character on the unipotent subgroup and to
the specified type on the compact factor.

The normalization and the change of variables follow `New.DiscreteSeries.besselAverage` and
`New.DiscreteSeries.convolve_besselAverage` in `New/Spanning/Bessel/Average.lean` and
`New/Spanning/Bessel/LargeFunction.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open MeasureTheory

namespace TauCeti

variable {G S E : Type*} [Group G] [Group S] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Average the coefficient `c` based at `x` against the inverse of the isometric action `ρ`,
using the right invariant measure on the averaging group in applications. -/
noncomputable def besselAverage (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) : E :=
  ∫ s, c (x⁻¹ * j s * y) • ρ s⁻¹ v ∂ν

/-- The integral formula for the Bessel average at a point. -/
theorem besselAverage_def (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) :
    besselAverage ν j ρ c v x y = ∫ s, c (x⁻¹ * j s * y) • ρ s⁻¹ v ∂ν := (rfl)

/-- The norm of the average is at most the absolute orbital mass times the norm of the vector. -/
theorem norm_besselAverage_le (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) :
    ‖besselAverage ν j ρ c v x y‖ ≤ (∫ s, ‖c (x⁻¹ * j s * y)‖ ∂ν) * ‖v‖ := by
  rw [besselAverage_def, ← integral_mul_const]
  simpa only [norm_smul, LinearIsometryEquiv.norm_map] using
    norm_integral_le_integral_norm (μ := ν) (fun s ↦ c (x⁻¹ * j s * y) • ρ s⁻¹ v)

/-- Left translation by `j t` acts on the Bessel average by `ρ t`. Right invariance of `ν`
is used to replace the integration variable `s` by `s * t`. -/
@[simp] theorem besselAverage_mul [MeasurableMul S] (ν : Measure S) [Measure.IsMulRightInvariant ν]
    (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E) (c : G → ℂ) (v : E) (x y : G) (t : S) :
    besselAverage ν j ρ c v x (j t * y) = ρ t (besselAverage ν j ρ c v x y) := by
  let F (s : S) := c (x⁻¹ * j s * y) • ρ s⁻¹ v
  calc
    _ = ∫ s, ρ t (F (s * t)) ∂ν := by
      rw [besselAverage_def]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun s ↦ ?_
      have hmul : ρ t * ρ (s * t)⁻¹ = ρ s⁻¹ := by rw [← map_mul]; simp
      have hρ : ρ t (ρ (s * t)⁻¹ v) = ρ s⁻¹ v := by
        simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply] using
          DFunLike.congr_fun hmul v
      simp only [F, map_smul, hρ, map_mul, mul_assoc]
    _ = ∫ s, ρ t (F s) ∂ν := integral_mul_right_eq_self (μ := ν) (fun s ↦ ρ t (F s)) t
    _ = _ := by
      simpa only [besselAverage_def, F, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        (ρ t).toContinuousLinearEquiv.integral_comp_comm (μ := ν) F

variable {ν : Measure S} {j : S →* G} {ρ : S →* E ≃ₗᵢ[ℂ] E} {c : G → ℂ} {v : E}

/-- Absolute convergence of the orbital integral of `c` implies absolute convergence of
its vector-valued average. Only the orbit of the chosen vector needs to be measurable. -/
theorem integrable_besselAverage_integrand (x y : G)
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (h : Integrable (fun s ↦ c (x⁻¹ * j s * y)) ν) :
    Integrable (fun s ↦ c (x⁻¹ * j s * y) • ρ s⁻¹ v) ν := by
  exact (h.norm.mul_const ‖v‖).mono' (h.aestronglyMeasurable.smul hv)
    (Filter.Eventually.of_forall fun _ ↦ by simp [norm_smul])

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- The Bessel average is strongly measurable in the ambient group variable. -/
theorem stronglyMeasurable_besselAverage [SFinite ν] (x : G) (hj : Measurable j) (hc : Measurable c)
    (hv : StronglyMeasurable fun s : S ↦ ρ s⁻¹ v) :
    StronglyMeasurable (besselAverage ν j ρ c v x) := by
  have harg : Measurable (fun p : S × G ↦ x⁻¹ * j p.1 * p.2) :=
    (measurable_const.mul (hj.comp measurable_fst)).mul measurable_snd
  have hF : StronglyMeasurable (fun p : S × G ↦ c (x⁻¹ * j p.1 * p.2) • ρ p.1⁻¹ v) :=
    (hc.comp harg).stronglyMeasurable.smul (hv.comp_measurable measurable_fst)
  rw [funext (besselAverage_def ν j ρ c v x)]
  exact hF.integral_prod_left' (μ := ν)

/-- An integrable right-convolution kernel which reproduces `c` also reproduces its Bessel
average, if the translates of `c` have uniformly bounded absolute orbital mass. The weight
`e` in this formula is the kernel evaluated at the inverse of the convolution variable. -/
theorem integral_smul_besselAverage_eq [SFinite ν]
    (μ : Measure G) [SFinite μ] {e : G → ℂ} (x y : G)
    (hj : Measurable j) (hc : Measurable c) (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (he : Integrable e μ) (horbit : ∀ z, Integrable (fun s ↦ c (x⁻¹ * j s * z)) ν)
    {C : ℝ} (hmass : ∀ z, (∫ s, ‖c (x⁻¹ * j s * z)‖ ∂ν) ≤ C)
    (hrepro : ∀ z, (∫ g, e g * c (z * g) ∂μ) = c z) :
    (∫ g, e g • besselAverage ν j ρ c v x (y * g) ∂μ) = besselAverage ν j ρ c v x y := by
  by_cases hE : ¬CompleteSpace E
  · simp only [besselAverage_def, integral_of_not_completeSpace hE]
  have : CompleteSpace E := not_not.mp hE
  let F (s : S) (g : G) : E := (e g * c (x⁻¹ * j s * (y * g))) • ρ s⁻¹ v
  have hmeas : AEStronglyMeasurable (fun p : S × G ↦ F p.1 p.2) (ν.prod μ) := by
    have harg : Measurable (fun p : S × G ↦ x⁻¹ * j p.1 * (y * p.2)) :=
      (measurable_const.mul (hj.comp measurable_fst)).mul (measurable_const.mul measurable_snd)
    exact (he.aestronglyMeasurable.comp_snd.mul (hc.comp harg).aestronglyMeasurable).smul
      hv.comp_fst
  have hF : Integrable (fun p : S × G ↦ F p.1 p.2) (ν.prod μ) := by
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun g ↦ ?_, ?_⟩
    · simpa only [F, mul_smul] using
        (integrable_besselAverage_integrand x (y * g) hv (horbit _)).fun_smul (e g)
    · refine (he.norm.mul_const (C * ‖v‖)).mono' hmeas.prod_swap.norm.integral_prod_right' ?_
      refine Filter.Eventually.of_forall fun g ↦ ?_
      have hnonneg : 0 ≤ ∫ s, ‖c (x⁻¹ * j s * (y * g))‖ ∂ν :=
        integral_nonneg fun _ ↦ norm_nonneg _
      simp only [F, norm_smul, LinearIsometryEquiv.norm_map, norm_mul, integral_mul_const,
        integral_const_mul, Real.norm_of_nonneg (norm_nonneg (e g)),
        Real.norm_of_nonneg (norm_nonneg v), Real.norm_of_nonneg hnonneg]
      calc
        (‖e g‖ * ∫ s, ‖c (x⁻¹ * j s * (y * g))‖ ∂ν) * ‖v‖ ≤ (‖e g‖ * C) * ‖v‖ := by
          gcongr
          exact hmass _
        _ = ‖e g‖ * (C * ‖v‖) := mul_assoc ..
  calc
    _ = ∫ g, ∫ s, F s g ∂ν ∂μ := by simp only [F, besselAverage_def, mul_smul, integral_smul]
    _ = ∫ s, ∫ g, F s g ∂μ ∂ν := integral_integral_swap hF.swap
    _ = _ := by
      rw [besselAverage_def]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simpa only [F, integral_smul_const, mul_assoc] using
        congrArg (fun a : ℂ ↦ a • ρ s⁻¹ v) (hrepro (x⁻¹ * j s * y))

end TauCeti
