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
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Bessel averages of matrix coefficients

A scalar matrix coefficient on `G` can be averaged along a homomorphism `j : S →* G`
against the inverse of an isometric action of `S`. For a right-invariant averaging measure,
the average is covariant under left translation along `j`. Absolute integrability of the
orbital translates and a uniform bound on their masses suffice to interchange the subgroup
average with an integrable reproducing right convolution kernel.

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

/-- Average the coefficient `c` based at `x` against the inverse of the isometric action `ρ`, using
the right invariant measure on the averaging group in applications. Where the integral diverges, or
if `E` is not complete, its value is `0` by convention. -/
noncomputable def besselAverage (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) : E :=
  ∫ s, c (x⁻¹ * j s * y) • ρ s⁻¹ v ∂ν

/-- The integral formula for the Bessel average at a point. -/
theorem besselAverage_def (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) :
    besselAverage ν j ρ c v x y = ∫ s, c (x⁻¹ * j s * y) • ρ s⁻¹ v ∂ν := (rfl)

/-- Scaling the coefficient scales the Bessel average by the same scalar. -/
theorem besselAverage_smul_coeff (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (a : ℂ) (c : G → ℂ) (v : E) (x y : G) :
    besselAverage ν j ρ (a • c) v x y = a • besselAverage ν j ρ c v x y := by
  simp only [besselAverage_def, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

/-- Scaling the input vector scales the Bessel average by the same scalar. -/
theorem besselAverage_smul_vector (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (a : ℂ) (c : G → ℂ) (v : E) (x y : G) :
    besselAverage ν j ρ c (a • v) x y = a • besselAverage ν j ρ c v x y := by
  simp only [besselAverage_def, map_smul, smul_comm (c _) a, integral_smul]

/-- The Bessel average of the zero coefficient is zero. -/
@[simp] theorem besselAverage_zero_coeff (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (v : E) (x y : G) : besselAverage ν j ρ 0 v x y = 0 := by
  simp [besselAverage_def]

/-- The Bessel average of the zero vector is zero. -/
@[simp] theorem besselAverage_zero_vector (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (x y : G) : besselAverage ν j ρ c 0 x y = 0 := by
  simp [besselAverage_def]

omit [MeasurableSpace S] in
private theorem norm_besselAverage_integrand (ρ : S →* E ≃ₗᵢ[ℂ] E) (s : S) (a : ℂ) (v : E) :
    ‖a • ρ s⁻¹ v‖ = ‖a‖ * ‖v‖ := by
  rw [norm_smul, LinearIsometryEquiv.norm_map]

/-- The norm of the average is at most the Bochner integral of the coefficient norm times the
norm of the vector. This bound uses Lean's total integral and does not assert integrability. -/
theorem norm_besselAverage_le (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) :
    ‖besselAverage ν j ρ c v x y‖ ≤ (∫ s, ‖c (x⁻¹ * j s * y)‖ ∂ν) * ‖v‖ := by
  rw [besselAverage_def, ← integral_mul_const]
  simpa only [norm_besselAverage_integrand] using
    norm_integral_le_integral_norm (μ := ν) (fun s ↦ c (x⁻¹ * j s * y) • ρ s⁻¹ v)

/-- The extended norm of the Bessel average is at most the lower Lebesgue integral of the extended
norm of the coefficient on the orbit, times that of the vector. -/
theorem eNorm_besselAverage_le (ν : Measure S) (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E)
    (c : G → ℂ) (v : E) (x y : G) :
    ‖besselAverage ν j ρ c v x y‖ₑ ≤ (∫⁻ s, ‖c (x⁻¹ * j s * y)‖ₑ ∂ν) * ‖v‖ₑ := by
  rw [besselAverage_def, ← lintegral_mul_const' _ _ eNorm_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun s ↦ ?_)
  rw [eNorm_smul, LinearIsometryEquiv.eNorm_map]

/-- For a right-invariant averaging measure `ν`, left translation by `j t` acts on the
Bessel average by `ρ t`. -/
@[simp] theorem besselAverage_mul [MeasurableMul S] (ν : Measure S) [Measure.IsMulRightInvariant ν]
    (j : S →* G) (ρ : S →* E ≃ₗᵢ[ℂ] E) (c : G → ℂ) (v : E) (x y : G) (t : S) :
    besselAverage ν j ρ c v x (j t * y) = ρ t (besselAverage ν j ρ c v x y) := by
  let f (s : S) := c (x⁻¹ * j s * (j t * y)) • ρ s⁻¹ v
  calc
    besselAverage ν j ρ c v x (j t * y) = ∫ s, f s ∂ν := besselAverage_def ..
    _ = ∫ s, f (s * t⁻¹) ∂ν := (integral_mul_right_eq_self (μ := ν) f t⁻¹).symm
    _ = ∫ s, ρ t (c (x⁻¹ * j s * y) • ρ s⁻¹ v) ∂ν := by
      congr with s
      simp only [f, map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_rev, inv_inv,
        LinearIsometryEquiv.coe_mul, Function.comp_apply, map_smul]
    _ = ρ t (besselAverage ν j ρ c v x y) := by
      rw [besselAverage_def, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv (ρ t),
        ContinuousLinearEquiv.integral_comp_comm]

variable {ν : Measure S} {j : S →* G} {ρ : S →* E ≃ₗᵢ[ℂ] E} {c : G → ℂ} {v : E}

/-- Absolute convergence of the orbital integral of `c` implies absolute convergence of
its vector-valued average. The orbit of the chosen vector need only be a.e. strongly measurable. -/
theorem integrable_besselAverage_integrand (x y : G)
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (h : Integrable (fun s ↦ c (x⁻¹ * j s * y)) ν) :
    Integrable (fun s ↦ c (x⁻¹ * j s * y) • ρ s⁻¹ v) ν := by
  exact h.smul_bdd ‖v‖ hv
    (Filter.Eventually.of_forall fun s ↦ (LinearIsometryEquiv.norm_map (ρ s⁻¹) v).le)

/-- The Bessel average is additive in the coefficient when both weighted orbits are integrable. -/
theorem besselAverage_add_coeff {c₁ c₂ : G → ℂ} (x y : G)
    (h₁ : Integrable (fun s ↦ c₁ (x⁻¹ * j s * y) • ρ s⁻¹ v) ν)
    (h₂ : Integrable (fun s ↦ c₂ (x⁻¹ * j s * y) • ρ s⁻¹ v) ν) :
    besselAverage ν j ρ (c₁ + c₂) v x y =
      besselAverage ν j ρ c₁ v x y + besselAverage ν j ρ c₂ v x y := by
  simpa only [besselAverage_def, Pi.add_apply, add_smul] using integral_add h₁ h₂

/-- The Bessel average is additive in the vector when both weighted orbits are integrable. -/
theorem besselAverage_add_vector {v₁ v₂ : E} (x y : G)
    (h₁ : Integrable (fun s ↦ c (x⁻¹ * j s * y) • ρ s⁻¹ v₁) ν)
    (h₂ : Integrable (fun s ↦ c (x⁻¹ * j s * y) • ρ s⁻¹ v₂) ν) :
    besselAverage ν j ρ c (v₁ + v₂) x y =
      besselAverage ν j ρ c v₁ x y + besselAverage ν j ρ c v₂ x y := by
  simpa only [besselAverage_def, map_add, smul_add] using integral_add h₁ h₂

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- For an s-finite measure `ν`, measurable `j` and `c`, and an a.e. strongly measurable orbit
`s ↦ ρ(s)⁻¹ v`, the Bessel average is strongly measurable in the ambient group variable. -/
theorem stronglyMeasurable_besselAverage [SFinite ν] (x : G) (hj : Measurable j) (hc : Measurable c)
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν) :
    StronglyMeasurable (besselAverage ν j ρ c v x) := by
  have harg : Measurable (fun p : S × G ↦ x⁻¹ * j p.1 * p.2) :=
    (measurable_const.mul (hj.comp measurable_fst)).mul measurable_snd
  have hF : StronglyMeasurable (fun p : S × G ↦ c (x⁻¹ * j p.1 * p.2) • hv.mk _ p.1) :=
    (hc.comp harg).stronglyMeasurable.smul (hv.stronglyMeasurable_mk.comp_measurable measurable_fst)
  convert hF.integral_prod_left' (μ := ν) using 1
  funext y
  rw [besselAverage_def]
  exact integral_congr_ae (hv.ae_eq_mk.mono fun s hs ↦ congrArg (c (x⁻¹ * j s * y) • ·) hs)

/-- If the measure `μq` unfolds along `j` to the left-invariant measure `μ`, then the Bessel average
of a `μ`-integrable coefficient is `μq`-integrable. Here `ν` is s-finite, `j` and the coefficient
are measurable, and the orbit `s ↦ ρ(s)⁻¹ v` is a.e. strongly measurable. -/
theorem integrable_besselAverage [SFinite ν] {μq μ : Measure G} [μ.IsMulLeftInvariant]
    (hunfold : MeasurePreserving (fun a : G × S ↦ j a.2 * a.1) (μq.prod ν) μ)
    (hj : Measurable j) (hc : Measurable c) (hcμ : Integrable c μ)
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν) (x : G) :
    Integrable (besselAverage ν j ρ c v x) μq := by
  have h := hunfold.integrable_comp_of_integrable (hcμ.comp_mul_left x⁻¹)
  refine (h.norm.integral_prod_left.mul_const ‖v‖).mono'
    (stronglyMeasurable_besselAverage x hj hc hv).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  simpa only [Function.comp_def, mul_assoc] using norm_besselAverage_le ν j ρ c v x y

/-- A reproducing right-convolution kernel reproduces the Bessel average at `y` if the orbital
translates at `y * g` are absolutely integrable for almost every `g` and their masses are
integrable against the kernel norm. The weight `e` is the kernel at the inverse argument. -/
theorem integral_smul_besselAverage_eq_of_integrable_mass [SFinite ν]
    (μ : Measure G) [SFinite μ] {e : G → ℂ} (x y : G)
    (hj : Measurable j) (hc : Measurable c) (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (he : AEStronglyMeasurable e μ)
    (horbit : ∀ᵐ g ∂μ, Integrable (fun s ↦ c (x⁻¹ * j s * (y * g))) ν)
    (hmass : Integrable (fun g ↦ ‖e g‖ * ∫ s, ‖c (x⁻¹ * j s * (y * g))‖ ∂ν) μ)
    (hrepro : ∀ z, (∫ g, e g * c (z * g) ∂μ) = c z) :
    (∫ g, e g • besselAverage ν j ρ c v x (y * g) ∂μ) = besselAverage ν j ρ c v x y := by
  by_cases hE : ¬CompleteSpace E
  · simp only [besselAverage_def, integral_of_not_completeSpace hE]
  have : CompleteSpace E := not_not.mp hE
  let F (g : G) (s : S) : E := (e g * c (x⁻¹ * j s * (y * g))) • ρ s⁻¹ v
  have hmeas : AEStronglyMeasurable (fun p : G × S ↦ F p.1 p.2) (μ.prod ν) := by
    have harg : Measurable (fun p : G × S ↦ x⁻¹ * j p.2 * (y * p.1)) :=
      (measurable_const.mul (hj.comp measurable_snd)).mul (measurable_const.mul measurable_fst)
    exact (he.comp_fst.mul (hc.comp harg).aestronglyMeasurable).smul hv.comp_snd
  have hF : Integrable (fun p : G × S ↦ F p.1 p.2) (μ.prod ν) := by
    apply (integrable_norm_iff hmeas).mp
    refine (integrable_and_integral_prod_le hmeas.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hmass.mul_const ‖v‖) ?_).1
    filter_upwards [horbit] with g hg
    refine ⟨?_, le_of_eq ?_⟩
    · simpa only [F, mul_smul] using
        ((integrable_besselAverage_integrand x (y * g) hv hg).fun_smul (e g)).norm
    · simp only [F, mul_smul, norm_smul (e g), norm_besselAverage_integrand,
        integral_const_mul, integral_mul_const, mul_assoc]
  calc
    _ = ∫ g, ∫ s, F g s ∂ν ∂μ := by simp only [F, besselAverage_def, mul_smul, integral_smul]
    _ = ∫ s, ∫ g, F g s ∂μ ∂ν := integral_integral_swap hF
    _ = _ := by
      rw [besselAverage_def]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simpa only [F, integral_smul_const, mul_assoc] using
        congrArg (fun a : ℂ ↦ a • ρ s⁻¹ v) (hrepro (x⁻¹ * j s * y))

/-- An integrable reproducing right-convolution kernel also reproduces the Bessel average when
all orbital translates of the coefficient are absolutely integrable with uniformly bounded
masses. The weight `e` is the kernel at the inverse argument. -/
theorem integral_smul_besselAverage_eq [SFinite ν]
    (μ : Measure G) [SFinite μ] {e : G → ℂ} (x y : G)
    (hj : Measurable j) (hc : Measurable c) (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (he : Integrable e μ) (horbit : ∀ z, Integrable (fun s ↦ c (x⁻¹ * j s * z)) ν)
    {C : ℝ} (hmass : ∀ z, (∫ s, ‖c (x⁻¹ * j s * z)‖ ∂ν) ≤ C)
    (hrepro : ∀ z, (∫ g, e g * c (z * g) ∂μ) = c z) :
    (∫ g, e g • besselAverage ν j ρ c v x (y * g) ∂μ) = besselAverage ν j ρ c v x y := by
  have harg : Measurable (fun p : S × G ↦ x⁻¹ * j p.1 * (y * p.2)) :=
    (measurable_const.mul (hj.comp measurable_fst)).mul (measurable_const.mul measurable_snd)
  have hmeas := (hc.comp harg).stronglyMeasurable.norm.integral_prod_left' (μ := ν)
  refine integral_smul_besselAverage_eq_of_integrable_mass μ x y hj hc hv he.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ horbit (y * g))
    ((he.norm.mul_const C).mono' (he.aestronglyMeasurable.norm.mul hmeas.aestronglyMeasurable) ?_)
    hrepro
  refine Filter.Eventually.of_forall fun g ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hmass _) (norm_nonneg _)

end TauCeti
