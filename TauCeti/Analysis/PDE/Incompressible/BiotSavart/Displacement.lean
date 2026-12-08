/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Lagrangian
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Velocities of vorticities carried by nearby area-preserving maps

Let `φ₁` and `φ₂` be area-preserving maps of an oriented Euclidean plane that carry a vorticity
`ω₀` to vorticities `ω₁` and `ω₂`, `ωᵢ ∘ φᵢ = ω₀`, bounded in `L¹` by `A` and in `L^∞` by `M`. If
the two maps differ by at most `δ` at every point, the Biot–Savart velocities `uᵢ = ωᵢ ⋆ K` differ
by at most `7 (A + M) ℓ(δ)` at every point, with the log-Lipschitz modulus
`ℓ(r) = r (1 + log⁺ r⁻¹)` (`Orientation.norm_convolution_biotSavartKernel_sub_le_of_dist_le`).

In Lagrangian coordinates `uᵢ p = ∫ ω₀ x K (p - φᵢ x) dx`
(`Orientation.convolution_biotSavartKernel_eq_integral_comp`), so the difference is bounded by
`∫ |ω₀ x| ‖K (p - φ₁ x) - K (p - φ₂ x)‖ dx`
(`Orientation.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le`). Where `φ₁ x` lies
within `2δ` of `p`, both kernels are integrated separately, in Eulerian coordinates for `ω₁` and
for `ω₂`; elsewhere the two kernels differ by at most `δ / (π ‖p - φ₁ x‖²)`, which is integrated
in Eulerian coordinates for `ω₁` over an annulus and its exterior, as for the log-Lipschitz bound
of a single velocity (`Orientation.integral_norm_mul_norm_biotSavartKernel_sub_le`).

This is the estimate that makes the iteration of flows in Yudovich's existence theorem converge
uniformly: the mean-distance estimate behind uniqueness
(`Orientation.lintegral_enorm_mul_edist_convolution_biotSavartKernel_le`) controls the
trajectories only on the support of `ω₀`.

## References

* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer (1994), Chapter 2, Lemma 3.1.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), §8.2.
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Set Real
open scoped Convolution ENNReal

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω ω₀ ω₁ ω₂ : E → ℝ} {φ₁ φ₂ : E → E} {A M δ : ℝ}

/-- Near the pole: `∫ |ω z| 1_{‖y - z‖ < R} ‖K (y - z)‖ dz ≤ M R`. -/
private lemma lintegral_enorm_mul_indicator_ball_le (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (y : E) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫⁻ z, ‖ω z‖ₑ * (ball y R).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z ≤
      ENNReal.ofReal (M * R) := by
  rw [show (∫⁻ z, ‖ω z‖ₑ * (ball y R).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z) =
      ∫⁻ z in ball y R, ‖ω z‖ₑ * ‖o.biotSavartKernel (y - z)‖ₑ by
    rw [← lintegral_indicator measurableSet_ball]
    simp only [indicator_mul_right]]
  calc ∫⁻ z in ball y R, ‖ω z‖ₑ * ‖o.biotSavartKernel (y - z)‖ₑ
      ≤ ∫⁻ z in ball y R, ENNReal.ofReal M * ‖o.biotSavartKernel (y - z)‖ₑ := by
        refine lintegral_mono_ae (ae_restrict_of_ae (hM.mono fun z hz ↦ ?_))
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hz
    _ = ENNReal.ofReal M * ENNReal.ofReal (∫ z in ball y R, ‖o.biotSavartKernel (y - z)‖) := by
        rw [lintegral_const_mul _ (by fun_prop),
          ofReal_integral_norm_eq_lintegral_eNorm (o.integrableOn_biotSavartKernel_sub_ball y R)]
    _ = ENNReal.ofReal (M * R) := by
        rw [o.integral_norm_biotSavartKernel_sub_ball y hR, ENNReal.ofReal_mul' hR]

omit [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] in
/-- The logarithm of the ratio of the radii of the annulus `2δ < ‖y - z‖ < max 1 (2δ)` is at
most `log⁺ (1 / δ)`. -/
private lemma log_max_one_div_le_posLog_inv {r : ℝ} (hr : 0 < r) :
    Real.log (max 1 (2 * r) / (2 * r)) ≤ log⁺ r⁻¹ := by
  rw [Real.posLog_eq_log_max_one (inv_nonneg.2 hr.le)]
  refine Real.log_le_log (by positivity) ?_
  rcases le_total 1 (2 * r) with h | h
  · rw [max_eq_right h, div_self (by positivity)]
    exact le_max_left _ _
  · rw [max_eq_left h]
    refine le_max_of_le_right ?_
    rw [one_div, inv_le_inv₀ (by positivity) hr]
    linarith

/-- On the annulus `2δ < ‖y - z‖ < ρ`:
`∫ |ω z| δ / (π ‖y - z‖²) dz ≤ 2 M δ log (ρ / (2δ))`. -/
private lemma lintegral_annulus_le (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (y : E) (hδ : 0 < δ) {ρ : ℝ}
    (hρ : 2 * δ ≤ ρ) :
    ∫⁻ z in ball y ρ \ closedBall y (2 * δ),
        ‖ω z‖ₑ * ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * M * δ * Real.log (ρ / (2 * δ))) := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hg := TauCeti.integrableOn_annulus_norm_sub_rpow (mu := volume) (-2) y
    (by positivity : 0 < 2 * δ) ρ
  simp only [Real.rpow_neg (norm_nonneg _), Real.rpow_two] at hg
  replace hg := hg.const_mul (M * (δ / π))
  have hint := TauCeti.integral_annulus_norm_sub_rpow_neg_finrank (mu := volume) y
    (by positivity : 0 < 2 * δ) hρ
  simp only [hfin, Real.rpow_neg (norm_nonneg _), Nat.cast_ofNat, Real.rpow_two,
    TauCeti.volume_real_ball_of_finrank_eq_two hfin 0 zero_le_one] at hint
  calc ∫⁻ z in ball y ρ \ closedBall y (2 * δ), ‖ω z‖ₑ * ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))
      ≤ ∫⁻ z in ball y ρ \ closedBall y (2 * δ),
          ENNReal.ofReal (M * (δ / π) * (‖y - z‖ ^ 2)⁻¹) := by
        refine lintegral_mono_ae (ae_restrict_of_ae (hM.mono fun z hz ↦ ?_))
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, div_mul_eq_mul_div, mul_comm π, ← div_div, div_eq_mul_inv _ (‖y - z‖ ^ 2)]
        gcongr
    _ = ENNReal.ofReal (2 * M * δ * Real.log (ρ / (2 * δ))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_restrict_of_ae (hM.mono fun z hz ↦
          by have := (norm_nonneg _).trans hz; positivity)), integral_const_mul, hint]
        congr 1
        field_simp

/-- Away from the pole: `∫ |ω z| 1_{‖y - z‖ > 2δ} δ / (π ‖y - z‖²) dz ≤ 2 M δ log⁺ δ⁻¹ + δ A / π`.
-/
private lemma lintegral_enorm_mul_indicator_far_le (hω : Integrable ω) (hA : ∫ z, ‖ω z‖ ≤ A)
    (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (y : E) (hδ : 0 < δ) :
    ∫⁻ z, ‖ω z‖ₑ * (closedBall y (2 * δ))ᶜ.indicator
        (fun z ↦ ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))) z ≤
      ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) := by
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM
  set ρ := max 1 (2 * δ)
  set f : E → ℝ≥0∞ := fun z ↦ ‖ω z‖ₑ * ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))
  have hset : (closedBall y (2 * δ))ᶜ ∩ ball y ρ = ball y ρ \ closedBall y (2 * δ) := by
    rw [inter_comm, sdiff_eq]
  rw [show (∫⁻ z, ‖ω z‖ₑ * (closedBall y (2 * δ))ᶜ.indicator
      (fun z ↦ ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))) z) = ∫⁻ z in (closedBall y (2 * δ))ᶜ, f z by
    rw [← lintegral_indicator measurableSet_closedBall.compl]
    simp only [f, indicator_mul_right],
    ← lintegral_inter_add_sdiff f _ measurableSet_ball, hset]
  have h₁ : ∫⁻ z in ball y ρ \ closedBall y (2 * δ), f z ≤
      ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹) :=
    (lintegral_annulus_le hM y hδ (le_max_right _ _)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (log_max_one_div_le_posLog_inv hδ) (by
        have := mul_nonneg hM0 hδ.le; linarith)))
  have h₂ : ∫⁻ z in (closedBall y (2 * δ))ᶜ \ ball y ρ, f z ≤ ENNReal.ofReal (δ / π * A) := by
    calc ∫⁻ z in (closedBall y (2 * δ))ᶜ \ ball y ρ, f z
        ≤ ∫⁻ z, ‖ω z‖ₑ * ENNReal.ofReal (δ / π) := by
          refine (setLIntegral_le_lintegral _ _).trans' (setLIntegral_mono' ?_ fun z hz ↦ ?_)
          · exact measurableSet_closedBall.compl.diff measurableSet_ball
          have h1 : 1 ≤ ‖y - z‖ := by
            rw [← dist_eq_norm, dist_comm]
            exact (le_max_left _ _).trans (not_lt.1 hz.2)
          change ‖ω z‖ₑ * ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2)) ≤ _
          gcongr
          exact le_mul_of_one_le_right pi_pos.le (one_le_pow₀ h1)
      _ = ENNReal.ofReal (∫ z, ‖ω z‖) * ENNReal.ofReal (δ / π) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_norm_eq_lintegral_eNorm hω]
      _ ≤ ENNReal.ofReal (δ / π * A) := by
          rw [← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _), mul_comm]
          gcongr
  calc _ ≤ ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹) + ENNReal.ofReal (δ / π * A) := add_le_add h₁ h₂
    _ = _ := (ENNReal.ofReal_add (mul_nonneg (by have := mul_nonneg hM0 hδ.le; linarith)
        posLog_nonneg) (mul_nonneg (div_nonneg hδ.le pi_pos.le)
          ((integral_nonneg fun _ ↦ norm_nonneg _).trans hA))).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound behind the displacement estimate: the two kernels are bounded
separately when `φ₁ x` is within `2δ` of `y`, and their difference is at most
`δ / (π ‖y - φ₁ x‖²)` otherwise. -/
private lemma enorm_biotSavartKernel_sub_le {y z₁ z₂ : E} (hδ0 : 0 < δ) (hδ : dist z₁ z₂ ≤ δ) :
    ‖o.biotSavartKernel (y - z₁) - o.biotSavartKernel (y - z₂)‖ₑ ≤
      (ball y (3 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z₁ +
        (closedBall y (2 * δ))ᶜ.indicator (fun z ↦ ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))) z₁ +
        (ball y (4 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z₂ := by
  by_cases hz : z₁ ∈ closedBall y (2 * δ)
  · have h₁ : z₁ ∈ ball y (3 * δ) := by
      rw [mem_closedBall] at hz
      rw [mem_ball]
      linarith
    have h₂ : z₂ ∈ ball y (4 * δ) := by
      rw [mem_closedBall] at hz
      rw [mem_ball]
      linarith [dist_triangle z₂ z₁ y, dist_comm z₂ z₁]
    rw [indicator_of_mem h₁, indicator_of_mem h₂]
    exact (eNorm_sub_le).trans (add_le_add (le_self_add) le_rfl)
  · have hz' : 2 * δ < dist z₁ y := not_le.1 hz
    rw [indicator_of_mem (show z₁ ∈ (closedBall y (2 * δ))ᶜ from hz)]
    refine le_add_right (le_add_left ?_)
    have hsub : (y - z₁) - (y - z₂) = z₂ - z₁ := sub_sub_sub_cancel_left z₁ z₂ y
    have hab : ‖(y - z₁) - (y - z₂)‖ ≤ δ := by rw [hsub, ← dist_eq_norm, dist_comm]; exact hδ
    have ha : 2 * δ < ‖y - z₁‖ := by rwa [← dist_eq_norm, dist_comm]
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((o.norm_biotSavartKernel_sub_le (by linarith)).trans ?_)
    gcongr

/-- Transporting a Lagrangian integral against `|ω₀|` to Eulerian coordinates. -/
private lemma lintegral_enorm_mul_comp_eq {φ : E → E} (hφ : MeasurePreserving φ)
    (hωe : AEMeasurable fun z ↦ ‖ω z‖ₑ) (h : ω ∘ φ =ᵐ[volume] ω₀) {F : E → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x, ‖ω₀ x‖ₑ * F (φ x) = ∫⁻ z, ‖ω z‖ₑ * F z := by
  have hf : AEMeasurable (fun z ↦ ‖ω z‖ₑ * F z) := hωe.mul hF.aemeasurable
  rw [← hφ.lintegral_comp' hf]
  refine lintegral_congr_ae (h.mono fun x hx ↦ ?_)
  simp only [Function.comp_apply] at hx
  simp only [hx]

/-- The three contributions to the displacement estimate add up to at most `7 (A + M) ℓ(δ)`. -/
private lemma ofReal_add_add_le (hA0 : 0 ≤ A) (hM0 : 0 ≤ M) (hδ0 : 0 < δ) :
    ENNReal.ofReal (M * (3 * δ)) + ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) +
      ENNReal.ofReal (M * (4 * δ)) ≤ ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
  have hL : 0 ≤ log⁺ δ⁻¹ := posLog_nonneg
  have h3 : 0 ≤ M * (3 * δ) := mul_nonneg hM0 (by linarith)
  have hfar : 0 ≤ 2 * M * δ * log⁺ δ⁻¹ + δ / π * A :=
    add_nonneg (mul_nonneg (by have := mul_nonneg hM0 hδ0.le; linarith) hL)
      (mul_nonneg (div_nonneg hδ0.le pi_pos.le) hA0)
  rw [← ENNReal.ofReal_add h3 hfar,
    ← ENNReal.ofReal_add (add_nonneg h3 hfar) (mul_nonneg hM0 (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hπ : δ / π ≤ δ := div_le_self hδ0.le (by linarith [Real.two_le_pi])
  nlinarith [mul_nonneg hA0 hδ0.le, mul_nonneg (mul_nonneg hA0 hδ0.le) hL,
    mul_nonneg (mul_nonneg hM0 hδ0.le) hL, mul_le_mul_of_nonneg_right hπ hA0]

/-- **The displacement estimate in Lagrangian coordinates.** Let area-preserving maps `φ₁` and `φ₂`
carry `ω₀` to `ω₁` and `ω₂`, `ωᵢ ∘ φᵢ = ω₀` almost everywhere, with `∫ |ω₁| ≤ A` and `|ωᵢ| ≤ M`
almost everywhere. If `‖φ₁ x - φ₂ x‖ ≤ δ` for every `x`, then for every `y`
`∫ |ω₀ x| ‖K (y - φ₁ x) - K (y - φ₂ x)‖ dx ≤ 7 (A + M) ℓ(δ)`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`. -/
theorem lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le
    (hφ₁ : MeasurePreserving φ₁) (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁)
    (hω₂ : Integrable ω₂) (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M)
    (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀)
    (hδ : ∀ x, dist (φ₁ x) (φ₂ x) ≤ δ) (y : E) :
    ∫⁻ x, ‖ω₀ x‖ₑ * ‖o.biotSavartKernel (y - φ₁ x) - o.biotSavartKernel (y - φ₂ x)‖ₑ ≤
      ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
  have hδ0 : 0 ≤ δ := dist_nonneg.trans (hδ 0)
  rcases hδ0.eq_or_lt with rfl | hδ0
  · -- The two maps agree.
    have h (x : E) : φ₁ x = φ₂ x := dist_le_zero.1 (hδ x)
    simp [h]
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₁
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM₁
  set F₁ : E → ℝ≥0∞ := fun z ↦ (ball y (3 * δ)).indicator
    (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z
  set F₂ : E → ℝ≥0∞ := fun z ↦ (closedBall y (2 * δ))ᶜ.indicator
    (fun z ↦ ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))) z
  set G : E → ℝ≥0∞ := fun z ↦ (ball y (4 * δ)).indicator
    (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z
  have hF₁ : Measurable F₁ := (by fun_prop : Measurable fun z ↦
    ‖o.biotSavartKernel (y - z)‖ₑ).indicator measurableSet_ball
  have hF₂ : Measurable F₂ := (by fun_prop : Measurable fun z : E ↦
    ENNReal.ofReal (δ / (π * ‖y - z‖ ^ 2))).indicator measurableSet_closedBall.compl
  have hG : Measurable G := (by fun_prop : Measurable fun z ↦
    ‖o.biotSavartKernel (y - z)‖ₑ).indicator measurableSet_ball
  have hm₁ := hφ₁.measurable
  have hω₁e : AEMeasurable fun z ↦ ‖ω₁ z‖ₑ := hω₁.aestronglyMeasurable.eNorm
  have hω₂e : AEMeasurable fun z ↦ ‖ω₂ z‖ₑ := hω₂.aestronglyMeasurable.eNorm
  have hω₀e : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ :=
    ((hω₁.aestronglyMeasurable.comp_measurePreserving hφ₁).congr h₁).eNorm
  calc ∫⁻ x, ‖ω₀ x‖ₑ * ‖o.biotSavartKernel (y - φ₁ x) - o.biotSavartKernel (y - φ₂ x)‖ₑ
      ≤ ∫⁻ x, (‖ω₀ x‖ₑ * F₁ (φ₁ x) + ‖ω₀ x‖ₑ * F₂ (φ₁ x) + ‖ω₀ x‖ₑ * G (φ₂ x)) :=
        lintegral_mono fun x ↦ by
          rw [← mul_add, ← mul_add]
          gcongr
          exact o.enorm_biotSavartKernel_sub_le hδ0 (hδ x)
    _ = (∫⁻ z, ‖ω₁ z‖ₑ * F₁ z) + (∫⁻ z, ‖ω₁ z‖ₑ * F₂ z) + ∫⁻ z, ‖ω₂ z‖ₑ * G z := by
        have hG' : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ * G (φ₂ x) :=
          hω₀e.mul (hG.comp hφ₂.measurable).aemeasurable
        have hF₂' : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ * F₂ (φ₁ x) :=
          hω₀e.mul (hF₂.comp hm₁).aemeasurable
        rw [lintegral_add_right' _ hG', lintegral_add_right' _ hF₂',
          lintegral_enorm_mul_comp_eq hφ₁ hω₁e h₁ hF₁, lintegral_enorm_mul_comp_eq hφ₁ hω₁e h₁ hF₂,
          lintegral_enorm_mul_comp_eq hφ₂ hω₂e h₂ hG]
    _ ≤ ENNReal.ofReal (M * (3 * δ)) + ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) +
          ENNReal.ofReal (M * (4 * δ)) :=
        add_le_add (add_le_add (o.lintegral_enorm_mul_indicator_ball_le hM₁ y (by linarith))
          (lintegral_enorm_mul_indicator_far_le hω₁ hA₁ hM₁ y hδ0))
          (o.lintegral_enorm_mul_indicator_ball_le hM₂ y (by linarith))
    _ ≤ ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := ofReal_add_add_le hA0 hM0 hδ0

/-- **Velocities of vorticities carried by nearby area-preserving maps.** Let area-preserving maps
`φ₁` and `φ₂` carry `ω₀` to `ω₁` and `ω₂`, `ωᵢ ∘ φᵢ = ω₀` almost everywhere, with `∫ |ω₁| ≤ A` and
`|ωᵢ| ≤ M` almost everywhere. If `‖φ₁ x - φ₂ x‖ ≤ δ` for every `x`, the velocities `uᵢ = ωᵢ ⋆ K`
satisfy `‖u₁ y - u₂ y‖ ≤ 7 (A + M) ℓ(δ)` at every point `y`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`. -/
theorem norm_convolution_biotSavartKernel_sub_le_of_dist_le
    (hφ₁ : MeasurePreserving φ₁) (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁)
    (hω₂ : Integrable ω₂) (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M)
    (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀)
    (hδ : ∀ x, dist (φ₁ x) (φ₂ x) ≤ δ) (y : E) :
    ‖(ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y - (ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤
      7 * (A + M) * (δ * (1 + log⁺ δ⁻¹)) := by
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₁
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM₁
  have hδ0 : 0 ≤ δ := dist_nonneg.trans (hδ 0)
  have h := (o.enorm_convolution_biotSavartKernel_sub_le hφ₁ hφ₂ hω₁ hω₂ hM₁ hM₂ h₁ h₂ y).trans
    (o.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le hφ₁ hφ₂ hω₁ hω₂ hA₁ hM₁ hM₂
      h₁ h₂ hδ y)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by linarith) (mul_one_add_posLog_inv_nonneg hδ0))] at h

end Orientation
