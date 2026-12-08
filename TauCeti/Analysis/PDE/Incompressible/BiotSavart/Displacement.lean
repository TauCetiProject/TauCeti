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
import TauCeti.MeasureTheory.Integral.Lebesgue.MeasurePreserving

/-!
# Velocities of vorticities carried by nearby area-preserving maps

Let `φ₁` and `φ₂` be area-preserving maps of an oriented Euclidean plane that carry a vorticity
`ω₀` to vorticities `ω₁` and `ω₂`, `ωᵢ ∘ φᵢ = ω₀`, bounded in `L¹` by `A` and in `L^∞` by `M`. If
the two maps differ by at most `δ` at every point, the Biot–Savart velocities `uᵢ = ωᵢ ⋆ K` differ
by at most `7 (A + M) ℓ(δ)` at every point, with the log-Lipschitz modulus
`ℓ(r) = r (1 + log⁺ r⁻¹)`
(`Orientation.norm_convolution_biotSavartKernel_sub_convolution_le_of_dist_le`).

In Lagrangian coordinates `uᵢ p = ∫ ω₀ x K (p - φᵢ x) dx`
(`Orientation.convolution_biotSavartKernel_eq_integral_comp`), so the difference is bounded by
`∫ |ω₀ x| ‖K (p - φ₁ x) - K (p - φ₂ x)‖ dx`
(`Orientation.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le`). Where `φ₁ x` lies
within `2δ` of `p`, both kernels are integrated separately, in Eulerian coordinates for `ω₁` and
for `ω₂` (`Orientation.integrableOn_ball_smul_biotSavartKernel`); elsewhere the two kernels differ
by at most `δ / (π ‖p - φ₁ x‖²)`, which is integrated in Eulerian coordinates for `ω₁`
(`TauCeti.integrableOn_compl_closedBall_norm_mul_inv_sq`), as for the log-Lipschitz bound of a
single velocity (`Orientation.integral_norm_mul_norm_biotSavartKernel_sub_le`). The change to
Eulerian coordinates is `MeasureTheory.MeasurePreserving.lintegral_enorm_mul_comp_eq`.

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
private lemma lintegral_enorm_mul_indicator_ball_le (hω : Integrable ω) (hM : ∀ᵐ z, ‖ω z‖ ≤ M)
    (y : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z, ‖ω z‖ₑ * (ball y R).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z ≤
      ENNReal.ofReal (M * R) := by
  obtain ⟨hint, hle⟩ := o.integrableOn_ball_smul_biotSavartKernel hω hM y hR
  calc ∫⁻ z, ‖ω z‖ₑ * (ball y R).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z
      = ∫⁻ z in ball y R, ‖ω z • o.biotSavartKernel (y - z)‖ₑ := by
        rw [← lintegral_indicator measurableSet_ball]
        simp only [eNorm_smul, indicator_mul_right]
    _ = ENNReal.ofReal (∫ z in ball y R, ‖ω z • o.biotSavartKernel (y - z)‖) :=
        (ofReal_integral_norm_eq_lintegral_eNorm hint).symm
    _ ≤ ENNReal.ofReal (M * R) := ENNReal.ofReal_le_ofReal hle

/-- Away from the pole: `∫ |ω z| 1_{‖y - z‖ > 2δ} δ / (π ‖y - z‖²) dz ≤ 2 M δ log⁺ δ⁻¹ + δ A / π`.
-/
private lemma lintegral_enorm_mul_indicator_far_le (hω : Integrable ω) (hA : ∫ z, ‖ω z‖ ≤ A)
    (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (y : E) (hδ : 0 < δ) :
    ∫⁻ z, ‖ω z‖ₑ * (closedBall y (2 * δ))ᶜ.indicator
        (fun z ↦ ENNReal.ofReal (δ / π * (‖y - z‖ ^ 2)⁻¹)) z ≤
      ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) := by
  have hδπ : 0 ≤ δ / π := div_nonneg hδ.le pi_pos.le
  obtain ⟨hint, hle⟩ := integrableOn_compl_closedBall_norm_mul_inv_sq hω hM y hδ
  calc ∫⁻ z, ‖ω z‖ₑ * (closedBall y (2 * δ))ᶜ.indicator
        (fun z ↦ ENNReal.ofReal (δ / π * (‖y - z‖ ^ 2)⁻¹)) z
      = ∫⁻ z in (closedBall y (2 * δ))ᶜ, ENNReal.ofReal (‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹)) := by
        rw [← lintegral_indicator measurableSet_closedBall.compl]
        simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, indicator_mul_right]
    _ = ENNReal.ofReal (∫ z in (closedBall y (2 * δ))ᶜ, ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦
          mul_nonneg (norm_nonneg _) (mul_nonneg hδπ (by positivity)))).symm
    _ ≤ ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) :=
        ENNReal.ofReal_le_ofReal (hle.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left hA hδπ) _))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound behind the displacement estimate: the two kernels are bounded
separately when `φ₁ x` is within `2δ` of `y`, and their difference is at most
`δ / (π ‖y - φ₁ x‖²)` otherwise. -/
private lemma enorm_biotSavartKernel_sub_le {y z₁ z₂ : E} (hδ0 : 0 < δ) (hδ : dist z₁ z₂ ≤ δ) :
    ‖o.biotSavartKernel (y - z₁) - o.biotSavartKernel (y - z₂)‖ₑ ≤
      (ball y (3 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z₁ +
        (closedBall y (2 * δ))ᶜ.indicator (fun z ↦ ENNReal.ofReal (δ / π * (‖y - z‖ ^ 2)⁻¹)) z₁ +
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
    rw [indicator_of_mem (mem_compl hz)]
    refine le_add_right (le_add_left ?_)
    have hsub : (y - z₁) - (y - z₂) = z₂ - z₁ := sub_sub_sub_cancel_left z₁ z₂ y
    have hab : ‖(y - z₁) - (y - z₂)‖ ≤ δ := by rw [hsub, ← dist_eq_norm, dist_comm]; exact hδ
    have ha : 2 * δ < ‖y - z₁‖ := by rwa [← dist_eq_norm, dist_comm]
    rw [← ofReal_norm, ← div_eq_mul_inv, div_div]
    refine ENNReal.ofReal_le_ofReal ((o.norm_biotSavartKernel_sub_le (by linarith)).trans ?_)
    gcongr

/-- The three contributions to the displacement estimate add up to at most `7 (A + M) ℓ(δ)`. -/
private lemma ofReal_add_add_le (hA0 : 0 ≤ A) (hM0 : 0 ≤ M) (hδ0 : 0 < δ) :
    ENNReal.ofReal (M * (3 * δ)) + ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) +
      ENNReal.ofReal (M * (4 * δ)) ≤ ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
  have h3 : 0 ≤ M * (3 * δ) := mul_nonneg hM0 (by linarith)
  have hfar : 0 ≤ 2 * M * δ * log⁺ δ⁻¹ + δ / π * A :=
    add_nonneg (mul_nonneg (by have := mul_nonneg hM0 hδ0.le; linarith) posLog_nonneg)
      (mul_nonneg (div_nonneg hδ0.le pi_pos.le) hA0)
  rw [← ENNReal.ofReal_add h3 hfar,
    ← ENNReal.ofReal_add (add_nonneg h3 hfar) (mul_nonneg hM0 (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [seven_mul_add_le_mul_one_add_posLog_inv hA0 hM0 hδ0.le]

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
    (fun z ↦ ENNReal.ofReal (δ / π * (‖y - z‖ ^ 2)⁻¹)) z
  set G : E → ℝ≥0∞ := fun z ↦ (ball y (4 * δ)).indicator
    (fun z ↦ ‖o.biotSavartKernel (y - z)‖ₑ) z
  have hF₁ : Measurable F₁ := (by fun_prop : Measurable fun z ↦
    ‖o.biotSavartKernel (y - z)‖ₑ).indicator measurableSet_ball
  have hF₂ : Measurable F₂ := (by fun_prop : Measurable fun z : E ↦
    ENNReal.ofReal (δ / π * (‖y - z‖ ^ 2)⁻¹)).indicator measurableSet_closedBall.compl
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
          hφ₁.lintegral_enorm_mul_comp_eq hω₁e h₁ hF₁.aemeasurable,
          hφ₁.lintegral_enorm_mul_comp_eq hω₁e h₁ hF₂.aemeasurable,
          hφ₂.lintegral_enorm_mul_comp_eq hω₂e h₂ hG.aemeasurable]
    _ ≤ ENNReal.ofReal (M * (3 * δ)) + ENNReal.ofReal (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) +
          ENNReal.ofReal (M * (4 * δ)) :=
        add_le_add (add_le_add (o.lintegral_enorm_mul_indicator_ball_le hω₁ hM₁ y (by linarith))
          (lintegral_enorm_mul_indicator_far_le hω₁ hA₁ hM₁ y hδ0))
          (o.lintegral_enorm_mul_indicator_ball_le hω₂ hM₂ y (by linarith))
    _ ≤ ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := ofReal_add_add_le hA0 hM0 hδ0

/-- **Velocities of vorticities carried by nearby area-preserving maps.** Let area-preserving maps
`φ₁` and `φ₂` carry `ω₀` to `ω₁` and `ω₂`, `ωᵢ ∘ φᵢ = ω₀` almost everywhere, with `∫ |ω₁| ≤ A` and
`|ωᵢ| ≤ M` almost everywhere. If `‖φ₁ x - φ₂ x‖ ≤ δ` for every `x`, the velocities `uᵢ = ωᵢ ⋆ K`
satisfy `‖u₁ y - u₂ y‖ ≤ 7 (A + M) ℓ(δ)` at every point `y`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`. -/
theorem norm_convolution_biotSavartKernel_sub_convolution_le_of_dist_le
    (hφ₁ : MeasurePreserving φ₁) (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁)
    (hω₂ : Integrable ω₂) (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M)
    (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀)
    (hδ : ∀ x, dist (φ₁ x) (φ₂ x) ≤ δ) (y : E) :
    ‖(ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y - (ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤
      7 * (A + M) * (δ * (1 + log⁺ δ⁻¹)) := by
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₁
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM₁
  have hδ0 : 0 ≤ δ := dist_nonneg.trans (hδ 0)
  have h := (o.enorm_convolution_biotSavartKernel_sub_convolution_le_lintegral hφ₁ hφ₂ hω₁ hω₂
    hM₁ hM₂ h₁ h₂ y).trans (o.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le hφ₁ hφ₂
      hω₁ hω₂ hA₁ hM₁ hM₂ h₁ h₂ hδ y)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by linarith) (mul_one_add_posLog_inv_nonneg hδ0))] at h

end Orientation
