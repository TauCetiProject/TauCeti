/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Moments.Sample.EvenMoment

/-!
# Approximating a convolution by an average of random translates

Let `μ` be a left-invariant measure on a group `G` and `A` a measurable set. Convolving a function
`f` with the normalised indicator `μ_A = (μ.real A)⁻¹ • 1_A` averages the left translates
`x ↦ f (a⁻¹ * x)` of `f` over `a ∈ A`: `(μ_A ⋆ₘ[μ] f) x = ∫ a, f (a⁻¹ * x) ∂μ[|A]`, where
`μ[|A] = (μ A)⁻¹ • μ.restrict A` is the normalised restriction of `μ` to `A`.

Replacing this average by the average of `k` translates `f (aᵢ⁻¹ * ·)` at independent random points
`a₁, …, aₖ` of law `μ[|A]` approximates the convolution in `L^{2m}(μ)` with an error of order
`√(m / k)`:

`𝔼_a ‖k⁻¹ ∑ᵢ f (aᵢ⁻¹ * ·) - μ_A ⋆ₘ[μ] f‖_{2m} ^ (2m) ≤ (16m / k) ^ m ‖f‖_{2m} ^ (2m)`.

This is the sampling step of the Croot–Sisask lemma on almost periodicity of convolutions: by
Markov's inequality, for a large proportion of the samples `a`, the average of translates is close
to the convolution. At each point `x` it is the even moment bound
`TauCeti.lintegral_enorm_finiteMean_sub_pow_le_pi` for the sample mean of `a ↦ f (a⁻¹ * x)`, and
integrating over `x` (Tonelli) turns its right side into `‖f‖_{2m} ^ (2m)`, by left invariance.

## Main statements

* `MeasureTheory.inv_measureReal_smul_indicator_one_mconvolution_apply`: the convolution with the
  normalised indicator of `A` is the average of left translates against `μ[|A]`.
* `MeasureTheory.lintegral_eLpNorm_finiteMean_sub_mconvolution_pow_le`: the sampling estimate.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655.
-/

public section

open ProbabilityTheory TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {G 𝕜 ι : Type*} {mG : MeasurableSpace G} [RCLike 𝕜] [Group G] {μ : Measure G}
  {A : Set G}

/-- Convolving with the normalised indicator `(μ.real A)⁻¹ • 1_A` of a measurable set `A` averages
the left translates of `f` over `A`: `(μ_A ⋆ₘ[μ] f) x = ∫ a, f (a⁻¹ * x) ∂μ[|A]`. -/
theorem inv_measureReal_smul_indicator_one_mconvolution_apply (hA : MeasurableSet A)
    (f : G → 𝕜) (x : G) :
    (((μ.real A)⁻¹ • A.indicator 1) ⋆ₘ[μ] f) x = ∫ a, f (a⁻¹ * x) ∂μ[|A] := by
  have h (y : G) : ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y * f (y⁻¹ * x) =
      (μ.real A)⁻¹ • A.indicator (fun y ↦ f (y⁻¹ * x)) y := by
    by_cases hy : y ∈ A <;> simp [hy]
  rw [mconvolution_def]
  simp_rw [h]
  rw [integral_smul, integral_indicator hA, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, measureReal_def]

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant] [Fintype ι]
  {f : G → 𝕜}

omit [Fintype ι] in
/-- The translate `(a, x) ↦ f ((a i)⁻¹ * x)` of an almost everywhere strongly measurable `f` by the
`i`-th coordinate of a sample `a` is almost everywhere strongly measurable for any s-finite law of
the sample. -/
private theorem aestronglyMeasurable_comp_inv_eval_mul {P : Measure (ι → G)}
    [SFinite P] (hf : AEStronglyMeasurable f μ) (i : ι) :
    AEStronglyMeasurable (fun q : (ι → G) × G ↦ f ((q.1 i)⁻¹ * q.2)) (P.prod μ) := by
  have hmap : MeasurePreserving (Prod.map (fun a : ι → G ↦ a i) id) (P.prod μ)
      ((P.map fun a ↦ a i).prod μ) :=
    ((measurable_pi_apply i).measurePreserving P).prod (MeasurePreserving.id μ)
  exact hf.comp_quasiMeasurePreserving
    ((quasiMeasurePreserving_inv_mul (μ := P.map fun a ↦ a i) (ν := μ)).comp
      hmap.quasiMeasurePreserving)

/-- **Sampling a convolution.** Let `A` be measurable, and let `a = (a i)` be a sample of size
`k ≥ 1` drawn independently from the normalised restriction `μ[|A]` of `μ` to `A`. On average over
`a`, the mean of the left translates `x ↦ f ((a i)⁻¹ * x)` approximates the convolution
`μ_A ⋆ₘ[μ] f` with the normalised indicator `μ_A = (μ.real A)⁻¹ • 1_A` in `L^{2m}(μ)`:
`𝔼_a ‖k⁻¹ ∑ i, f ((a i)⁻¹ * ·) - μ_A ⋆ₘ[μ] f‖_{2m} ^ (2m) ≤ (16m / k) ^ m ‖f‖_{2m} ^ (2m)`.
If `μ A` is `0` or `∞` then `μ[|A] = 0` and the left side vanishes. -/
theorem lintegral_eLpNorm_finiteMean_sub_mconvolution_pow_le [Nonempty ι] (hA : MeasurableSet A)
    (hf : AEStronglyMeasurable f μ) (m : ℕ) :
    ∫⁻ a, eLpNorm (fun x ↦ finiteMean ℝ (fun i ↦ f ((a i)⁻¹ * x)) -
        (((μ.real A)⁻¹ • A.indicator 1) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m)
        ∂(Measure.pi fun _ : ι ↦ μ[|A]) ≤
      ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) := by
  set ν := μ[|A]
  rcases eq_zero_or_isProbabilityMeasure ν with hν | hν
  · have hP : Measure.pi (fun _ : ι ↦ ν) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ, Measure.pi_pi, hν]
      simp
    simp [hP]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  set P := Measure.pi fun _ : ι ↦ ν
  set g : G → 𝕜 := ((μ.real A)⁻¹ • A.indicator 1) ⋆ₘ[μ] f
  have h2m : 2 * m ≠ 0 := by omega
  have hcast : ((2 * m : ℕ) : ℝ≥0∞) = 2 * m := by push_cast; rfl
  have hg : AEStronglyMeasurable g μ :=
    (((aestronglyMeasurable_const (b := (1 : 𝕜))).indicator hA).const_smul _).mconvolution hf
  -- The integrand, jointly in the sample `a` and the point `x`.
  set F : (ι → G) × G → 𝕜 := fun q ↦ finiteMean ℝ (fun i ↦ f ((q.1 i)⁻¹ * q.2)) - g q.2
  have hF : AEStronglyMeasurable F (P.prod μ) := by
    simp only [F, finiteMean_eq_inv_smul_sum]
    exact ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      aestronglyMeasurable_comp_inv_eval_mul hf i).const_smul _).sub
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  -- For each `x`, the translates `a ↦ f (a⁻¹ * x)` are almost everywhere strongly measurable.
  have hfx (x : G) : AEStronglyMeasurable (fun a ↦ f (a⁻¹ * x)) ν :=
    (hf.comp_quasiMeasurePreserving ((quasiMeasurePreserving_mul_right μ x).comp
      (quasiMeasurePreserving_inv μ))).mono_ac cond_absolutelyContinuous
  have hpt (x : G) : ∫⁻ a, ‖F (a, x)‖ₑ ^ (2 * m) ∂P ≤
      ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) * ∫⁻ a, ‖f (a⁻¹ * x)‖ₑ ^ (2 * m) ∂ν := by
    simp only [F, g, inv_measureReal_smul_indicator_one_mconvolution_apply hA]
    exact lintegral_enorm_finiteMean_sub_pow_le_pi m (hfx x)
  calc ∫⁻ a, eLpNorm (fun x ↦ F (a, x)) (2 * m) μ ^ (2 * m) ∂P
      = ∫⁻ a, ∫⁻ x, ‖F (a, x)‖ₑ ^ (2 * m) ∂μ ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF.prodMk_left] with a ha
        rw [lintegral_enorm_pow_eq_eLpNorm_pow h2m ha, hcast]
    _ = ∫⁻ x, ∫⁻ a, ‖F (a, x)‖ₑ ^ (2 * m) ∂P ∂μ :=
        lintegral_lintegral_swap (hF.eNorm.pow_const _)
    _ ≤ ∫⁻ x, ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) *
          ∫⁻ a, ‖f (a⁻¹ * x)‖ₑ ^ (2 * m) ∂ν ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) *
          ∫⁻ a, ∫⁻ x, ‖f (a⁻¹ * x)‖ₑ ^ (2 * m) ∂μ ∂ν := by
        have hfm := hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ ν)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap (hfm.eNorm.pow_const _)]
    _ = ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) := by
        simp only [lintegral_mul_left_eq_self (fun x ↦ ‖f x‖ₑ ^ (2 * m)), lintegral_const,
          measure_univ, mul_one, lintegral_enorm_pow_eq_eLpNorm_pow h2m hf, hcast]

end MeasureTheory
