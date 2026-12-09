/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Real.Sqrt

/-!
# Radon–Nikodym derivatives: real conversion, square roots and bounds

For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere
(`MeasureTheory.Measure.ofReal_toReal_rnDeriv`), and when `μ ≪ ν` the real derivative is positive
`μ`-almost everywhere (`MeasureTheory.Measure.toReal_rnDeriv_pos`).

The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable with
respect to any reference measure `ν`
(`MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`), since its square integrates to at most
the mass of `μ`. Square roots of densities are the objects compared in `L²(ν)` by the Hellinger
distance. The chain rule for root densities describes their change across reference measures
(`MeasureTheory.Measure.sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv`).

For finite `μ` and `ν` and any reference measure `κ`, the geometric mean `√(dμ/dκ · dν/dκ)` of
the two densities is integrable, being dominated by their arithmetic mean, and so is the squared
difference `(√(dμ/dκ) - √(dν/dκ))²` of their square roots.

A measure dominated by a multiple of a σ-finite measure, `μ ≤ c • ν`, has density at most `c`:
`dμ/dν ≤ c` holds `ν`-almost everywhere. For `c = ENNReal.ofReal M` this gives a measurable
real density `f` with `0 ≤ f ≤ M` everywhere and `μ = f ν`.

A measure `μ` is absolutely continuous with respect to `ν` exactly when the reverse density
`dν/dμ` is positive `μ`-almost everywhere.

## Main results

* `MeasureTheory.Measure.ofReal_toReal_rnDeriv`: `ENNReal.ofReal ∘ (μ.rnDeriv ν ·).toReal`
  agrees `ν`-almost everywhere with `μ.rnDeriv ν` for σ-finite `μ`.
* `MeasureTheory.Measure.toReal_rnDeriv_pos`: `0 < (μ.rnDeriv ν ·).toReal` holds `μ`-almost
  everywhere when `μ ≪ ν`.
* `MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`: `√(dμ/dν) ∈ L²(ν)` for finite `μ`.
* `MeasureTheory.Measure.sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv`: the chain rule
  `√(dμ/dν) * √(dν/dκ) = √(dμ/dκ)`, `κ`-almost everywhere, for `μ ≪ ν`.
* `MeasureTheory.Measure.integrable_sqrt_toReal_rnDeriv_mul`: `√(dμ/dκ · dν/dκ)` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.integrable_sq_sqrt_toReal_rnDeriv_sub`: `(√(dμ/dκ) - √(dν/dκ))²` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.rnDeriv_le_of_le_smul`: `dμ/dν ≤ c` almost everywhere if `μ ≤ c • ν`.
* `MeasureTheory.Measure.rnDeriv_le_inv_of_smul_le`: `dμ/dν ≤ c⁻¹` almost everywhere if
  `c • μ ≤ ν`.
* `MeasureTheory.Measure.exists_eq_withDensity_of_le_smul`: `μ ≤ M • ν` is `f ν` for a measurable
  `f` with values in `[0, M]`.
* `MeasureTheory.Measure.absolutelyContinuous_iff_ae_rnDeriv_pos`: `μ ≪ ν` if and only if
  `0 < dν/dμ` holds `μ`-almost everywhere.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere. -/
theorem ofReal_toReal_rnDeriv (μ ν : Measure α) [SigmaFinite μ] :
    (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) =ᵐ[ν] μ.rnDeriv ν :=
  (μ.rnDeriv_lt_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne

/-- For `μ ≪ ν` with `μ` σ-finite, the real Radon–Nikodym derivative `(μ.rnDeriv ν ·).toReal`
is positive `μ`-almost everywhere. -/
theorem toReal_rnDeriv_pos {μ ν : Measure α} [HaveLebesgueDecomposition μ ν] [SigmaFinite μ]
    (hμν : μ ≪ ν) : ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ν x).toReal := by
  filter_upwards [rnDeriv_pos hμν, hμν.ae_le (rnDeriv_lt_top μ ν)] with x h0 htop
  exact ENNReal.toReal_pos h0.ne' htop.ne

/-- The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable,
whatever the reference measure `ν`: its square integrates to at most the mass of `μ`. -/
theorem memLp_two_sqrt_toReal_rnDeriv (μ ν : Measure α) [IsFiniteMeasure μ] :
    MemLp (fun x ↦ √(μ.rnDeriv ν x).toReal) 2 ν := by
  refine (memLp_two_iff_integrable_sq
    (μ.measurable_rnDeriv _).ennreal_toReal.sqrt.aestronglyMeasurable).mpr ?_
  simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using integrable_toReal_rnDeriv

/-- The geometric mean `√(dμ/dκ · dν/dκ)` of the densities of finite measures `μ` and `ν` is
integrable, whatever the reference measure `κ`. -/
theorem integrable_sqrt_toReal_rnDeriv_mul (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ √((μ.rnDeriv κ x).toReal * (ν.rnDeriv κ x).toReal)) κ := by
  have hpq : Integrable (fun x ↦ ((μ.rnDeriv κ x).toReal + (ν.rnDeriv κ x).toReal) / 2) κ :=
    (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).div_const 2
  refine hpq.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((μ.measurable_rnDeriv κ).ennreal_toReal.mul
      (ν.measurable_rnDeriv κ).ennreal_toReal).sqrt.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact Real.sqrt_mul_le_half_add (by positivity)

/-- The squared difference `(√(dμ/dκ) - √(dν/dκ))²` of the square roots of the densities of
finite measures `μ` and `ν` is integrable, whatever the reference measure `κ`. -/
theorem integrable_sq_sqrt_toReal_rnDeriv_sub (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (√(μ.rnDeriv κ x).toReal - √(ν.rnDeriv κ x).toReal) ^ 2) κ := by
  simp only [Real.sq_sqrt_sub_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).sub
    ((integrable_sqrt_toReal_rnDeriv_mul μ ν κ).const_mul 2)

/-- If `μ ≤ c • ν` for a σ-finite `ν`, the Radon–Nikodym derivative `dμ/dν` is at most `c`
`ν`-almost everywhere. This generalises `MeasureTheory.Measure.rnDeriv_le_one_of_le` (the case
`c = 1`), whose proof it follows. -/
theorem rnDeriv_le_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦ ?_
  rw [setLIntegral_const, ← smul_eq_mul, ← smul_apply]
  exact (setLIntegral_rnDeriv_le s).trans (h s)

/-- If a σ-finite measure `ν` dominates `c • μ` for a finite nonnegative coefficient `c`,
then `dμ/dν` is bounded by the extended reciprocal of `c` almost everywhere for `ν`. -/
theorem rnDeriv_le_inv_of_smul_le {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0}
    (h : (c : ℝ≥0∞) • μ ≤ ν) : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ (c : ℝ≥0∞)⁻¹ := by
  by_cases hc : (c : ℝ≥0∞) = 0
  · rw [hc, ENNReal.inv_zero]
    exact ae_of_all _ fun _ ↦ le_top
  apply rnDeriv_le_of_le_smul
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul] using
    smul_le_smul_left (c : ℝ≥0∞)⁻¹ h

/-- A measure with `μ ≤ M • ν`, for a σ-finite `ν` and `0 ≤ M`, is `f ν` for a measurable density
`f` with `0 ≤ f ≤ M` everywhere. -/
theorem exists_eq_withDensity_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {M : ℝ} (hM : 0 ≤ M)
    (h : μ ≤ ENNReal.ofReal M • ν) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ M) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  have : SigmaFinite μ := sigmaFinite_of_le (M.toNNReal • ν) h
  refine ⟨fun x ↦ min (μ.rnDeriv ν x).toReal M,
    (μ.measurable_rnDeriv ν).ennreal_toReal.min measurable_const,
    fun x ↦ le_min ENNReal.toReal_nonneg hM, fun x ↦ min_le_right _ _, ?_⟩
  conv_lhs => rw [← withDensity_rnDeriv_eq μ ν (absolutelyContinuous_of_le_smul h)]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_le_of_le_smul h] with x hx
  rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hx),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)]

/-- A measure `μ` is absolutely continuous with respect to `ν` exactly when the reverse density
`dν/dμ` is positive `μ`-almost everywhere. The forward direction is
`MeasureTheory.Measure.rnDeriv_pos'`; the converse holds for arbitrary measures, since
`μ ≪ μ.withDensity (dν/dμ) ≤ ν`. -/
theorem absolutelyContinuous_iff_ae_rnDeriv_pos {μ ν : Measure α} [HaveLebesgueDecomposition ν μ]
    [SigmaFinite μ] : μ ≪ ν ↔ ∀ᵐ x ∂μ, 0 < ν.rnDeriv μ x := by
  refine ⟨rnDeriv_pos', fun h ↦ ?_⟩
  refine (withDensity_absolutelyContinuous' (ν.measurable_rnDeriv μ).aemeasurable ?_).trans
    (withDensity_rnDeriv_le ν μ).absolutelyContinuous
  filter_upwards [h] with x hx using hx.ne'

/-- **Chain rule for root densities.** If `μ ≪ ν`, then `√(dμ/dν) * √(dν/dκ) = √(dμ/dκ)`
almost everywhere for `κ`. -/
theorem sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv {μ ν κ : Measure α} [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite κ] (hμν : μ ≪ ν) :
    (fun x ↦ √(μ.rnDeriv ν x).toReal * √(ν.rnDeriv κ x).toReal) =ᵐ[κ]
      fun x ↦ √(μ.rnDeriv κ x).toReal := by
  filter_upwards [rnDeriv_mul_rnDeriv (κ := κ) hμν] with x hx
  rw [← hx, Pi.mul_apply, ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg]

end MeasureTheory.Measure
