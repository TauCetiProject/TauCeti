/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Radon–Nikodym derivatives: real conversion, powers and bounds

For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere
(`MeasureTheory.Measure.ofReal_toReal_rnDeriv`), and when `μ ≪ ν` the real derivative is positive
`μ`-almost everywhere (`MeasureTheory.Measure.toReal_rnDeriv_pos`).

The real density of a combination `a • μ + b • ν` with weights in `ℝ≥0` is the combination of the
real densities; with respect to `a • μ + b • ν` itself, it is `1` almost everywhere.

The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable with
respect to any reference measure `ν`
(`MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`), since its square integrates to at most
the mass of `μ`. Square roots of densities are the objects compared in `L²(ν)` by the Hellinger
distance. For `ν ≪ κ`, multiplication by `√(dν/dκ)` is an isometry from `L²(ν)` into `L²(κ)`
(`MeasureTheory.Measure.eLpNorm_sqrt_toReal_rnDeriv_smul`), which is how square-root densities
are compared across reference measures.

For finite `μ` and `ν` and any reference measure `κ`, the geometric mean `√(dμ/dκ · dν/dκ)` of
the two densities is integrable, being dominated by their arithmetic mean, and so is the squared
difference `(√(dμ/dκ) - √(dν/dκ))²` of their square roots.

For σ-finite `μ`, `ν` and `κ` and a real exponent `a`, the weighted geometric mean
`(dμ/dκ)^a (dν/dκ)^(1-a)` of the two densities is, `κ`-almost everywhere, the one relative to
`μ + ν` multiplied by `d(μ + ν)/dκ`. If `a < 1` or `μ ≪ ν`, the one relative to `μ + ν` is
`dν/d(μ + ν) (dμ/dν)^a`, `(μ + ν)`-almost everywhere.

A measure dominated by a multiple of a σ-finite measure, `μ ≤ c • ν`, has density at most `c`:
`dμ/dν ≤ c` holds `ν`-almost everywhere; if moreover `μ ≪ ν` and `μ` has a Lebesgue
decomposition with respect to `ν`, the converse holds, so the `L^∞(ν)` norm of `dμ/dν` is the
least such `c`. For `c = ENNReal.ofReal M` this gives a measurable
real density `f` with `0 ≤ f ≤ M` everywhere and `μ = f ν`.

A measure `μ` is absolutely continuous with respect to `ν` exactly when the reverse density
`dν/dμ` is positive `μ`-almost everywhere.

For `μ ≪ ν` and a threshold `C`, splitting a set at the level `C` of `dμ/dν` bounds its
`μ`-mass by `C` times its `ν`-mass plus the `μ`-mass of `{dμ/dν > C}`.

## Main results

* `MeasureTheory.Measure.ofReal_toReal_rnDeriv`: `ENNReal.ofReal ∘ (μ.rnDeriv ν ·).toReal`
  agrees `ν`-almost everywhere with `μ.rnDeriv ν` for σ-finite `μ`.
* `MeasureTheory.Measure.toReal_rnDeriv_pos`: `0 < (μ.rnDeriv ν ·).toReal` holds `μ`-almost
  everywhere when `μ ≪ ν`; `MeasureTheory.Measure.toReal_rnDeriv_pos'` is the same for
  `(ν.rnDeriv μ ·).toReal`.
* `MeasureTheory.Measure.toReal_rnDeriv_smul_add_smul`: the real density of `a • μ + b • ν` with
  respect to `ρ` is `a dμ/dρ + b dν/dρ` almost everywhere, and
  `MeasureTheory.Measure.mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one`: it is `1` for
  `ρ = a • μ + b • ν`.
* `MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`: `√(dμ/dν) ∈ L²(ν)` for finite `μ`.
* `MeasureTheory.Measure.eLpNorm_sqrt_toReal_rnDeriv_smul`:
  `‖√(dν/dκ) • f‖_{L²(κ)} = ‖f‖_{L²(ν)}` for `ν ≪ κ`;
  `MeasureTheory.Measure.aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff` is the corresponding
  statement for measurability and
  `MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv_smul_iff` the one for membership in `L²`.
* `MeasureTheory.Measure.AbsolutelyContinuous.ae_rnDeriv_ne_zero_imp_of_ae`: for `ν ≪ κ`, what holds
  `ν`-almost everywhere holds `κ`-almost everywhere on the set where `dν/dκ ≠ 0`.
* `MeasureTheory.Measure.integrable_sqrt_toReal_rnDeriv_mul`: `√(dμ/dκ · dν/dκ)` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.integrable_sq_sqrt_toReal_rnDeriv_sub`: `(√(dμ/dκ) - √(dν/dκ))²` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_rnDeriv_add_mul`,
  `MeasureTheory.Measure.rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_mul_rnDeriv_rpow`: for σ-finite
  measures, the weighted geometric mean `(dμ/dκ)^a (dν/dκ)^(1-a)` in terms of the one relative to
  `μ + ν`, `κ`-almost everywhere, and, if `a < 1` or `μ ≪ ν`, the one relative to `μ + ν` in terms
  of `dμ/dν`, `(μ + ν)`-almost everywhere.
* `MeasureTheory.Measure.rnDeriv_le_of_le_smul`: `dμ/dν ≤ c` almost everywhere if `μ ≤ c • ν`.
* `TauCeti.MeasureTheory.ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul`: if `ν ≤ Λ • μ` and the
  field `η` has norm at most one `ν`-almost everywhere, then `|-(dν/dμ) η| ≤ Λ` holds `μ`-almost
  everywhere.
* `MeasureTheory.Measure.eLpNorm_rnDeriv_top_le_iff`: for σ-finite `ν` and `μ ≪ ν` admitting a
  Lebesgue decomposition with respect to `ν`, `‖dμ/dν‖_∞ ≤ c` if and only if `μ ≤ c • ν`.
* `MeasureTheory.Measure.rnDeriv_le_rnDeriv_of_le`: `dμ₁/dν ≤ dμ₂/dν` almost everywhere if
  `μ₁ ≤ μ₂`.
* `MeasureTheory.Measure.ae_rnDeriv_smul_smul_eq_zero_iff`: multiplying `μ` and `ν` by constants
  in `(0, ∞)` does not change the zeros of `dμ/dν`, `ν`-almost everywhere, for arbitrary
  measures.
* `MeasureTheory.Measure.restrict_setOf_rnDeriv_pos_absolutelyContinuous`: where `dμ/dν` is
  positive, `ν` is absolutely continuous with respect to `μ`.
* `MeasureTheory.Measure.rnDeriv_rpow_mul_rnDeriv_rpow_smul_ae_eq`: rescaling `μ` by `c` and `ν`
  by `d` rescales the weighted geometric mean `(dμ/dκ)^a (dν/dκ)^(1-a)` by `c^a d^(1-a)`.
* `MeasureTheory.Measure.rnDeriv_le_inv_of_smul_le`: `dμ/dν ≤ c⁻¹` almost everywhere if
  `c • μ ≤ ν`.
* `MeasureTheory.Measure.exists_eq_withDensity_of_le_smul`: `μ ≤ M • ν` is `f ν` for a measurable
  `f` with values in `[0, M]`.
* `MeasureTheory.Measure.absolutelyContinuous_of_ae_rnDeriv_pos`: for arbitrary measures, `μ ≪ ν`
  if `0 < dν/dμ` holds `μ`-almost everywhere;
  `MeasureTheory.Measure.absolutelyContinuous_iff_ae_rnDeriv_pos` is the equivalence, for σ-finite
  `μ` and `ν` with a Lebesgue decomposition with respect to `μ`.
* `MeasureTheory.Measure.measure_le_mul_add_measure_lt_rnDeriv`,
  `MeasureTheory.Measure.measureReal_le_mul_add_measureReal_lt_rnDeriv`: for `μ ≪ ν`,
  `μ(A) ≤ C ν(A) + μ{dμ/dν > C}`.
* `MeasureTheory.Measure.measureReal_eq_setIntegral_rnDeriv_add_singularPart`: the mass of a set
  under a finite `μ` is the integral of `dμ/dν` plus the mass of the singular part.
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

/-- For σ-finite measures `μ ≪ ν`, the real Radon–Nikodym derivative `(ν.rnDeriv μ ·).toReal` of `ν`
with respect to `μ` is positive `μ`-almost everywhere. -/
theorem toReal_rnDeriv_pos' {μ ν : Measure α} [HaveLebesgueDecomposition ν μ] [SigmaFinite μ]
    [SigmaFinite ν] (hμν : μ ≪ ν) : ∀ᵐ x ∂μ, 0 < (ν.rnDeriv μ x).toReal := by
  filter_upwards [rnDeriv_pos' hμν, rnDeriv_lt_top ν μ] with x h0 htop
  exact ENNReal.toReal_pos h0.ne' htop.ne

/-- The real Radon–Nikodym derivative of a combination of two σ-finite measures with weights in
`ℝ≥0` is almost everywhere the combination of their real Radon–Nikodym derivatives. -/
theorem toReal_rnDeriv_smul_add_smul (μ ν ρ : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ρ] (a b : ℝ≥0) :
    (fun x ↦ ((a • μ + b • ν).rnDeriv ρ x).toReal) =ᵐ[ρ]
      fun x ↦ a * (μ.rnDeriv ρ x).toReal + b * (ν.rnDeriv ρ x).toReal := by
  filter_upwards [rnDeriv_add' (a • μ) (b • ν) ρ, rnDeriv_smul_left' μ ρ a,
    rnDeriv_smul_left' ν ρ b, μ.rnDeriv_lt_top ρ, ν.rnDeriv_lt_top ρ] with x hadd hμ hν hμt hνt
  rw [hadd, Pi.add_apply, hμ, hν]
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- The real Radon–Nikodym derivatives `u` and `v` of two σ-finite measures `μ` and `ν` with respect
to their combination `a • μ + b • ν` satisfy `a u + b v = 1` almost everywhere. -/
theorem mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one (μ ν : Measure α) [SigmaFinite μ]
    [SigmaFinite ν] (a b : ℝ≥0) :
    ∀ᵐ x ∂(a • μ + b • ν), a * (μ.rnDeriv (a • μ + b • ν) x).toReal +
      b * (ν.rnDeriv (a • μ + b • ν) x).toReal = 1 := by
  filter_upwards [toReal_rnDeriv_smul_add_smul μ ν (a • μ + b • ν) a b,
    (a • μ + b • ν).rnDeriv_self] with x hx h1
  rw [← hx, h1, ENNReal.toReal_one]

/-- The square root of the real Radon–Nikodym derivative is measurable. -/
theorem measurable_sqrt_toReal_rnDeriv (μ ν : Measure α) :
    Measurable (fun x ↦ √(μ.rnDeriv ν x).toReal) :=
  (μ.measurable_rnDeriv ν).ennreal_toReal.sqrt

/-- The square root of the real Radon–Nikodym derivative is almost everywhere strongly
measurable with respect to the reference measure. -/
theorem aestronglyMeasurable_sqrt_toReal_rnDeriv (μ ν : Measure α) :
    AEStronglyMeasurable (fun x ↦ √(μ.rnDeriv ν x).toReal) ν :=
  (μ.measurable_sqrt_toReal_rnDeriv ν).aestronglyMeasurable

/-- The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable,
whatever the reference measure `ν`: its square integrates to at most the mass of `μ`. -/
theorem memLp_two_sqrt_toReal_rnDeriv (μ ν : Measure α) [IsFiniteMeasure μ] :
    MemLp (fun x ↦ √(μ.rnDeriv ν x).toReal) 2 ν := by
  refine (memLp_two_iff_integrable_sq
    (μ.aestronglyMeasurable_sqrt_toReal_rnDeriv ν)).mpr ?_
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

/-- If `μ` is σ-finite, `ν ≤ Λ μ` and the field `η` has norm at most one `ν`-almost everywhere, then
`h = -(dν/dμ) η` has norm at most `Λ` at `μ`-almost every point. -/
theorem _root_.TauCeti.MeasureTheory.ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul {F : α → Type*}
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℝ (F x)] {μ ν : Measure α} [SigmaFinite μ]
    {Λ : ℝ≥0} (hν : ν ≤ Λ • μ) {η : (x : α) → F x} (hη : ∀ᵐ x ∂ν, ‖η x‖ ≤ 1) :
    ∀ᵐ x ∂μ, ‖-(ν.rnDeriv μ x).toReal • η x‖ ≤ Λ := by
  filter_upwards [rnDeriv_le_of_le_smul (μ := ν) (c := Λ) (by rwa [ENNReal.smul_def] at hν),
    ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := μ) (ae_iff.1 hη)] with x hx h0
  by_cases h1 : ‖η x‖ ≤ 1
  · rw [norm_smul, norm_neg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg h1).trans
      (ENNReal.toReal_mono ENNReal.coe_ne_top hx)
  · simp [h0 h1]

/-- **The essential supremum of a density is the least domination constant.** For `ν` σ-finite
and `μ ≪ ν` admitting a Lebesgue decomposition with respect to `ν`, the `L^∞(ν)` norm of the
Radon–Nikodym derivative `dμ/dν` is at most `c` exactly when `μ ≤ c • ν`. -/
theorem eLpNorm_rnDeriv_top_le_iff {μ ν : Measure α} [SigmaFinite ν] [μ.HaveLebesgueDecomposition ν]
    (h : μ ≪ ν) {c : ℝ≥0∞} : eLpNorm (μ.rnDeriv ν) ∞ ν ≤ c ↔ μ ≤ c • ν := by
  rw [eLpNorm_exponent_top (μ.measurable_rnDeriv ν).aestronglyMeasurable]
  simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self]
  refine ⟨fun hc ↦ ?_, fun hle ↦ ?_⟩
  · rw [← withDensity_rnDeriv_eq μ ν h, ← withDensity_const]
    exact withDensity_mono ((ENNReal.ae_le_essSup _).mono fun x hx ↦ hx.trans hc)
  · exact essSup_le_of_ae_le c (rnDeriv_le_of_le_smul hle)

/-- The Radon-Nikodym derivative is monotone in the measure: if `μ₁ ≤ μ₂` for σ-finite `μ₂`
and `ν`, then `dμ₁/dν ≤ dμ₂/dν` holds `ν`-almost everywhere. -/
theorem rnDeriv_le_rnDeriv_of_le {μ₁ μ₂ ν : Measure α} [SigmaFinite μ₂] [SigmaFinite ν]
    (h : μ₁ ≤ μ₂) : μ₁.rnDeriv ν ≤ᵐ[ν] μ₂.rnDeriv ν := by
  have := sigmaFinite_of_le μ₂ h
  -- Compare the densities with respect to `ξ = μ₂ + ν`, which dominates `μ₁`, `μ₂` and `ν`.
  have h₁ : μ₁ ≪ μ₂ + ν := (absolutelyContinuous_of_le h).add_right ν
  have h₂ : μ₂ ≪ μ₂ + ν := AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ₂ + ν := AbsolutelyContinuous.rfl.add_right' μ₂
  have hle : μ₁.rnDeriv (μ₂ + ν) ≤ᵐ[μ₂ + ν] μ₂.rnDeriv (μ₂ + ν) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ₁.measurable_rnDeriv _) fun s _ _ ↦ by
      rw [setLIntegral_rnDeriv h₁, setLIntegral_rnDeriv h₂]
      exact h s
  filter_upwards [rnDeriv_eq_div h₁ hν, rnDeriv_eq_div h₂ hν, hν.ae_le hle] with x hx₁ hx₂ hx
  rw [hx₁, hx₂]
  gcongr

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

/-- If the reverse density `dν/dμ` is positive `μ`-almost everywhere, then `μ` is absolutely
continuous with respect to `ν`. This holds for arbitrary measures, since
`μ ≪ μ.withDensity (dν/dμ) ≤ ν`. -/
theorem absolutelyContinuous_of_ae_rnDeriv_pos {μ ν : Measure α}
    (h : ∀ᵐ x ∂μ, 0 < ν.rnDeriv μ x) : μ ≪ ν :=
  (withDensity_absolutelyContinuous' (ν.measurable_rnDeriv μ).aemeasurable
    (h.mono fun _ hx ↦ hx.ne')).trans (withDensity_rnDeriv_le ν μ).absolutelyContinuous

/-- A measure `μ` is absolutely continuous with respect to `ν` exactly when the reverse density
`dν/dμ` is positive `μ`-almost everywhere. The forward direction is
`MeasureTheory.Measure.rnDeriv_pos'`; the converse holds for arbitrary measures
(`MeasureTheory.Measure.absolutelyContinuous_of_ae_rnDeriv_pos`). -/
theorem absolutelyContinuous_iff_ae_rnDeriv_pos {μ ν : Measure α} [HaveLebesgueDecomposition ν μ]
    [SigmaFinite μ] : μ ≪ ν ↔ ∀ᵐ x ∂μ, 0 < ν.rnDeriv μ x :=
  ⟨rnDeriv_pos', absolutelyContinuous_of_ae_rnDeriv_pos⟩

/-- Multiplying two measures by constants in `(0, ∞)` does not change the zeros of the density of
the first with respect to the second, up to a null set. The measures are arbitrary: they need not
be σ-finite. -/
theorem ae_rnDeriv_smul_smul_eq_zero_iff (μ ν : Measure α) {c d : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc : c ≠ ∞) (hd₀ : d ≠ 0) (hd : d ≠ ∞) :
    ∀ᵐ x ∂ν, (c • μ).rnDeriv (d • ν) x = 0 ↔ μ.rnDeriv ν x = 0 := by
  by_cases h : μ.HaveLebesgueDecomposition ν
  · obtain ⟨hm, hs, hadd⟩ := haveLebesgueDecomposition_spec μ ν
    have hm' := measurable_rnDeriv (c • μ) (d • ν)
    have hcd : d⁻¹ * c ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hd) hc₀
    -- The density `(c / d) dμ/dν` represents the absolutely continuous part of `c • μ`.
    have key : (d • ν).withDensity ((d⁻¹ * c) • μ.rnDeriv ν) =
        (d • ν).withDensity ((c • μ).rnDeriv (d • ν)) := by
      refine eq_withDensity_rnDeriv (hm.const_smul _)
        ((hs.smul c).mono_ac .rfl smul_absolutelyContinuous) ?_
      have hscalar : d * (d⁻¹ * c) = c := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hd₀ hd, one_mul]
      rw [withDensity_smul_measure, withDensity_smul _ hm, smul_smul, hscalar, ← smul_add, ← hadd]
    -- Two densities of the same measure vanish at the same points.
    have h₁ := (ae_withDensity_iff (hm.const_smul (d⁻¹ * c))).mp
      (key ▸ (ae_withDensity_iff hm').mpr (ae_of_all _ fun _ hx ↦ hx))
    have h₂ := (ae_withDensity_iff hm').mp
      (key ▸ (ae_withDensity_iff (hm.const_smul (d⁻¹ * c))).mpr (ae_of_all _ fun _ hx ↦ hx))
    filter_upwards [(absolutelyContinuous_smul hd₀).ae_le h₁,
      (absolutelyContinuous_smul hd₀).ae_le h₂] with x hx₁ hx₂
    simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hcd, false_or] at hx₁ hx₂
    exact not_iff_not.mp ⟨hx₂, hx₁⟩
  · -- Neither pair has a Lebesgue decomposition, and both densities are `0`.
    have h' : ¬(c • μ).HaveLebesgueDecomposition (d • ν) := fun h' ↦ h <| by
      lift d to ℝ≥0 using hd
      have hd' : d ≠ 0 := by simpa using hd₀
      have := haveLebesgueDecompositionSMulRight (c⁻¹ • c • μ) ((d : ℝ≥0∞) • ν) d⁻¹
      have hμ : c⁻¹ • c • μ = μ := by rw [smul_smul, ENNReal.inv_mul_cancel hc₀ hc, one_smul]
      have hν : d⁻¹ • (d : ℝ≥0∞) • ν = ν := by
        rw [← ENNReal.smul_def, smul_smul, inv_mul_cancel₀ hd', one_smul]
      rwa [hμ, hν] at this
    simp [rnDeriv_of_not_haveLebesgueDecomposition h, rnDeriv_of_not_haveLebesgueDecomposition h']

/-- On the set where the density `dμ/dν` is positive, `ν` is absolutely continuous with respect to
`μ`. The measures are arbitrary. -/
theorem restrict_setOf_rnDeriv_pos_absolutelyContinuous (μ ν : Measure α) :
    ν.restrict {x | 0 < μ.rnDeriv ν x} ≪ μ := by
  have hA : MeasurableSet {x | 0 < μ.rnDeriv ν x} :=
    measurableSet_lt measurable_const (μ.measurable_rnDeriv ν)
  refine (withDensity_absolutelyContinuous' (f := μ.rnDeriv ν) (by fun_prop)
    ((ae_restrict_mem hA).mono fun x hx ↦ ne_of_gt hx)).trans ?_
  rw [← restrict_withDensity hA]
  exact absolutelyContinuous_of_le (restrict_le_self.trans (withDensity_rnDeriv_le μ ν))

/-- For `ν ≪ κ`, a property that holds `ν`-almost everywhere holds at `κ`-almost every point where
the density `dν/dκ` does not vanish. -/
theorem AbsolutelyContinuous.ae_rnDeriv_ne_zero_imp_of_ae {ν κ : Measure α}
    [HaveLebesgueDecomposition ν κ] (hνκ : ν ≪ κ) {P : α → Prop} (hP : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂κ, ν.rnDeriv κ x ≠ 0 → P x := by
  rwa [← ae_withDensity_iff (measurable_rnDeriv ν κ), withDensity_rnDeriv_eq _ _ hνκ]

/-- Changing the reference measure in a weighted geometric mean of two densities: for σ-finite `μ`,
`ν` and `κ`, the function `(dμ/dκ)^a (dν/dκ)^(1-a)` is, `κ`-almost everywhere, `p^a q^(1-a)`
multiplied by the density of `μ + ν` with respect to `κ`, where `p` and `q` are the densities of `μ`
and `ν` relative to `μ + ν`. -/
theorem rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_rnDeriv_add_mul (μ ν κ : Measure α) [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite κ] (a : ℝ) :
    (fun x ↦ μ.rnDeriv κ x ^ a * ν.rnDeriv κ x ^ (1 - a)) =ᵐ[κ] fun x ↦
      (μ + ν).rnDeriv κ x * (μ.rnDeriv (μ + ν) x ^ a * ν.rnDeriv (μ + ν) x ^ (1 - a)) := by
  -- With `r = d(μ + ν)/dκ`, `dμ/dκ = p r` and `dν/dκ = q r`, and
  -- `(p r)^a (q r)^(1-a) = r p^a q^(1-a)` where `0 < r < ∞`; where `r = 0` both sides vanish.
  filter_upwards [rnDeriv_mul_rnDeriv (κ := κ) (absolutelyContinuous_self_add μ ν),
    rnDeriv_mul_rnDeriv (κ := κ) (absolutelyContinuous_add_self μ ν),
    (μ + ν).rnDeriv_lt_top κ] with x hμx hνx hr
  rw [← hμx, ← hνx, Pi.mul_apply, Pi.mul_apply]
  set r := (μ + ν).rnDeriv κ x
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, mul_zero, zero_mul, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
  rw [ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne,
    ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne, mul_mul_mul_comm,
    ← ENNReal.rpow_add _ _ hr0 hr.ne, add_sub_cancel, ENNReal.rpow_one, mul_comm]

/-- Rescaling σ-finite `μ` by `c` and `ν` by `d`, with `c, d ∈ [0, ∞)`, rescales the weighted
geometric mean `(dμ/dκ)^a (dν/dκ)^(1-a)` of their densities relative to a σ-finite measure `κ` by
`c^a d^(1-a)`, `κ`-almost everywhere. -/
theorem rnDeriv_rpow_mul_rnDeriv_rpow_smul_ae_eq (μ ν κ : Measure α) [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite κ] (a : ℝ) {c d : ℝ≥0∞} (hc : c ≠ ∞) (hd : d ≠ ∞) :
    (fun x ↦ (c • μ).rnDeriv κ x ^ a * (d • ν).rnDeriv κ x ^ (1 - a)) =ᵐ[κ] fun x ↦
      c ^ a * d ^ (1 - a) * (μ.rnDeriv κ x ^ a * ν.rnDeriv κ x ^ (1 - a)) := by
  filter_upwards [μ.rnDeriv_smul_left_of_ne_top' κ hc, ν.rnDeriv_smul_left_of_ne_top' κ hd,
    μ.rnDeriv_lt_top κ, ν.rnDeriv_lt_top κ] with x hμ hν hp hq
  rw [hμ, hν, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_rpow_of_ne_top hc hp.ne, ENNReal.mul_rpow_of_ne_top hd hq.ne, mul_mul_mul_comm]

/-- If `a < 1`, or if `μ ≪ ν`, the weighted geometric mean `p^a q^(1-a)` of the densities `p` and
`q` of σ-finite `μ` and `ν` relative to `μ + ν` is `q (dμ/dν)^a`, `(μ + ν)`-almost everywhere. -/
theorem rnDeriv_rpow_mul_rnDeriv_rpow_ae_eq_mul_rnDeriv_rpow {μ ν : Measure α} [SigmaFinite μ]
    [SigmaFinite ν] {a : ℝ} (h : a < 1 ∨ μ ≪ ν) :
    (fun x ↦ μ.rnDeriv (μ + ν) x ^ a * ν.rnDeriv (μ + ν) x ^ (1 - a)) =ᵐ[μ + ν] fun x ↦
      ν.rnDeriv (μ + ν) x * μ.rnDeriv ν x ^ a := by
  have hν := absolutelyContinuous_add_self μ ν
  -- Where `dν/d(μ + ν)` vanishes, so does the geometric mean.
  have h0 : ∀ᵐ x ∂(μ + ν), ν.rnDeriv (μ + ν) x = 0 →
      μ.rnDeriv (μ + ν) x ^ a * ν.rnDeriv (μ + ν) x ^ (1 - a) = 0 := by
    rcases h with ha | hμν
    · exact ae_of_all _ fun x hq ↦ by rw [hq, ENNReal.zero_rpow_of_pos (sub_pos.mpr ha), mul_zero]
    · filter_upwards [ae_rnDeriv_eq_zero_imp (κ := μ + ν) hμν] with x hx hq
      rw [hx hq, hq, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
  filter_upwards [h0, hν.ae_rnDeriv_ne_zero_imp_of_ae (μ.rnDeriv_eq_div_rnDeriv_add ν),
    ν.rnDeriv_lt_top (μ + ν)] with x h0x hx hq
  by_cases hq0 : ν.rnDeriv (μ + ν) x = 0
  · rw [h0x hq0, hq0, zero_mul]
  rw [hx hq0, div_eq_mul_inv,
    ENNReal.mul_rpow_of_ne_zero_of_ne_top _ (ENNReal.inv_ne_zero.mpr hq.ne)
      (ENNReal.inv_ne_top.mpr hq0), ENNReal.inv_rpow, ENNReal.rpow_sub _ _ hq0 hq.ne,
    ENNReal.rpow_one, div_eq_mul_inv]
  ring

/-- For σ-finite `ν`, the square root of the real density `dν/dκ` vanishes `κ`-almost everywhere
exactly where the density does. -/
theorem ae_sqrt_toReal_rnDeriv_eq_zero_iff (ν κ : Measure α) [SigmaFinite ν] :
    ∀ᵐ x ∂κ, √(ν.rnDeriv κ x).toReal = 0 ↔ ν.rnDeriv κ x = 0 := by
  filter_upwards [rnDeriv_lt_top ν κ] with x hx
  rw [Real.sqrt_eq_zero ENNReal.toReal_nonneg, ENNReal.toReal_eq_zero_iff, or_iff_left hx.ne]

/-- For `ν ≪ κ`, multiplication by `√(dν/dκ)` takes functions that agree `ν`-almost everywhere to
functions that agree `κ`-almost everywhere. -/
theorem AbsolutelyContinuous.sqrt_toReal_rnDeriv_smul_ae_eq {E : Type*} [Zero E]
    [SMulWithZero ℝ E] {ν κ : Measure α} [HaveLebesgueDecomposition ν κ] (hνκ : ν ≪ κ)
    {f g : α → E} (hfg : f =ᵐ[ν] g) :
    (fun x ↦ √(ν.rnDeriv κ x).toReal • f x) =ᵐ[κ] fun x ↦ √(ν.rnDeriv κ x).toReal • g x := by
  filter_upwards [hνκ.ae_rnDeriv_ne_zero_imp_of_ae hfg] with x hx
  by_cases h0 : ν.rnDeriv κ x = 0
  · simp [h0]
  · rw [hx h0]

/-- For `ν ≪ κ`, a function `f` is `ν`-almost everywhere strongly measurable exactly when
`√(dν/dκ) • f` is `κ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν κ : Measure α} [SigmaFinite ν] [HaveLebesgueDecomposition ν κ]
    (hνκ : ν ≪ κ) {f : α → E} :
    AEStronglyMeasurable (fun x ↦ √(ν.rnDeriv κ x).toReal • f x) κ ↔
      AEStronglyMeasurable f ν := by
  have hw := (ν.measurable_rnDeriv κ).ennreal_toReal.sqrt
  constructor
  · -- `ν`-almost everywhere the density is positive, so `f = (√(dν/dκ))⁻¹ • √(dν/dκ) • f`
    refine fun hf ↦ ((hw.inv.aestronglyMeasurable.smul hf).mono_ac hνκ).congr ?_
    filter_upwards [toReal_rnDeriv_pos hνκ] with x hx
    exact inv_smul_smul₀ (Real.sqrt_pos.mpr hx).ne' _
  · -- `ν = (dν/dκ) κ`, so `(dν/dκ) • f` is `κ`-measurable, and
    -- `√(dν/dκ) • f = (√(dν/dκ))⁻¹ • (dν/dκ) • f`
    intro hf
    have hν : ν = κ.withDensity fun x ↦ ((ν.rnDeriv κ x).toNNReal : ℝ≥0∞) := by
      conv_lhs => rw [← withDensity_rnDeriv_eq ν κ hνκ]
      refine withDensity_congr_ae ?_
      filter_upwards [ν.rnDeriv_lt_top κ] with x hx
      exact (ENNReal.coe_toNNReal hx.ne).symm
    rw [hν, aestronglyMeasurable_withDensity_iff (ν.measurable_rnDeriv κ).ennreal_toNNReal] at hf
    refine (hw.inv.aestronglyMeasurable.smul hf).congr (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.coe_toNNReal_eq_toReal, Pi.smul_apply', Pi.inv_apply, smul_smul]
    congr 1
    rw [inv_mul_eq_div, Real.div_sqrt]

/-- **Change of reference measure in `L²`.** For `ν ≪ κ`, multiplication by the square-root density
`√(dν/dκ)` is an isometry from `L²(ν; E)` into `L²(κ; E)`: `‖√(dν/dκ) • f‖_{L²(κ)} = ‖f‖_{L²(ν)}`
for every `f`, both sides being `∞` when `f` is not `ν`-almost everywhere strongly measurable. -/
theorem eLpNorm_sqrt_toReal_rnDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν κ : Measure α} [SigmaFinite ν] [HaveLebesgueDecomposition ν κ] (hνκ : ν ≪ κ) (f : α → E) :
    eLpNorm (fun x ↦ √(ν.rnDeriv κ x).toReal • f x) 2 κ = eLpNorm f 2 ν := by
  by_cases hf : AEStronglyMeasurable f ν
  · have hf' := (aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff hνκ).mpr hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
    congr 1
    conv_rhs => rw [← withDensity_rnDeriv_eq ν κ hνκ]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (ν.measurable_rnDeriv κ)
      (ν.rnDeriv_lt_top κ)]
    refine lintegral_congr_ae ?_
    filter_upwards [ofReal_toReal_rnDeriv ν κ] with x hx
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.mul_apply, eNorm_smul, mul_pow]
    rw [← eNorm_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      hx]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable
      (mt (aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff hνκ).mp hf)]

/-- For `ν ≪ κ`, a function `f` is in `L²(ν)` exactly when `√(dν/dκ) • f` is in `L²(κ)`. -/
theorem memLp_two_sqrt_toReal_rnDeriv_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν κ : Measure α} [SigmaFinite ν] [HaveLebesgueDecomposition ν κ]
    (hνκ : ν ≪ κ) {f : α → E} :
    MemLp (fun x ↦ √(ν.rnDeriv κ x).toReal • f x) 2 κ ↔ MemLp f 2 ν := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_sqrt_toReal_rnDeriv_smul hνκ]

/-- For `μ ≪ ν`, the `μ`-mass of a measurable set `A` is at most `C ν(A)` plus the `μ`-mass of
the set where `dμ/dν > C`. -/
theorem measure_le_mul_add_measure_lt_rnDeriv {μ ν : Measure α} [HaveLebesgueDecomposition μ ν]
    (hμν : μ ≪ ν) {A : Set α} (hA : MeasurableSet A) (C : ℝ≥0) :
    μ A ≤ C * ν A + μ {x | (C : ℝ≥0∞) < μ.rnDeriv ν x} := by
  set B := {x | (C : ℝ≥0∞) < μ.rnDeriv ν x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_rnDeriv _ _)
  calc μ A ≤ μ (A \ B) + μ B :=
        (measure_mono (Set.subset_union_left.trans Set.sdiff_union_self.symm.subset)).trans
          (measure_union_le _ _)
    _ = (∫⁻ x in A \ B, μ.rnDeriv ν x ∂ν) + μ B := by
        rw [setLIntegral_rnDeriv' hμν (hA.diff hB)]
    _ ≤ (∫⁻ _ in A \ B, (C : ℝ≥0∞) ∂ν) + μ B := by
        gcongr 1
        exact setLIntegral_mono' (hA.diff hB) fun x hx ↦ not_lt.1 hx.2
    _ ≤ C * ν A + μ B := by
        rw [setLIntegral_const]
        gcongr
        exact Set.sdiff_subset

/-- For finite measures `μ ≪ ν`, the real `μ`-mass of a measurable set `A` is at most `C ν(A)`
plus the real `μ`-mass of the set where `dμ/dν > C`. -/
theorem measureReal_le_mul_add_measureReal_lt_rnDeriv {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) {A : Set α} (hA : MeasurableSet A) (C : ℝ≥0) :
    μ.real A ≤ C * ν.real A + μ.real {x | (C : ℝ≥0∞) < μ.rnDeriv ν x} := by
  have h := ENNReal.toReal_mono (by finiteness) (measure_le_mul_add_measure_lt_rnDeriv hμν hA C)
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.coe_toReal] at h

/-- For a finite measure `μ` and a σ-finite measure `ν`, the `μ`-mass of a set splits into the
integral of `dμ/dν` and the mass of the singular part. -/
theorem measureReal_eq_setIntegral_rnDeriv_add_singularPart (μ ν : Measure α) [IsFiniteMeasure μ]
    [SigmaFinite ν] (s : Set α) :
    μ.real s = ∫ x in s, (μ.rnDeriv ν x).toReal ∂ν + (μ.singularPart ν).real s := by
  rw [setIntegral_toReal_rnDeriv_eq_withDensity, add_comm, ← measureReal_add_apply,
    ← haveLebesgueDecomposition_add]

end MeasureTheory.Measure
