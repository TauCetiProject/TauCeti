/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.IntervalKernel
public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Mild solutions of the stochastic heat equation on an interval with Robin boundary conditions

Let `ξ` be a space-time white noise on `ℝ × [0, L]`. This file defines the mild solutions of the
stochastic heat equation

`∂_t Z = (κ/2) ∂²_x Z + β Z ξ` on `(t₀, t₀ + T] × [0, L]`, with `∂_x Z(t, 0) = μ Z(t, 0)` and
`∂_x Z(t, L) = ν Z(t, L)`,

whose initial datum is a random finite measure on `[0, L]`. Both boundary conditions prescribe the
derivative in the direction of increasing `x`; the Neumann problem is `μ = ν = 0`. The length `L`
and the diffusivity `κ` are meant to be positive, and this overview assumes it; a theorem states the
hypotheses where it needs them.

The kernel is `p_(κt)(x, y)`, where `p` is `TauCeti.intervalRobinHeatKernel L μ ν`, the kernel of
`∂_t = ½ ∂²_x` with these conditions. The noise is white noise for the restriction of Lebesgue
measure to `[0, L]`; a white noise on `ℝ × ℝ` restricts to one
(`TauCeti.IsSpaceTimeWhiteNoise.restrict`). The initial data are measures on `ℝ` that give no mass
to the complement of `[0, L]`.

The kernel has finite energy `∫_(0,r) ∫₀ᴸ p_(κ(r-s))(x, y)² dy ds`, uniformly in `x`. Hence a
solution with bounded second moments, `sup E Z(r, x)² < ∞`, has the mean `∫ p_(κr)(x, y) Z₀(dy)` for
a deterministic datum. This is the class in which Corwin and Shen prove existence and uniqueness,
for `L = 1`, `μ ≥ 0 ≥ ν` and suitable continuous initial data. Existence for `β ≠ 0` and uniqueness
are not treated here.

## Main definitions

* `TauCeti.IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z`: the field `Z` is a mild solution on
  the interval. The class of fields with bounded second moments is
  `TauCeti.HasSecondMomentBigO P T (Icc 0 L) 1`.

## Main results

* `TauCeti.isRobinWalshMildSolution_iff`: the definition without the integrability of the kernel,
  which is automatic.
* `TauCeti.IsRobinWalshMildSolution.add`, `TauCeti.IsRobinWalshMildSolution.mul_of_measurable_zero`,
  `TauCeti.IsRobinWalshMildSolution.const_smul`,
  `TauCeti.isRobinWalshMildSolution_translateTime_iff` and
  `TauCeti.isRobinWalshMildSolution_smul_noise_iff`: superposition, random factors known at the
  initial time, translation in time, and factors of the noise.
* `TauCeti.exists_lintegral_enorm_intervalRobinHeatKernel_sq_timeMeasure_le`,
  `TauCeti.exists_lintegral_enorm_intervalRobinHeatKernel_mul_sq_timeMeasure_le`: the energy of the
  kernel, and of a product of two kernels.
* `TauCeti.IsRobinWalshMildSolution.integral_eq`,
  `TauCeti.IsRobinWalshMildSolution.lintegral_enorm_sq_eq`: the mean and the second moment of a
  solution with bounded second moments.
* `TauCeti.isRobinWalshMildSolution_integral`: for `β = 0` the Robin heat flow of a finite measure
  is a solution.
* `TauCeti.isRobinWalshMildSolution_exp`: for `β = 0` and `μ = ν = c` the solution
  `exp (c² κ r / 2) exp (c x)` from the datum `exp (c y) dy`, and
  `TauCeti.isRobinWalshMildSolution_const`: the constant solutions of the Neumann problem.
* `TauCeti.IsRobinWalshMildSolution.integral_eq_exp`: the mean from the datum `exp (c y) dy`,
  for any coupling.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 4.1 and (100)–(101).
* I. Corwin, H. Shen, *Open ASEP in the weakly asymmetric regime*, Comm. Pure Appl. Math. 71 (2018),
  arXiv:1610.04931, Definition 2.5 and Proposition 2.7, on `[0, 1]`, with `μ = A` and `ν = -B`.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {L μ ν κ β t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Icc 0 L))) → Ω → ℝ}
  {r T : ℝ≥0} {x : ℝ} {Z₀ Z₀' : Ω → Measure ℝ} {Z Z' : ℝ≥0 → ℝ → Ω → ℝ} {μ₀ : Measure ℝ}

/-- **Mild solutions on an interval.** The random field `Z` is a mild solution on
`(t₀, t₀ + T] × [0, L]`, with times counted from `t₀`, of the stochastic heat equation
`∂_t Z = (κ/2) ∂²_x Z + β Z ξ` with the boundary conditions `∂_x Z(t, 0) = μ Z(t, 0)` and
`∂_x Z(t, L) = ν Z(t, L)`, driven by the noise `W` on `ℝ × [0, L]`, with initial datum the random
finite measure `Z₀` on `[0, L]`. The values of `Z` off `[0, L]` play no role. The definition is
meant for `L > 0` and `κ > 0`. -/
structure IsRobinWalshMildSolution (L μ ν κ β : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Icc 0 L))) → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) (Z₀ : Ω → Measure ℝ) (Z : ℝ≥0 → ℝ → Ω → ℝ) : Prop
    extends IsWalshMildSolution (fun t ↦ intervalRobinHeatKernel L μ ν (κ * t)) (Icc 0 L) β ℱ t₀ W
      P T Z₀ Z where
  /-- The initial datum has finite mass. -/
  ae_isFiniteMeasure : ∀ᵐ ω ∂P, IsFiniteMeasure (Z₀ ω)
  /-- The initial datum lives on the interval. -/
  ae_measure_compl : ∀ᵐ ω ∂P, Z₀ ω (Icc 0 L)ᶜ = 0

/-- A random field is a mild solution on the interval when it is predictable, the initial datum is a
finite measure on the interval that is known at the initial time, and almost surely `Z(r, x)` is the
Robin heat flow of the initial datum plus `β` times the stochastic convolution. -/
theorem isRobinWalshMildSolution_iff : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z ↔
    IsPredictableField ℱ Z ∧ Measurable[ℱ 0] Z₀ ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (Z₀ ω)) ∧
      (∀ᵐ ω ∂P, Z₀ ω (Icc 0 L)ᶜ = 0) ∧
        ∀ r ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, ∃ I : Ω → ℝ, IsWalshIntegral ℱ t₀ W P r
          (duhamelField (fun t ↦ intervalRobinHeatKernel L μ ν (κ * t)) r x Z) I ∧
            Z r x =ᵐ[P] fun ω ↦
              (∫ y, intervalRobinHeatKernel L μ ν (κ * r) x y ∂Z₀ ω) + β * I ω :=
  ⟨fun h ↦ ⟨h.isPredictableField, h.measurable_initial, h.ae_isFiniteMeasure, h.ae_measure_compl,
    h.exists_isWalshIntegral⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨⟨h₁, h₂, fun _ _ _ _ ↦ h₃.mono fun _ _ ↦
      integrable_intervalRobinHeatKernel (by finiteness) .., h₅⟩, h₃, h₄⟩⟩

/-- **Translation in time.** The mild solutions after `t₀ + c` driven by the noise translated by `c`
are the mild solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isRobinWalshMildSolution_translateTime_iff (c : ℝ) :
    IsRobinWalshMildSolution L μ ν κ β ℱ (t₀ + c) (fun φ ↦ W (translateTime _ c φ)) P T Z₀ Z ↔
      IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z :=
  ⟨fun h ↦ ⟨(isWalshMildSolution_translateTime_iff c).1 h.toIsWalshMildSolution,
      h.ae_isFiniteMeasure, h.ae_measure_compl⟩,
    fun h ↦ ⟨(isWalshMildSolution_translateTime_iff c).2 h.toIsWalshMildSolution,
      h.ae_isFiniteMeasure, h.ae_measure_compl⟩⟩

/-- **Multiples of the noise.** For `c ≠ 0` the solutions with the coupling `β` driven by the noise
`c W` are the solutions with the coupling `β c` driven by the noise `W`. -/
theorem isRobinWalshMildSolution_smul_noise_iff {c : ℝ} (hc : c ≠ 0) :
    IsRobinWalshMildSolution L μ ν κ β ℱ t₀ (c • W) P T Z₀ Z ↔
      IsRobinWalshMildSolution L μ ν κ (β * c) ℱ t₀ W P T Z₀ Z :=
  ⟨fun h ↦ ⟨(isWalshMildSolution_smul_noise_iff hc).1 h.toIsWalshMildSolution,
      h.ae_isFiniteMeasure, h.ae_measure_compl⟩,
    fun h ↦ ⟨(isWalshMildSolution_smul_noise_iff hc).2 h.toIsWalshMildSolution,
      h.ae_isFiniteMeasure, h.ae_measure_compl⟩⟩

namespace IsRobinWalshMildSolution

/-- A solution up to the time `T` is a solution up to every earlier time. -/
theorem mono (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z) {S : ℝ≥0} (hS : S ≤ T) :
    IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P S Z₀ Z :=
  ⟨hZ.toIsWalshMildSolution.mono hS Subset.rfl, hZ.ae_isFiniteMeasure, hZ.ae_measure_compl⟩

/-- **Modifications.** A predictable field that agrees with a solution almost surely at every time
in `(0, T]` and every point of `[0, L]` is a solution. -/
theorem congr [SFinite P] (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsPredictableField ℱ Z') (h : ∀ r ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, Z r x =ᵐ[P] Z' r x) :
    IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z' :=
  ⟨hZ.toIsWalshMildSolution.congr (fun x _ ↦ by fun_prop) (ae_restrict_mem measurableSet_Icc) hZ' h,
    hZ.ae_isFiniteMeasure, hZ.ae_measure_compl⟩

/-- **Superposition.** The sum of two solutions driven by the same noise is a solution, whose
initial datum is the sum of the initial data. -/
protected theorem add (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀' Z') :
    IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T (Z₀ + Z₀') (Z + Z') := by
  refine ⟨hZ.toIsWalshMildSolution.add hZ'.toIsWalshMildSolution, ?_, ?_⟩
  · filter_upwards [hZ.ae_isFiniteMeasure, hZ'.ae_isFiniteMeasure] with ω _ _
    rw [Pi.add_apply]
    infer_instance
  · filter_upwards [hZ.ae_measure_compl, hZ'.ae_measure_compl] with ω h h'
    simp [h, h']

/-- **Random factors.** A nonnegative factor `c` known at the initial time may multiply a solution
and its initial datum. -/
theorem mul_of_measurable_zero (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0} (hc : Measurable[ℱ 0] c) :
    IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω)
      (fun s y ω ↦ c ω * Z s y ω) :=
  ⟨hZ.toIsWalshMildSolution.mul_of_measurable_zero hW hc,
    hZ.ae_isFiniteMeasure.mono fun _ _ ↦ inferInstance,
    hZ.ae_measure_compl.mono fun _ h ↦ by simp [h]⟩

/-- Nonnegative multiples of a solution are solutions. -/
protected theorem const_smul (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z) (c : ℝ≥0) :
    IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T (c • Z₀) (c • Z) :=
  ⟨hZ.toIsWalshMildSolution.const_smul c,
    hZ.ae_isFiniteMeasure.mono fun ω _ ↦ by rw [Pi.smul_apply]; infer_instance,
    hZ.ae_measure_compl.mono fun _ h ↦ by simp [h]⟩

end IsRobinWalshMildSolution

/-! ### The energy of the kernel and the moments of solutions -/

/-- The lower integral of the squared kernel over `(0, r] × [0, L]`, as an iterated integral in real
time. -/
private theorem lintegral_enorm_intervalRobinHeatKernel_sq_timeMeasure (L μ ν κ : ℝ) (r : ℝ≥0)
    (x : ℝ) :
    ∫⁻ z, ‖intervalRobinHeatKernel L μ ν (κ * z.1) x z.2‖ₑ ^ 2
      ∂(Probability.timeMeasure r).prod (volume.restrict (Icc 0 L)) =
      ∫⁻ t in Ioc 0 (r : ℝ), ∫⁻ y in Icc 0 L, ‖intervalRobinHeatKernel L μ ν (κ * t) x y‖ₑ ^ 2 := by
  rw [lintegral_prod _ (by fun_prop), ← Probability.map_coe_timeMeasure,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map]

/-- **The energy of the kernel.** Up to the time `T` the energy
`∫_(0,r) ∫₀ᴸ p_(κ(r-s))(x, y)² dy ds` of the kernel is bounded uniformly in `x` and `r ≤ T`. -/
theorem exists_lintegral_enorm_intervalRobinHeatKernel_sq_timeMeasure_le (L μ ν κ : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ r ≤ T, ∀ x, ∫⁻ z, ‖intervalRobinHeatKernel L μ ν (κ * (r - z.1)) x z.2‖ₑ ^ 2
      ∂(Probability.timeMeasure r).prod (volume.restrict (Icc 0 L)) ≤ C := by
  obtain ⟨C, hC⟩ := exists_lintegral_enorm_intervalRobinHeatKernel_sq_le L μ ν κ T
  refine ⟨C, fun r hr x ↦ le_trans ?_ (hC x)⟩
  rw [lintegral_prod _ (by fun_prop), Probability.lintegral_sub_coe_timeMeasure r
    fun u ↦ ∫⁻ y in Icc 0 L, ‖intervalRobinHeatKernel L μ ν (κ * u) x y‖ₑ ^ 2]
  exact lintegral_mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by exact_mod_cast hr)))

/-- **The energy of a product of two kernels.** For every `r` the energy
`∫_(0,r) ∫₀ᴸ (p_(κ(r-s))(x, y) p_(κs)(y, z))² dy ds` is bounded uniformly in `x` and `z`. -/
theorem exists_lintegral_enorm_intervalRobinHeatKernel_mul_sq_timeMeasure_le (L μ ν κ : ℝ)
    (r : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ x z, ∫⁻ p, ‖intervalRobinHeatKernel L μ ν (κ * (r - p.1)) x p.2 *
      intervalRobinHeatKernel L μ ν (κ * p.1) p.2 z‖ₑ ^ 2
        ∂(Probability.timeMeasure r).prod (volume.restrict (Icc 0 L)) ≤ C := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact ⟨0, fun x z ↦ by simp [mul_nonpos_of_nonpos_of_nonneg hκ (NNReal.coe_nonneg _)]⟩
  rcases eq_zero_or_pos r with rfl | hr
  · refine ⟨0, fun x z ↦ (lintegral_eq_zero_of_ae_eq_zero ?_).le⟩
    filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod _ 0] with p hp
    exact absurd (hp.1.trans_le hp.2) (lt_irrefl _)
  have : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  obtain ⟨M, hM⟩ := exists_abs_intervalRobinHeatKernel_le L μ ν (t₁ := κ * (r / 2)) (by positivity)
    (κ * r)
  obtain ⟨C, hC⟩ := exists_lintegral_enorm_intervalRobinHeatKernel_sq_timeMeasure_le L μ ν κ r
  obtain ⟨C', hC'⟩ := exists_lintegral_enorm_intervalRobinHeatKernel_sq_le L μ ν κ r
  have hM' {t : ℝ} (ht : t ∈ Icc (r / 2 : ℝ) r) (x y : ℝ) :
      ‖intervalRobinHeatKernel L μ ν (κ * t) x y‖ₑ ≤ M := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_of_le_toReal (hM _ ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩ x y)
  refine ⟨M ^ 2 * (C + C'), fun x z ↦ ?_⟩
  -- one of the two times `r - s` and `s` is at least `r / 2`, so one of the factors is at most `M`
  calc _ ≤ ∫⁻ p, (M : ℝ≥0∞) ^ 2 * (‖intervalRobinHeatKernel L μ ν (κ * (r - p.1)) x p.2‖ₑ ^ 2 +
        ‖intervalRobinHeatKernel L μ ν (κ * p.1) z p.2‖ₑ ^ 2)
          ∂(Probability.timeMeasure r).prod (volume.restrict (Icc 0 L)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod _ r] with p hp
        have hp₀ : (0 : ℝ) < p.1 := NNReal.coe_pos.2 hp.1
        have hp₁ : (p.1 : ℝ) ≤ r := by exact_mod_cast hp.2
        rw [eNorm_mul, mul_pow, intervalRobinHeatKernel_comm L μ ν _ p.2 z, mul_add]
        rcases le_total (p.1 : ℝ) (r / 2) with h | h
        · refine le_add_left ?_
          gcongr
          exact hM' ⟨by linarith, by linarith⟩ _ _
        · refine le_add_right ?_
          rw [mul_comm]
          gcongr
          exact hM' ⟨h, hp₁⟩ _ _
    _ ≤ (M : ℝ≥0∞) ^ 2 * (C + C') := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_enorm_intervalRobinHeatKernel_sq_timeMeasure]
        gcongr
        exacts [hC r le_rfl x, hC' z]
    _ = _ := by norm_cast

/-- If the second moments of a jointly measurable field are bounded on `(0, T] × [0, L]`, then the
integrand of the stochastic integral in the heat equation on the interval has finite mean energy. -/
theorem HasSecondMomentBigO.lintegral_fieldEnergy_duhamelField_intervalRobinHeatKernel_ne_top
    [SFinite P] (h : HasSecondMomentBigO P T (Icc 0 L) 1 Z)
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod (volume.restrict (Icc 0 L)))) (hr : r ≤ T)
    (μ ν κ x : ℝ) :
    ∫⁻ ω, (volume.restrict (Icc 0 L)).fieldEnergy
      (duhamelField (fun t ↦ intervalRobinHeatKernel L μ ν (κ * t)) r x Z) r ω ∂P ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_lintegral_enorm_intervalRobinHeatKernel_sq_timeMeasure_le L μ ν κ r
  refine h.lintegral_fieldEnergy_duhamelField_ne_top (ae_restrict_mem measurableSet_Icc) hZ
    (Measurable.aemeasurable (by fun_prop)) hr ?_
  simpa using ne_top_of_le_ne_top ENNReal.coe_ne_top (hC r le_rfl x)

namespace IsRobinWalshMildSolution

/-- **The mean of a solution.** If the second moments of a solution are bounded, then `E Z(r, x)` is
the mean of the Robin heat flow `∫ p_(κr)(x, y) Z₀(dy)` of the initial datum. -/
theorem integral_eq (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (h : HasSecondMomentBigO P T (Icc 0 L) 1 Z)
    (hr : r ∈ Ioc 0 T) (hx : x ∈ Icc 0 L) :
    ∫ ω, Z r x ω ∂P = ∫ ω, ∫ y, intervalRobinHeatKernel L μ ν (κ * r) x y ∂Z₀ ω ∂P :=
  have := hW.isProbabilityMeasure
  hZ.toIsWalshMildSolution.integral_eq hW hr hx
    (h.lintegral_fieldEnergy_duhamelField_intervalRobinHeatKernel_ne_top
      hZ.isPredictableField.measurable.aemeasurable hr.2 μ ν κ x)

/-- **The second moment of a solution.** If the second moments of a solution with the deterministic
initial datum `μ₀` are bounded, then `E Z(r, x)²` is the square of the Robin heat flow of `μ₀` plus
`β²` times the mean energy `E ∫_(0,r) ∫₀ᴸ p_(κ(r-s))(x, y)² Z(s, y)² dy ds`. -/
theorem lintegral_enorm_sq_eq (hZ : IsRobinWalshMildSolution L μ ν κ β ℱ t₀ W P T (fun _ ↦ μ₀) Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (h : HasSecondMomentBigO P T (Icc 0 L) 1 Z)
    (hr : r ∈ Ioc 0 T) (hx : x ∈ Icc 0 L) :
    ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P = ‖∫ y, intervalRobinHeatKernel L μ ν (κ * r) x y ∂μ₀‖ₑ ^ 2 +
      ‖β‖ₑ ^ 2 * ∫⁻ ω, (volume.restrict (Icc 0 L)).fieldEnergy
        (duhamelField (fun t ↦ intervalRobinHeatKernel L μ ν (κ * t)) r x Z) r ω ∂P :=
  have := hW.isProbabilityMeasure
  hZ.toIsWalshMildSolution.lintegral_enorm_sq_eq hW hr hx
    (h.lintegral_fieldEnergy_duhamelField_intervalRobinHeatKernel_ne_top
      hZ.isPredictableField.measurable.aemeasurable hr.2 μ ν κ x)

end IsRobinWalshMildSolution

/-! ### Solutions of the heat equation without noise -/

/-- The energy of the kernel against the Robin heat flow of a finite measure is finite. -/
private theorem lintegral_enorm_intervalRobinHeatKernel_mul_integral_sq_ne_top [IsFiniteMeasure μ₀]
    (L μ ν κ : ℝ) (r : ℝ≥0) (x : ℝ) :
    ∫⁻ p, ‖intervalRobinHeatKernel L μ ν (κ * (r - p.1)) x p.2 *
      ∫ z, intervalRobinHeatKernel L μ ν (κ * p.1) p.2 z ∂μ₀‖ₑ ^ 2
        ∂(Probability.timeMeasure r).prod (volume.restrict (Icc 0 L)) ≠ ∞ := by
  obtain ⟨C, hC⟩ :=
    exists_lintegral_enorm_intervalRobinHeatKernel_mul_sq_timeMeasure_le L μ ν κ r
  set f : ℝ≥0 × ℝ → ℝ → ℝ := fun p z ↦ intervalRobinHeatKernel L μ ν (κ * (r - p.1)) x p.2 *
    intervalRobinHeatKernel L μ ν (κ * p.1) p.2 z with hf
  have : Measurable (Function.uncurry f) := by simp only [hf, Function.uncurry_def]; fun_prop
  -- the Cauchy–Schwarz inequality for the finite measure `μ₀`
  have hCS (p : ℝ≥0 × ℝ) : ‖∫ z, f p z ∂μ₀‖ₑ ^ 2 ≤ μ₀ univ * ∫⁻ z, ‖f p z‖ₑ ^ 2 ∂μ₀ := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      enorm_integral_rpow_le_measure_univ_rpow_mul (μ := μ₀) (f p) one_le_two
  simp only [← integral_const_mul]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hCS)
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap (by fun_prop)]
  refine ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ?_ (lintegral_mono (hC x)))
  rw [lintegral_const]
  finiteness

/-- **Zero coupling.** For `β = 0` and a deterministic finite initial measure on `[0, L]`, for
instance a point mass, the Robin heat flow of the initial measure is a mild solution. -/
theorem isRobinWalshMildSolution_integral [IsFiniteMeasure μ₀] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hμ₀ : μ₀ (Icc 0 L)ᶜ = 0) (μ ν κ : ℝ) (T : ℝ≥0) :
    IsRobinWalshMildSolution L μ ν κ 0 ℱ t₀ W P T (fun _ ↦ μ₀)
      fun r x _ ↦ ∫ y, intervalRobinHeatKernel L μ ν (κ * r) x y ∂μ₀ := by
  have hflow : Measurable fun z : ℝ≥0 × ℝ ↦
      ∫ y, intervalRobinHeatKernel L μ ν (κ * z.1) z.2 y ∂μ₀ :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ≥0 × ℝ) × ℝ ↦
      intervalRobinHeatKernel L μ ν (κ * p.1.1) p.1.2 p.2)
        (Measurable.stronglyMeasurable (by fun_prop))).measurable
  refine ⟨(isWalshMildSolution_zero_coupling_iff hW fun x _ ↦ by fun_prop).2
    ⟨.of_measurable hflow, measurable_const, fun r _ x _ ↦
      ⟨.of_forall fun _ ↦ integrable_intervalRobinHeatKernel (by finiteness) ..,
        .of_forall fun ω ↦ ?_, .rfl⟩⟩,
    .of_forall fun _ ↦ inferInstance, .of_forall fun _ ↦ hμ₀⟩
  rw [Measure.fieldEnergy_def]
  refine (lintegral_mono fun z ↦ ?_).trans_lt
    (lintegral_enorm_intervalRobinHeatKernel_mul_integral_sq_ne_top (μ₀ := μ₀) L μ ν κ r x).lt_top
  rcases lt_or_ge z.1 r with h | h <;> simp [h]

/-- The Robin heat flow of the measure `exp (c y) dy` on `[0, L]`, for `μ = ν = c`. -/
private theorem integral_intervalRobinHeatKernel_withDensity_exp (hL : 0 < L) (c : ℝ) {t : ℝ}
    (ht : 0 < t) (hx : x ∈ Icc 0 L) :
    ∫ y, intervalRobinHeatKernel L c c t x y
      ∂(volume.restrict (Icc 0 L)).withDensity (fun y ↦ ENNReal.ofReal (exp (c * y))) =
      exp (c ^ 2 * t / 2) * exp (c * x) := by
  rw [← integral_intervalRobinHeatKernel_mul_exp hL c ht hx, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_withDensity_ofReal (by fun_prop) (.of_forall fun _ ↦ (exp_pos _).le)]
  simp only [smul_eq_mul, mul_comm]

/-- **The exponential solution.** Let `L > 0`, `κ > 0` and `β = 0`. For the boundary data
`μ = ν = c` and the initial datum `exp (c y) dy` the field `exp (c² κ r / 2) exp (c x)` is a mild
solution. So the total mass is not conserved unless `c = 0`. -/
theorem isRobinWalshMildSolution_exp (hL : 0 < L) (hκ : 0 < κ) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (c : ℝ) (T : ℝ≥0) :
    IsRobinWalshMildSolution L c c κ 0 ℱ t₀ W P T
      (fun _ ↦ (volume.restrict (Icc 0 L)).withDensity fun y ↦ ENNReal.ofReal (exp (c * y)))
      fun r x _ ↦ exp (c ^ 2 * (κ * r) / 2) * exp (c * x) := by
  have := hW.isProbabilityMeasure
  have : IsFiniteMeasure
      ((volume.restrict (Icc 0 L)).withDensity fun y ↦ ENNReal.ofReal (exp (c * y))) :=
    isFiniteMeasure_withDensity_ofReal
      (Continuous.integrableOn_Icc (f := fun y ↦ exp (c * y)) (by fun_prop)).2
  have h₀ : (volume.restrict (Icc 0 L)).withDensity (fun y ↦ ENNReal.ofReal (exp (c * y)))
      (Icc 0 L)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp [measurableSet_Icc.compl])
  refine (isRobinWalshMildSolution_integral hW h₀ c c κ T).congr
    (.of_measurable (f := fun r x ↦ exp (c ^ 2 * (κ * r) / 2) * exp (c * x)) (by fun_prop))
    fun r hr x hx ↦ .of_forall fun _ ↦
      integral_intervalRobinHeatKernel_withDensity_exp hL c ?_ hx
  exact mul_pos hκ (NNReal.coe_pos.2 hr.1)

/-- **Constant solutions of the Neumann problem.** For `L > 0`, `κ > 0`, `β = 0` and the initial
datum `C dy` with `C ≥ 0`, the constant `C` is a mild solution with `μ = ν = 0`. -/
theorem isRobinWalshMildSolution_const (hL : 0 < L) (hκ : 0 < κ)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (C T : ℝ≥0) :
    IsRobinWalshMildSolution L 0 0 κ 0 ℱ t₀ W P T (fun _ ↦ C • volume.restrict (Icc 0 L))
      fun _ _ _ ↦ C := by
  convert (isRobinWalshMildSolution_exp hL hκ hW 0 T).const_smul C using 1
  · ext1 ω
    simp
  · ext r x ω
    simp [NNReal.smul_def]

/-- The exponential solution has bounded second moments. -/
theorem hasSecondMomentBigO_exp_mul_exp [IsFiniteMeasure P] (L κ c : ℝ) (T : ℝ≥0) :
    HasSecondMomentBigO P T (Icc 0 L) 1
      fun r x _ ↦ exp (c ^ 2 * (κ * r) / 2) * exp (c * x) := by
  refine hasSecondMomentBigO_one_of_forall_abs_le (M := exp (c ^ 2 * (|κ| * T) / 2) * exp (|c| * L))
    fun r hr x hx ↦ .of_forall fun _ ↦ ?_
  have hrT : (r : ℝ) ≤ T := by exact_mod_cast hr.2
  rw [abs_of_pos (by positivity)]
  gcongr
  exacts [le_abs_self κ, hx.1, le_abs_self c, hx.2]

/-- **The mean from an exponential datum.** Let `L > 0`, `κ > 0` and `μ = ν = c`, and let `β` be
arbitrary. A solution with bounded second moments and the initial datum `exp (c y) dy` has the mean
`exp (c² κ r / 2) exp (c x)`, the solution without noise. -/
theorem IsRobinWalshMildSolution.integral_eq_exp (hL : 0 < L) (hκ : 0 < κ) {c : ℝ}
    (hZ : IsRobinWalshMildSolution L c c κ β ℱ t₀ W P T
      (fun _ ↦ (volume.restrict (Icc 0 L)).withDensity fun y ↦ ENNReal.ofReal (exp (c * y))) Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (h : HasSecondMomentBigO P T (Icc 0 L) 1 Z)
    (hr : r ∈ Ioc 0 T) (hx : x ∈ Icc 0 L) :
    ∫ ω, Z r x ω ∂P = exp (c ^ 2 * (κ * r) / 2) * exp (c * x) := by
  have := hW.isProbabilityMeasure
  rw [hZ.integral_eq hW h hr hx, integral_const, probReal_univ, one_smul]
  exact integral_intervalRobinHeatKernel_withDensity_exp hL c
    (mul_pos hκ (NNReal.coe_pos.2 hr.1)) hx

end TauCeti
