/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar.UpperHalfSpace
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The Carleson functional

For `F : X × ℝ → E` and a measure `μ` on a pseudometric space `X`, the **Carleson functional**
`C(F)(x)` is `⨆_{B ∋ x} ((μ.squareFunctionMeasure F) (S(B)) / μ B) ^ (1 / 2)`.

## Main results
* `carlesonFunctional_add_le`, `carlesonFunctional_const_smul`: subadditivity (when the
  second summand has a.e. measurable `‖·‖ₑ`) and homogeneity (for finite-norm scalars `‖c‖ₑ ≠ ∞`).
* `lowerSemicontinuous_carlesonFunctional`, `measurable_carlesonFunctional`: `C(F)` is lower
  semicontinuous, hence Borel measurable when open sets are measurable.
* `iSup_carlesonFunctional_eq_carlesonNorm_rpow`, `essSup_carlesonFunctional_eq_iSup`: `⨆ x, C(F) x`
  equals `((μ.squareFunctionMeasure F).carlesonNorm μ) ^ (1 / 2)` and the essential supremum of
  `C(F)`.

They are what the tent space `T^∞₂` needs, the space of the `F` with `C(F) ∈ L^∞`.

## References
* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Chapter II, §2.5.
-/

public section
open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E]
/-- The **Carleson functional** of `F : X × ℝ → E` at `x ∈ X`: the supremum of
`((μ.squareFunctionMeasure F) (S(B(c, r))) / μ (B(c, r))) ^ (1 / 2)` over balls `B(c, r) ∋ x`. -/
noncomputable def carlesonFunctional (μ : Measure X) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ) (_ : x ∈ ball c r),
    (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)
/-- Unfolding lemma for `MeasureTheory.Measure.carlesonFunctional`. -/
theorem carlesonFunctional_def (μ : Measure X) (F : X × ℝ → E) (x : X) :
    μ.carlesonFunctional F x = ⨆ (c : X) (r : ℝ) (_ : x ∈ ball c r),
      (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) := (rfl)
/-- Characterization of upper bounds for the Carleson functional. -/
theorem carlesonFunctional_le_iff {μ : Measure X} {F : X × ℝ → E} {x : X} {a : ℝ≥0∞} :
    μ.carlesonFunctional F x ≤ a ↔ ∀ (c : X) (r : ℝ), x ∈ ball c r →
      (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) ≤ a := by
  simp [carlesonFunctional_def]
/-- The square root of the ratio of a ball `B(c, r)` containing `x` is at most `C(F)(x)`. -/
theorem squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional (μ : Measure X)
    (F : X × ℝ → E) {c x : X} {r : ℝ} (hx : x ∈ ball c r) :
    (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) ≤
      μ.carlesonFunctional F x :=
  le_iSup_of_le c <| le_iSup₂_of_le r hx le_rfl
/-- The Carleson functional of the zero function is zero. -/
@[simp]
theorem carlesonFunctional_zero {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) (x : X) : μ.carlesonFunctional (0 : X × ℝ → E') x = 0 := by
  simp [carlesonFunctional]
/-- The Carleson functional is monotone under a.e. bounds of the extended norms. -/
theorem carlesonFunctional_mono {E' : Type*} [ENorm E'] (μ : Measure X) {F : X × ℝ → E}
    {G : X × ℝ → E'} (h : (fun p => ‖F p‖ₑ) ≤ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ)
    (x : X) : μ.carlesonFunctional F x ≤ μ.carlesonFunctional G x := by
  refine iSup_mono fun c => iSup_mono fun r => iSup_mono fun _ => ?_
  gcongr; exact squareFunctionMeasure_mono μ h
/-- The Carleson functional depends only on the a.e. equivalence class of the extended norm. -/
theorem carlesonFunctional_congr_ae {E' : Type*} [ENorm E'] (μ : Measure X) {F : X × ℝ → E}
    {G : X × ℝ → E'} (h : (fun p => ‖F p‖ₑ) =ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ) :
    μ.carlesonFunctional F = μ.carlesonFunctional G :=
  funext fun x =>
    le_antisymm (carlesonFunctional_mono μ h.le x) (carlesonFunctional_mono μ h.symm.le x)
/-- The Carleson functional is homogeneous for scalars of finite extended norm. -/
theorem carlesonFunctional_const_smul {R : Type*} [ENorm R] [SMul R E] [ENormSMulClass R E]
    (μ : Measure X) {c : R} (hc : ‖c‖ₑ ≠ ∞) (F : X × ℝ → E) (x : X) :
    μ.carlesonFunctional (c • F) x = ‖c‖ₑ * μ.carlesonFunctional F x := by
  simp only [carlesonFunctional_def, squareFunctionMeasure_const_smul μ hc F, _root_.smul_apply,
    smul_eq_mul, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.sq_rpow_one_half, ENNReal.mul_iSup]
/-- The Carleson functional is subadditive: `C(F + G)(x) ≤ C(F)(x) + C(G)(x)`. Only the extended
norm of `G` needs to be a.e. measurable. -/
theorem carlesonFunctional_add_le {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) (F : X × ℝ → E') {G : X × ℝ → E'}
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (x : X) :
    μ.carlesonFunctional (F + G) x ≤ μ.carlesonFunctional F x + μ.carlesonFunctional G x := by
  refine carlesonFunctional_le_iff.2 fun c r hx => ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
  refine (ENNReal.div_le_div_right (squareFunctionMeasure_add_rpow_le μ F hG _) _).trans ?_
  rw [ENNReal.add_div, ← ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
  exact add_le_add (squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional μ F hx)
    (squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional μ G hx)
/-- The Carleson functional is lower semicontinuous for every `F`. -/
theorem lowerSemicontinuous_carlesonFunctional (μ : Measure X) (F : X × ℝ → E) :
    LowerSemicontinuous (μ.carlesonFunctional F) := by
  have hEq : μ.carlesonFunctional F = fun x => ⨆ (c : X) (r : ℝ), (ball c r).indicator
      (fun _ => (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)) x := by
    classical funext x; simp only [carlesonFunctional, iSup_eq_if, Set.indicator_apply, bot_eq_zero]
  rw [hEq]; exact lowerSemicontinuous_iSup fun c => lowerSemicontinuous_iSup fun r =>
    isOpen_ball.lowerSemicontinuous_indicator zero_le
/-- The Carleson functional is Borel measurable for every `F`. -/
@[fun_prop]
theorem measurable_carlesonFunctional [OpensMeasurableSpace X] (μ : Measure X) (F : X × ℝ → E) :
    Measurable (μ.carlesonFunctional F) := (lowerSemicontinuous_carlesonFunctional μ F).measurable
/-- **The supremum of the Carleson functional** is the square root of the Carleson norm of
`‖F‖ₑ² dμ dt / t`. -/
theorem iSup_carlesonFunctional_eq_carlesonNorm_rpow (μ : Measure X) (F : X × ℝ → E) :
    (⨆ x : X, μ.carlesonFunctional F x) =
      ((μ.squareFunctionMeasure F).carlesonNorm μ) ^ (1 / 2 : ℝ) := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun c => iSup_le fun r => iSup_le fun _ =>
      ENNReal.rpow_le_rpow (measure_carlesonBox_div_le_carlesonNorm _ μ c r) (by norm_num)) ?_
  rw [one_div, ENNReal.rpow_inv_le_iff two_pos]
  refine carlesonNorm_le_iff.2 fun c r => (le_or_gt r 0).elim
    (fun hr => by simp [carlesonBox_eq_empty_of_nonpos hr]) fun hr =>
      (ENNReal.rpow_inv_le_iff two_pos).1 <| by
        rw [← one_div]
        exact (squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional μ F
          (mem_ball_self hr)).trans (le_iSup (fun x => μ.carlesonFunctional F x) c)
/-- The essential supremum of `C(F)` is its supremum, for every measure `μ` and every `F`. -/
theorem essSup_carlesonFunctional_eq_iSup (μ : Measure X) (F : X × ℝ → E) :
    essSup (μ.carlesonFunctional F) μ = ⨆ x, μ.carlesonFunctional F x := by
  refine (iSup_eq_essSup fun x a hax h0 =>
    hax.not_ge (carlesonFunctional_le_iff.2 fun c r _ => le_of_not_gt fun hlt => ?_)).symm
  have hball : μ (ball c r) = 0 := measure_mono_null
    (fun y hy => hlt.trans_le
      (squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional μ F hy)) h0
  have hsq : μ.squareFunctionMeasure F (carlesonBox c r) = 0 :=
    μ.squareFunctionMeasure_absolutelyContinuous F <| by
      rw [carlesonBox_def, upperHalfSpaceMeasure_prod, hball, zero_mul]
  simp [hsq] at hlt
end MeasureTheory.Measure
