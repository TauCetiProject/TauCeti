/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Functions of finitely many real `Lᵖ` functions

Finitely many real functions `F₁, …, Fₙ` on a measure space form the random vector
`F = (F₁, …, Fₙ)` in `EuclideanSpace ℝ ι`. This file collects the integrability estimates for
`φ(F)` and for `∑ᵢ ∂ᵢφ(F) Dᵢ`, the expressions in a chain rule, when `φ` has a bounded derivative
or is Lipschitz.

## Main results

* `TauCeti.aestronglyMeasurable_toLp`: `F` is almost everywhere strongly measurable when each
  `Fᵢ` is.
* `TauCeti.memLp_comp_toLp_of_norm_fderiv_le`: on a finite measure space, `φ(F) ∈ Lᵖ` when each
  `Fᵢ ∈ Lᵖ` and `φ` has a bounded derivative.
* `LipschitzWith.eLpNorm_comp_toLp_sub_le`: a `K`-Lipschitz `φ` moves `F` in `Lᵖ` by at most
  `K ∑ᵢ ‖F'ᵢ - Fᵢ‖_p`.
* `TauCeti.memLp_sum_fderiv_smul`: `∑ᵢ ∂ᵢφ(F) Dᵢ ∈ Lᵖ` when each `Dᵢ ∈ Lᵖ` and `φ` has a bounded
  derivative.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The vector `(F₁ x, …, Fₙ x)` of finitely many almost everywhere strongly measurable real
functions is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_toLp [Finite ι] {F : ι → α → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) :
    AEStronglyMeasurable (fun x ↦ (WithLp.toLp 2 fun i ↦ F i x : EuclideanSpace ℝ ι)) μ := by
  have := Fintype.ofFinite ι
  exact ((WithLp.measurable_toLp 2 _).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun i ↦ (hF i).aemeasurable)).aestronglyMeasurable

variable [Fintype ι]

/-- On a finite measure space, a function `φ` with bounded derivative of finitely many functions
in `Lᵖ` lies in `Lᵖ`. -/
theorem memLp_comp_toLp_of_norm_fderiv_le [IsFiniteMeasure μ] {p : ℝ≥0∞} {F : ι → α → ℝ}
    (hF : ∀ i, MemLp (F i) p μ) {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Differentiable ℝ φ) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) :
    MemLp (fun x ↦ φ (WithLp.toLp 2 fun i ↦ F i x)) p μ :=
  (lipschitzWith_of_nnNorm_fderiv_le (C := C.toNNReal) hφ fun v ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact le_max_of_le_left (hC v)).comp_memLp_of_isFiniteMeasure
      (u := fun x ↦ (WithLp.toLp 2 fun i ↦ F i x : EuclideanSpace ℝ ι)) (memLp_piLp_iff.2 hF)

/-- A `K`-Lipschitz function `φ` of finitely many real functions moves them in `Lᵖ`, `1 ≤ p`, by
at most `K ∑ᵢ ‖F'ᵢ - Fᵢ‖_p`. -/
theorem _root_.LipschitzWith.eLpNorm_comp_toLp_sub_le {φ : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {p : ℝ≥0∞} (hp : 1 ≤ p) {F F' : ι → α → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hF' : ∀ i, AEStronglyMeasurable (F' i) μ) :
    eLpNorm ((fun x ↦ φ (WithLp.toLp 2 fun i ↦ F' i x)) -
      fun x ↦ φ (WithLp.toLp 2 fun i ↦ F i x)) p μ ≤ K * ∑ i, eLpNorm (F' i - F i) p μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hφ.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_toLp hF')).sub (hφ.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_toLp hF))) (c := K) (g := fun x ↦ ∑ i, ‖(F' i - F i) x‖)
        (.of_forall fun x ↦ ?_) p).trans ?_
  · refine (hφ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [← WithLp.toLp_sub]
    exact (PiLp.norm_le_sum_norm _).trans ((le_of_eq (by simp)).trans (Real.le_norm_self _))
  · rw [ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (eLpNorm_sum_norm_le Finset.univ fun i _ ↦ (hF' i).sub (hF i)) _

/-- For a function `φ` with bounded derivative, almost everywhere strongly measurable `Fᵢ` and
`Dᵢ ∈ Lᵖ` with values in a real normed space, the combination `∑ᵢ ∂ᵢφ(F) Dᵢ` lies in `Lᵖ`. -/
theorem memLp_sum_fderiv_smul [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} {F : ι → α → ℝ} (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    {D : ι → α → E} (hD : ∀ i, MemLp (D i) p μ) {φ : EuclideanSpace ℝ ι → ℝ} {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) :
    MemLp (fun x ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ F i x) (EuclideanSpace.single i 1) •
      D i x) p μ := by
  refine memLp_finsetSum Finset.univ fun i _ ↦ (hD i).of_le_mul (c := C) ?_ (.of_forall fun x ↦ ?_)
  · exact ((measurable_fderiv_apply_const ℝ φ _).comp_aemeasurable
      (aestronglyMeasurable_toLp hF).aemeasurable).aestronglyMeasurable.smul
        (hD i).aestronglyMeasurable
  · rw [norm_smul]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hC _)

end TauCeti
