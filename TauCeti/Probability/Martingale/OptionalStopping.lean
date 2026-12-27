/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Order.WithBot

/-!
# Optional stopping at unbounded times and the tail expectations

A martingale `f` stopped at an unbounded stopping time `τ` need not have the mean of `f 0`,
even if `τ` is almost surely finite and the stopped value is integrable. The defect is exactly the
limit of the tail expectations `∫ ω in {ω | n < τ ω}, f n ω ∂μ`. In particular optional stopping
holds if and only if these expectations tend to zero. The tail expectations are signed: no bound on
`∫ ω in {ω | n < τ ω}, ‖f n ω‖ ∂μ` is needed, and no uniform integrability.

The martingale takes values in a real normed space, and the filtration is only assumed to be
σ-finite.

## Main results

* `MeasureTheory.Martingale.setIntegral_stoppedValue_add_setIntegral`: the integral of the stopped
  value over `{τ ≤ n}` and the integral of `f n` over `{n < τ}` add up to the integral of `f n`.
* `MeasureTheory.Martingale.tendsto_setIntegral_lt`: if the stopped value is integrable over
  `{τ < ∞}`, the tail expectations tend to `∫ f 0 - ∫_{τ < ∞} f_τ`.
* `MeasureTheory.Martingale.integral_stoppedValue_eq_iff_tendsto`: for an almost surely finite `τ`
  with integrable stopped value, `∫ f_τ = ∫ f 0` if and only if the tail expectations tend to zero.

## References

* G. R. Grimmett and D. R. Stirzaker, *Probability and Random Processes*, third edition, Oxford
  University Press, 2001, §12.5.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → E}
  {τ : Ω → WithTop ℕ}

/-- For a martingale `f`, a stopping time `τ` and a time `n`, the integral of the stopped value over
`{τ ≤ n}` and the integral of `f n` over `{n < τ}` add up to the integral of `f n`. The stopping
time may be unbounded or infinite. -/
theorem Martingale.setIntegral_stoppedValue_add_setIntegral (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω in {ω | τ ω ≤ n}, stoppedValue f τ ω ∂μ + ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, f n ω ∂μ =
      ∫ ω, f n ω ∂μ := by
  -- All integrals are zero if `E` is not complete.
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hle : ∀ ω, min (n : WithTop ℕ) (τ ω) ≤ n := fun _ ↦ min_le_left _ _
  have hmin : IsStoppingTime ℱ fun ω ↦ min (n : WithTop ℕ) (τ ω) :=
    (isStoppingTime_const ℱ n).min hτ
  have hms : MeasurableSet {ω | τ ω ≤ n} := ℱ.le n _ (hτ n)
  have hcompl : {ω | (n : WithTop ℕ) < τ ω} = {ω | τ ω ≤ n}ᶜ := by
    ext ω
    simp
  have hae : stoppedProcess f τ n =ᵐ[μ] μ[f n | hmin.measurableSpace] := by
    rw [stoppedProcess_eq_stoppedValue]
    exact hf.stoppedValue_ae_eq_condExp_of_le_const hmin hle
  have hint : Integrable (stoppedProcess f τ n) μ := integrable_condExp.congr hae.symm
  rw [← integral_condExp (μ := μ) (f := f n) (hmin.measurableSpace_le_of_le hle),
    ← integral_congr_ae hae, ← integral_add_compl hms hint]
  congr 1
  · refine setIntegral_congr_fun hms fun ω hω ↦ ?_
    rw [stoppedValue]
    exact (stoppedProcess_eq_of_ge hω).symm
  · rw [hcompl]
    refine setIntegral_congr_fun hms.compl fun ω hω ↦ ?_
    exact (stoppedProcess_eq_of_le (not_le.1 hω).le).symm

/-- **The defect in optional stopping.** Let `f` be a martingale and `τ` a stopping time, possibly
infinite, such that the stopped value is integrable over `{τ < ∞}`. Then the tail expectations
`∫ ω in {ω | n < τ ω}, f n ω ∂μ` tend to `∫ f 0 - ∫_{τ < ∞} f_τ`. -/
theorem Martingale.tendsto_setIntegral_lt (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hint : IntegrableOn (stoppedValue f τ) {ω | τ ω ≠ ⊤} μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, f n ω ∂μ) atTop
      (𝓝 (∫ ω, f 0 ω ∂μ - ∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue f τ ω ∂μ)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hU : ⋃ n : ℕ, {ω | τ ω ≤ n} = {ω | τ ω ≠ ⊤} :=
    (WithTop.iUnion_setOf_le_coe τ).trans (by simp only [lt_top_iff_ne_top])
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ω in {ω | τ ω ≤ n}, stoppedValue f τ ω ∂μ) atTop
      (𝓝 (∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue f τ ω ∂μ)) := by
    rw [← hU] at hint ⊢
    exact tendsto_setIntegral_of_monotone (fun n ↦ ℱ.le n _ (hτ n))
      (fun _ _ hij _ hω ↦ le_trans hω (WithTop.coe_le_coe.2 hij)) hint
  refine (hlim.const_sub _).congr fun n ↦ ?_
  have h0 : ∫ ω, f 0 ω ∂μ = ∫ ω, f n ω ∂μ := by
    simpa using hf.setIntegral_eq n.zero_le MeasurableSet.univ
  rw [h0]
  exact sub_eq_of_eq_add' (hf.setIntegral_stoppedValue_add_setIntegral hτ n).symm

/-- **Optional stopping and the tail expectations.** Let `f` be a martingale and `τ` an almost
surely finite stopping time with integrable stopped value. Then the stopped value has the same
integral as `f 0` if and only if the signed tail expectations `∫ ω in {ω | n < τ ω}, f n ω ∂μ` tend
to zero. -/
theorem Martingale.integral_stoppedValue_eq_iff_tendsto (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (hint : Integrable (stoppedValue f τ) μ) :
    ∫ ω, stoppedValue f τ ω ∂μ = ∫ ω, f 0 ω ∂μ ↔
      Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, f n ω ∂μ) atTop (𝓝 0) := by
  have hlim := hf.tendsto_setIntegral_lt hτ hint.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem hfin] at hlim
  refine ⟨fun h ↦ by rwa [h, sub_self] at hlim, fun h ↦ ?_⟩
  exact (sub_eq_zero.1 (tendsto_nhds_unique hlim h)).symm

end MeasureTheory
