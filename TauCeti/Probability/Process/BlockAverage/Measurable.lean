/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.BlockAverage.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Measurability of block averages

A finite block average is measurable whenever its sampled coordinates are measurable.
This applies to arbitrary processes valued in a measurable `ℚ≥0`-module with measurable addition
and constant `ℚ≥0`-scaling, and to arbitrary finite selections, including repeated coordinates and
the empty block. No measure or symmetry hypothesis is needed.

Keeping this API separate from integrability and conditional expectation lets arguments about
future σ-algebras use it without importing those analytic dependencies.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Probability

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [AddCommMonoid E] [Module ℚ≥0 E]
  [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℚ≥0 E]

/-- A block average is measurable if its sampled coordinates are measurable. -/
@[fun_prop]
theorem measurable_blockAverage {ι : Type*} {X : ι → Ω → E} {n : ℕ} (k : Fin n → ι)
    (hX : ∀ i, Measurable (X (k i))) : Measurable (blockAverage X k) := by
  rw [blockAverage_eq_smul_sum ℚ≥0]
  simpa only [← Finset.sum_apply] using
    (Finset.measurable_sum Finset.univ fun i _ => hX i).const_smul (n : ℚ≥0)⁻¹

variable {X : ℕ → Ω → E}

/-- A prefix average is measurable if its first `n` coordinates are measurable. -/
@[fun_prop]
theorem measurable_prefixAverage (n : ℕ) (hX : ∀ i : Fin n, Measurable (X i)) :
    Measurable (prefixAverage X n) := by
  rw [prefixAverage_def]
  exact measurable_blockAverage _ hX

/-- A prefix average is almost everywhere measurable if each sampled coordinate is. -/
@[fun_prop]
theorem prefixAverage_aemeasurable {P : Measure Ω} (n : ℕ)
    (hX : ∀ i : Fin n, AEMeasurable (X i) P) : AEMeasurable (prefixAverage X n) P := by
  rw [prefixAverage_def, blockAverage_eq_smul_sum ℚ≥0]
  simpa only [← Finset.sum_apply] using
    (Finset.aemeasurable_sum Finset.univ fun i _ ↦ hX i).const_smul (n : ℚ≥0)⁻¹

/-- A following-block average is measurable if its sampled coordinates are measurable. -/
@[fun_prop]
theorem measurable_followingAverage (n : ℕ) (hX : ∀ i : Fin n, Measurable (X (n + i))) :
    Measurable (followingAverage X n) := by
  rw [followingAverage_def]
  exact measurable_blockAverage _ hX

end TauCeti.Probability
