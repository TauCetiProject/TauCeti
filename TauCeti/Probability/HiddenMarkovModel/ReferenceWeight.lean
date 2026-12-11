/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward

/-!
# Changing the reference density of a hidden Markov model

Weighting the reference measure by a positive measurable function and dividing the emission
densities by that function preserves every emission law. For a finite observation record the
joint path density, forward scores and likelihood all acquire the same factor. Normalizing the
forward scores cancels it for every record, even when its likelihood is zero or infinite.
-/

public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)
variable (w : Y → ℝ≥0) (hw : Measurable w) (h₀ : ∀ v, w v ≠ 0)

include h₀ in
private theorem mul_inverse_weight_dens (s : S) (v : Y) :
    (w v : ℝ≥0∞) * ((w v)⁻¹ * M.dens s v : ℝ≥0) = M.dens s v := by
  rw [ENNReal.coe_mul, ENNReal.coe_inv (h₀ v), ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr (h₀ v)) ENNReal.coe_ne_top, one_mul]

/-- Weight the reference measure by `w` and divide all emission densities by the same weight. -/
def reweightReference : HMM S Y :=
  { M with
    ref := M.ref.withDensity (fun v ↦ (w v : ℝ≥0∞))
    dens := fun s v ↦ (w v)⁻¹ * M.dens s v
    measurable_dens := fun s ↦ hw.inv.mul (M.measurable_dens s)
    lintegral_dens := fun s ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      simpa only [Pi.mul_apply, M.mul_inverse_weight_dens w h₀] using M.lintegral_dens s }

@[simp] theorem reweightReference_ref :
    (M.reweightReference w hw h₀).ref = M.ref.withDensity (fun v ↦ (w v : ℝ≥0∞)) := by rfl

@[simp] theorem reweightReference_dens (s : S) (v : Y) :
    (M.reweightReference w hw h₀).dens s v = (w v)⁻¹ * M.dens s v := by rfl

@[simp] theorem reweightReference_init : (M.reweightReference w hw h₀).init = M.init := by rfl

@[simp] theorem reweightReference_trans : (M.reweightReference w hw h₀).trans = M.trans := by rfl

/-- Each reweighted density induces precisely its original emission measure. -/
theorem withDensity_reweightReference_dens (s : S) :
    (M.reweightReference w hw h₀).ref.withDensity
        (fun v ↦ ((M.reweightReference w hw h₀).dens s v : ℝ≥0∞)) =
      M.ref.withDensity (fun v ↦ (M.dens s v : ℝ≥0∞)) := by
  simp only [reweightReference_ref, reweightReference_dens]
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext v
  exact M.mul_inverse_weight_dens w h₀ s v

variable (y : ℕ → Y)

/-- A reference-density change multiplies every hidden path weight by the same record factor. -/
theorem reweightReference_jointDensity (x : ℕ → S) (n : ℕ) :
    (M.reweightReference w hw h₀).jointDensity x y n =
      (∏ i ∈ Finset.range (n + 1), (w (y i) : ℝ≥0∞)⁻¹) * M.jointDensity x y n := by
  induction n with
  | zero =>
    simp only [jointDensity_zero, reweightReference_init, reweightReference_dens, Nat.zero_add,
      Finset.prod_range_one, ENNReal.coe_mul,
      ENNReal.coe_inv (h₀ _)]
    ac_rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, jointDensity_succ, ih, jointDensity_succ]
    simp only [reweightReference_trans, reweightReference_dens, ENNReal.coe_mul,
      ENNReal.coe_inv (h₀ _)]
    ac_rfl

/-- Each terminal forward score acquires the reciprocal product of the reference weights. -/
theorem reweightReference_forward (n : ℕ) (s : S) :
    (M.reweightReference w hw h₀).forward y n s =
      (∏ i ∈ Finset.range (n + 1), (w (y i) : ℝ≥0∞)⁻¹) * M.forward y n s := by
  induction n generalizing s with
  | zero =>
    simp only [forward_zero, reweightReference_init, reweightReference_dens, Nat.zero_add,
      Finset.prod_range_one, ENNReal.coe_mul,
      ENNReal.coe_inv (h₀ _)]
    ac_rfl
  | succ n ih =>
    rw [forward_succ, Finset.prod_range_succ, forward_succ]
    simp_rw [ih]
    simp only [reweightReference_trans, reweightReference_dens, ENNReal.coe_mul,
      ENNReal.coe_inv (h₀ _),
      mul_assoc, ENNReal.tsum_mul_left]
    ac_rfl

/-- The record likelihood changes by the same positive finite factor as the forward scores. -/
theorem reweightReference_likelihood (n : ℕ) :
    (M.reweightReference w hw h₀).likelihood y n =
      (∏ i ∈ Finset.range (n + 1), (w (y i) : ℝ≥0∞)⁻¹) * M.likelihood y n := by
  simp only [likelihood_def, reweightReference_forward, ENNReal.tsum_mul_left]

/-- Normalized forward scores are independent of every positive finite reference weighting. -/
@[simp] theorem reweightReference_forward_div_likelihood (n : ℕ) (s : S) :
    (M.reweightReference w hw h₀).forward y n s / (M.reweightReference w hw h₀).likelihood y n =
      M.forward y n s / M.likelihood y n := by
  rw [reweightReference_forward, reweightReference_likelihood, ENNReal.mul_div_mul_left]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  · exact ENNReal.prod_ne_top fun i _ ↦ ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (h₀ _))

end TauCeti.HMM
