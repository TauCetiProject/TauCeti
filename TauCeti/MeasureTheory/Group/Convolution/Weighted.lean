/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Additive weighting of convolution powers

Weighting a convolution by an additive nonnegative function satisfies a product rule.
For a convolution power on a commutative monoid, its terms coincide: weighting a sum of
`n + 1` independent copies has the same normalized law as weighting one copy and leaving
the other `n` copies unchanged. In particular, size-biasing a sum of natural-valued
independent copies amounts to size-biasing one summand. This identity is the one-step
change of measure underlying the size-biased Galton–Watson process.

The normalized identity also holds when the total weight is zero or infinite: the
weighted measures on both sides are then zero.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, Exercise 12.12(c).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

section AddMonoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- Reweighting a convolution by an additive function satisfies a product rule. -/
theorem withDensity_conv_addMonoidHom (μ ν : Measure α) [SFinite ν]
    (w : α →+ ℝ≥0∞) (hw : Measurable w) :
    (μ ∗ ν).withDensity w = μ.withDensity w ∗ ν + μ ∗ ν.withDensity w := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf, lintegral_add_measure,
    lintegral_conv (hw.mul hf), lintegral_conv hf, lintegral_conv hf,
    lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
  simp only [Pi.mul_apply]
  have hin (x : α) :
      ∫⁻ y, w (x + y) * f (x + y) ∂ν =
        w x * ∫⁻ y, f (x + y) ∂ν + ∫⁻ y, f (x + y) ∂ν.withDensity w := by
    rw [lintegral_withDensity_eq_lintegral_mul ν hw (g := fun y ↦ f (x + y)) (by fun_prop)]
    simp only [map_add, add_mul, Pi.mul_apply]
    have hxf : Measurable (fun y ↦ w x * f (x + y)) := by fun_prop
    rw [lintegral_add_left hxf,
      lintegral_const_mul (w x) (f := fun y ↦ f (x + y)) (by fun_prop)]
  simp_rw [hin]
  exact lintegral_add_left (hw.mul (by fun_prop)) _

end AddMonoid

section AddCommMonoid

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]

/-- Reweighting a positive convolution power by an additive function gives one weighted
factor, multiplied by the number of factors. -/
theorem withDensity_convolutionPower_succ (μ : Measure α) [SFinite μ]
    (w : α →+ ℝ≥0∞) (hw : Measurable w) (n : ℕ) :
    (μ.convolutionPower (n + 1)).withDensity w =
      (n + 1 : ℝ≥0∞) • (μ.convolutionPower n ∗ μ.withDensity w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm : (μ.convolutionPower n ∗ μ.withDensity w) ∗ μ =
        μ.convolutionPower (n + 1) ∗ μ.withDensity w := by
      rw [conv_assoc, conv_comm (μ.withDensity w) μ, ← conv_assoc, ← convolutionPower_succ]
    rw [convolutionPower_succ μ (n + 1), withDensity_conv_addMonoidHom _ _ w hw,
      ih, conv_smul_left, hcomm]
    simp [Nat.cast_add, Nat.cast_one, add_smul]

/-- Weighting the sum of `n + 1` independent copies of a probability law by an additive
nonnegative weight is equivalent to weighting just one copy. No moment hypothesis is needed:
when the total weight is zero or infinite, both sides vanish. -/
theorem weighted_convolutionPower_succ (μ : Measure α) [IsProbabilityMeasure μ]
    (w : α →+ ℝ≥0) (hw : Measurable w) (n : ℕ) :
    (μ.convolutionPower (n + 1)).weighted w = μ.convolutionPower n ∗ μ.weighted w := by
  let W : α →+ ℝ≥0∞ :=
    { toFun := fun x ↦ (w x : ℝ≥0∞)
      map_zero' := by simp
      map_add' := by simp }
  have hW : Measurable W := hw.coe_nnreal_ennreal
  have hwd := withDensity_convolutionPower_succ μ W hW n
  have hZ := lintegral_addMonoidHom_convolutionPower μ W hW (n + 1)
  simp only [W, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_add, Nat.cast_one] at hwd hZ
  rw [weighted_def, hZ, hwd, weighted_def, conv_smul_right, smul_smul]
  congr 1
  have hn0 : (n + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hnfin : (n + 1 : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hnfin), mul_right_comm,
    ENNReal.inv_mul_cancel hn0 hnfin, one_mul]

end AddCommMonoid

end MeasureTheory.Measure
