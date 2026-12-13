/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Measure
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# The renewal recursion for positive integer gaps

For a law `μ` on `ℕ`, the gap law `μ.map Nat.succ` has strictly positive integer gaps. Its renewal
measure has unit mass at zero, and its masses at positive integers satisfy the finite renewal
recursion

```text
U({n + 1}) = ∑_{j ≤ n} μ({j}) U({n - j}),
```

obtained by decomposing at the first gap. Every measure on `ℕ` is s-finite, so no finiteness
assumption is needed. These masses are the zero-state transition masses of the countdown chain
(`MeasureTheory.Measure.renewalMeasure_map_succ_apply_singleton`).

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third
  edition (1968), Chapter XIII.
-/

public section

noncomputable section

open MeasureTheory

namespace MeasureTheory.Measure

/-- The renewal measure of a strictly positive integer gap law has unit mass at zero. -/
@[simp] theorem renewalMeasure_map_succ_apply_zero (μ : Measure ℕ) :
    (μ.map Nat.succ).renewalMeasure {0} = 1 := by
  have hconv (ν : Measure ℕ) : (μ.map Nat.succ ∗ ν) {0} = 0 := by
    have hz : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext; simp
    simp [conv_apply_singleton_nat,
      map_apply (measurable_of_countable _) (measurableSet_singleton 0), hz]
  rw [renewalMeasure_eq_dirac_add_conv, _root_.add_apply, hconv]
  simp

/-- The renewal masses of positive integer gaps satisfy a finite recursion with the reset
masses as coefficients. -/
theorem renewalMeasure_map_succ_apply_succ (μ : Measure ℕ) (n : ℕ) :
    (μ.map Nat.succ).renewalMeasure {n + 1} =
      ∑ j ∈ Finset.range (n + 1), μ {j} *
        (μ.map Nat.succ).renewalMeasure {n - j} := by
  conv_lhs => rw [renewalMeasure_eq_dirac_add_conv, _root_.add_apply]
  have hd : dirac (0 : ℕ) {n + 1} = 0 := by simp
  rw [hd, zero_add, conv_apply_singleton_nat, Finset.sum_range_succ']
  simp only [map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hz : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext; simp
  have hs (j : ℕ) : Nat.succ ⁻¹' ({j + 1} : Set ℕ) = {j} := by ext; simp
  simp only [hz, measure_empty, zero_mul, add_zero, hs, Nat.add_sub_add_right]

end MeasureTheory.Measure
