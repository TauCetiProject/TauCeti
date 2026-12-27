/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import TauCeti.Algebra.MonoidAlgebra.FreeGroup

/-!
# The first steps of the simple random walk on a free group

Let `Xₙ` be the simple random walk on the free group of rank `k = |α| ≥ 1`, started at `1`, and let
`μ^{*n}` be its law at time `n`. This file computes the law and its entropy for `n = 2`, and the
mean word length for `n ≤ 4`.

The walk returns to `1` only at even times
(`TauCeti.mconvolutionPower_freeWalkStep_singleton_one_of_odd`). After two steps the walk is back
at `1` with probability `1 / (2k)`, and otherwise uniform on the `2k (2k - 1)` words of length two,
each of mass `1 / (2k)²`. This law has Shannon entropy `H(μ^{*2}) = (2 - 1 / (2k)) log (2k)`, which
falls short of `2 H(μ) = 2 log (2k)` by the entropy lost to backtracking.

By `TauCeti.integral_norm_mconvolutionPower_freeWalkStep` the mean word length at time `n` is
determined by the return probabilities before `n`, so these values give `E|Xₙ|` for `n ≤ 4`.

In rank `k = 0` the step law `TauCeti.freeWalkStep α` is by convention the zero measure, so `μ^{*n}`
is zero for `n ≥ 1` and there is no walk. The formulas for the masses and the entropy of `μ^{*2}`
still hold there, both sides being `0`; those for `E|Xₙ|` assume `k ≥ 1`.

## Main results

* `TauCeti.measureReal_mconvolutionPower_two_freeWalkStep_singleton`: the law after two steps.
* `TauCeti.countablePartitionEntropy_mconvolutionPower_two_freeWalkStep`: its entropy.
* `TauCeti.integral_norm_mconvolutionPower_one_freeWalkStep` and its counterparts for `n = 2, 3, 4`:
  `E|Xₙ| = 1, 2 - 1/k, 3 - 2/k + 1/(2k²), 4 - 3/k + 1/(2k²)`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3 (simple random walk on the regular tree) and §14.1 (entropy of a random walk).
-/

public section

open MeasureTheory Measure FreeGroup Finset Real

namespace TauCeti

variable {α : Type*} [Fintype α] [MeasurableSpace (FreeGroup α)]
  [MeasurableSingletonClass (FreeGroup α)] [DecidableEq α]

omit [MeasurableSpace (FreeGroup α)] [MeasurableSingletonClass (FreeGroup α)] in
/-- The square of the step law in the group algebra, from the sphere recursion
`A₁ A₁ = A₂ + 2k` for the sphere sums `Aₘ`. -/
private theorem freeGroupStep_sq :
    freeGroupStep α ^ 2 = ((2 * Fintype.card α : ℝ) ^ 2)⁻¹ •
      (sphereSum ℝ 2 + (2 * Fintype.card α) • sphereSum ℝ 0) := by
  rw [freeGroupStep_eq_smul_sphereSum_one, smul_pow, inv_pow, sq (sphereSum ℝ 1),
    sphereSum_one_mul_sphereSum_one, sphereSum_zero]

/-- **The simple random walk after two steps.** For `k = |α| ≥ 1` it is at `1` with probability
`1 / (2k)`, and at each word of length two with probability `1 / (2k)²`. For `k = 0` the step law is
the zero measure and both sides are `0`. -/
theorem measureReal_mconvolutionPower_two_freeWalkStep_singleton (g : FreeGroup α) :
    ((freeWalkStep α).mconvolutionPower 2).real {g} =
      if g = 1 then (2 * Fintype.card α : ℝ)⁻¹
      else if g.norm = 2 then ((2 * Fintype.card α : ℝ) ^ 2)⁻¹ else 0 := by
  rw [measureReal_mconvolutionPower_freeWalkStep_singleton, freeGroupStep_sq]
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add, add_apply, coeff_sphereSum]
  rcases eq_or_ne g 1 with rfl | hg
  · rcases eq_or_ne (Fintype.card α : ℝ) 0 with hk | hk
    · simp [hk]
    · simp only [FreeGroup.norm_one, OfNat.zero_ne_ofNat, ite_true, ite_false, zero_add,
        nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]
      field_simp
  · simp [hg]

/-- The entropy of the law after two steps, as a sum over its support: the point `1` of mass
`1 / (2k)` and the sphere of radius two, whose points have mass `1 / (2k)²`. -/
private theorem countablePartitionEntropy_mconvolutionPower_two_freeWalkStep_eq_sum :
    countablePartitionEntropy ((freeWalkStep α).mconvolutionPower 2) id =
      ENNReal.ofReal (negMulLog (2 * Fintype.card α : ℝ)⁻¹ +
        #(sphere (α := α) 2) • negMulLog ((2 * Fintype.card α : ℝ) ^ 2)⁻¹) := by
  have hsupp (g : FreeGroup α) (hg : g ∉ insert 1 (sphere 2)) :
      ENNReal.ofReal (negMulLog (((freeWalkStep α).mconvolutionPower 2).real (id ⁻¹' {g}))) =
        0 := by
    rw [mem_insert, mem_sphere, not_or] at hg
    simp only [Set.preimage_id, measureReal_mconvolutionPower_two_freeWalkStep_singleton, hg,
      ite_false, negMulLog_zero, ENNReal.ofReal_zero]
  have hnonneg (g : FreeGroup α) :
      0 ≤ negMulLog (((freeWalkStep α).mconvolutionPower 2).real (id ⁻¹' {g})) :=
    negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hsphere : ∀ g ∈ (sphere 2 : Finset (FreeGroup α)),
      negMulLog (((freeWalkStep α).mconvolutionPower 2).real (id ⁻¹' {g})) =
        negMulLog ((2 * Fintype.card α : ℝ) ^ 2)⁻¹ := fun g hg ↦ by
    have h2 := mem_sphere.1 hg
    have h1 : g ≠ 1 := by rintro rfl; simp at h2
    simp only [Set.preimage_id, measureReal_mconvolutionPower_two_freeWalkStep_singleton, h1, h2,
      ite_true, ite_false]
  rw [countablePartitionEntropy_def, tsum_eq_sum hsupp,
    ← ENNReal.ofReal_sum_of_nonneg fun g _ ↦ hnonneg g, sum_insert (by simp),
    sum_congr rfl hsphere, sum_const]
  simp only [Set.preimage_id, measureReal_mconvolutionPower_two_freeWalkStep_singleton, ite_true]

omit [DecidableEq α] in
/-- **Entropy of the simple random walk after two steps.** With `k = |α| ≥ 1`, it is
`H(μ^{*2}) = (2 - 1 / (2k)) log (2k)`. For `k = 0` both sides are `0`. -/
theorem countablePartitionEntropy_mconvolutionPower_two_freeWalkStep :
    countablePartitionEntropy ((freeWalkStep α).mconvolutionPower 2) id =
      ENNReal.ofReal ((2 - (2 * Fintype.card α : ℝ)⁻¹) * log (2 * Fintype.card α)) := by
  classical
  rw [countablePartitionEntropy_mconvolutionPower_two_freeWalkStep_eq_sum]
  congr 1
  rcases (Fintype.card α).eq_zero_or_pos with hk | hk
  · simp [hk]
  · have hcard : (#(sphere (α := α) 2) : ℝ) = 2 * Fintype.card α * (2 * Fintype.card α - 1) := by
      rw [card_sphere_succ, pow_one, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [nsmul_eq_mul, hcard, negMulLog, log_inv, log_pow, Nat.cast_ofNat]
    field_simp
    ring

/-! ### Mean word lengths -/

omit [DecidableEq α] in
/-- The return probability of the simple random walk at time two is `1 / (2k)`, where
`k = |α| ≥ 1`. For `k = 0` both sides are `0`. -/
theorem measureReal_mconvolutionPower_two_freeWalkStep_singleton_one :
    ((freeWalkStep α).mconvolutionPower 2).real {1} = (2 * Fintype.card α : ℝ)⁻¹ := by
  classical
  simp only [measureReal_mconvolutionPower_two_freeWalkStep_singleton, ite_true]

omit [DecidableEq α] in
/-- The simple random walk on a free group does not return to `1` at odd times. -/
private theorem measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd {n : ℕ}
    (hn : Odd n) : ((freeWalkStep α).mconvolutionPower n).real {1} = 0 := by
  rw [measureReal_def, mconvolutionPower_freeWalkStep_singleton_one_of_odd hn, ENNReal.toReal_zero]

/-- One step of the recursion for the mean word length: `E|X_{n+1}| = E|Xₙ| + ((k - 1) + pₙ) / k`,
where `pₙ` is the return probability at time `n`. -/
private theorem integral_norm_mconvolutionPower_freeWalkStep_succ (n : ℕ) :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower (n + 1) =
      ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n +
        ((Fintype.card α - 1) + ((freeWalkStep α).mconvolutionPower n).real {1}) /
          Fintype.card α := by
  simp only [integral_norm_mconvolutionPower_freeWalkStep, sum_range_succ]
  push_cast
  ring

variable [Nonempty α]

/-- After one step the mean word length of the simple random walk is `1`. -/
theorem integral_norm_mconvolutionPower_one_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 1 = 1 := by
  rw [integral_norm_mconvolutionPower_freeWalkStep_succ]
  simp

/-- After two steps the mean word length of the simple random walk is `2 - 1/k`, where
`k = |α|`. -/
theorem integral_norm_mconvolutionPower_two_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 2 = 2 - 1 / Fintype.card α := by
  rw [integral_norm_mconvolutionPower_freeWalkStep_succ,
    integral_norm_mconvolutionPower_one_freeWalkStep,
    measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd odd_one]
  field_simp
  ring

/-- After three steps the mean word length of the simple random walk is `3 - 2/k + 1/(2k²)`, where
`k = |α|`. -/
theorem integral_norm_mconvolutionPower_three_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 3 =
      3 - 2 / Fintype.card α + 1 / (2 * (Fintype.card α : ℝ) ^ 2) := by
  rw [integral_norm_mconvolutionPower_freeWalkStep_succ,
    integral_norm_mconvolutionPower_two_freeWalkStep,
    measureReal_mconvolutionPower_two_freeWalkStep_singleton_one]
  field_simp
  ring

/-- After four steps the mean word length of the simple random walk is `4 - 3/k + 1/(2k²)`, where
`k = |α|`. -/
theorem integral_norm_mconvolutionPower_four_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 4 =
      4 - 3 / Fintype.card α + 1 / (2 * (Fintype.card α : ℝ) ^ 2) := by
  rw [integral_norm_mconvolutionPower_freeWalkStep_succ,
    integral_norm_mconvolutionPower_three_freeWalkStep,
    measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd (by decide : Odd 3)]
  field_simp
  ring

end TauCeti
