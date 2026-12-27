/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.Algebra.MonoidAlgebra.FreeGroup
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.MeasureTheory.Group.Convolution.Countable
import TauCeti.Probability.RandomWalk.Group.Measure

/-!
# The first steps of the simple random walk on a free group

Let `Xₙ` be the simple random walk on the free group of rank `k = |α|`, started at `1`, and let
`μ^{*n}` be its law at time `n`. This file computes the first few of these laws exactly.

Every step changes the parity of the word length, so `|Xₙ|` has the parity of `n` and the walk
returns to `1` only at even times. After two steps the walk is back at `1` with probability
`1 / (2k)`, and otherwise uniform on the `2k (2k - 1)` words of length two, each of mass
`1 / (2k)²`. This law has Shannon entropy `H(μ^{*2}) = (2 - 1 / (2k)) log (2k)`, which falls short
of `2 H(μ) = 2 log (2k)` by the entropy lost to backtracking.

By `TauCeti.integral_norm_mconvolutionPower_freeWalkStep` the mean word length at time `n` is
determined by the return probabilities before `n`, so these values give `E|Xₙ|` for `n ≤ 4`.

## Main results

* `TauCeti.measureReal_mconvolutionPower_freeWalkStep_singleton`: the masses of `μ^{*n}` are the
  coefficients of the `n`-th power of the step law in the group algebra.
* `TauCeti.mconvolutionPower_freeWalkStep_singleton_eq_zero`: `μ^{*n}` gives no mass to words whose
  length has the other parity than `n`.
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
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [Fintype α] [MeasurableSpace (FreeGroup α)]
  [MeasurableSingletonClass (FreeGroup α)]

/-- The masses of the law of the simple random walk at time `n` are the coefficients of the `n`-th
power of the step law `TauCeti.freeGroupStep α` in the group algebra. -/
theorem measureReal_mconvolutionPower_freeWalkStep_singleton (n : ℕ) (g : FreeGroup α) :
    ((freeWalkStep α).mconvolutionPower n).real {g} = (freeGroupStep α ^ n).coeff g := by
  rw [measureReal_mconvolutionPower_singleton, ← MonoidAlgebra.convPow_coeff]
  simp_rw [freeWalkStep_real_singleton]

variable [DecidableEq α]

/-- **Parity of the simple random walk.** At time `n` the walk is at a word whose length has the
parity of `n`: every other word has mass zero. -/
theorem mconvolutionPower_freeWalkStep_singleton_eq_zero {n : ℕ} {g : FreeGroup α}
    (h : ¬(Even g.norm ↔ Even n)) : (freeWalkStep α).mconvolutionPower n {g} = 0 := by
  contrapose! h
  induction n generalizing g with
  | zero =>
    have : g = 1 := by
      by_contra hg
      simp [Ne.symm hg] at h
    simp [this]
  | succ n ih =>
    rw [mconvolutionPower_succ, mconv_apply_singleton_ne_zero_iff] at h
    obtain ⟨x, hx, s, hs, rfl⟩ := h
    have hs1 : s.norm = 1 := by simp_all
    simp [even_norm_mul_iff, ih hx, hs1, Nat.even_add_one]

omit [DecidableEq α] in
/-- The simple random walk on a free group does not return to `1` at odd times. -/
theorem mconvolutionPower_freeWalkStep_singleton_one_of_odd {n : ℕ} (hn : Odd n) :
    (freeWalkStep α).mconvolutionPower n {1} = 0 := by
  classical
  exact mconvolutionPower_freeWalkStep_singleton_eq_zero (by simpa using hn)

/-- **The simple random walk after two steps.** It is at `1` with probability `1 / (2k)`, where
`k = |α|`, and at each word of length two with probability `1 / (2k)²`. -/
theorem measureReal_mconvolutionPower_two_freeWalkStep_singleton (g : FreeGroup α) :
    ((freeWalkStep α).mconvolutionPower 2).real {g} =
      if g = 1 then (2 * Fintype.card α : ℝ)⁻¹
      else if g.norm = 2 then ((2 * Fintype.card α : ℝ) ^ 2)⁻¹ else 0 := by
  rw [measureReal_mconvolutionPower_freeWalkStep_singleton, freeGroupStep_eq_smul_sphereSum_one,
    smul_pow, sq (sphereSum ℝ 1), sphereSum_one_mul_sphereSum_one, ← sphereSum_zero,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add, add_apply,
    MonoidAlgebra.coeff_smul_apply, coeff_sphereSum, coeff_sphereSum]
  rcases eq_or_ne g 1 with rfl | hg
  · rcases eq_or_ne (Fintype.card α : ℝ) 0 with hk | hk
    · simp [hk]
    · simp
      field_simp
  · simp only [hg, FreeGroup.norm_eq_zero, ite_false, smul_zero, add_zero, inv_pow]
    split_ifs <;> simp

omit [DecidableEq α] in
/-- **Entropy of the simple random walk after two steps.** With `k = |α|`, it is
`H(μ^{*2}) = (2 - 1 / (2k)) log (2k)`. -/
theorem countablePartitionEntropy_mconvolutionPower_two_freeWalkStep :
    countablePartitionEntropy ((freeWalkStep α).mconvolutionPower 2) id =
      ENNReal.ofReal ((2 - (2 * Fintype.card α : ℝ)⁻¹) * log (2 * Fintype.card α)) := by
  classical
  set d : ℝ := 2 * Fintype.card α with hd
  have hsupp (g : FreeGroup α) (hg : g ∉ insert 1 (sphere 2)) :
      ENNReal.ofReal (negMulLog (((freeWalkStep α).mconvolutionPower 2).real (id ⁻¹' {g}))) =
        0 := by
    rw [mem_insert, mem_sphere, not_or] at hg
    rw [Set.preimage_id, measureReal_mconvolutionPower_two_freeWalkStep_singleton]
    simp [hg]
  have hnonneg (g : FreeGroup α) :
      0 ≤ negMulLog (((freeWalkStep α).mconvolutionPower 2).real (id ⁻¹' {g})) :=
    negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hsphere : ∀ g ∈ (sphere 2 : Finset (FreeGroup α)),
      negMulLog (((freeWalkStep α).mconvolutionPower 2).real (id ⁻¹' {g})) =
        negMulLog (d ^ 2)⁻¹ := fun g hg ↦ by
    have h2 := mem_sphere.1 hg
    have h1 : g ≠ 1 := by rintro rfl; simp at h2
    rw [Set.preimage_id, measureReal_mconvolutionPower_two_freeWalkStep_singleton]
    simp [h1, h2, hd]
  rw [countablePartitionEntropy_def, tsum_eq_sum hsupp,
    ← ENNReal.ofReal_sum_of_nonneg fun g _ ↦ hnonneg g, sum_insert (by simp), sum_congr rfl hsphere,
    sum_const, card_sphere_succ, Set.preimage_id,
    measureReal_mconvolutionPower_two_freeWalkStep_singleton, ite_eq_left rfl, ← hd]
  congr 1
  rcases (Fintype.card α).eq_zero_or_pos with hk | hk
  · simp [hd, hk]
  · have hd0 : d ≠ 0 := by positivity
    rw [nsmul_eq_mul, pow_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rw [← hd, negMulLog, negMulLog, log_inv, log_inv, log_pow]
    push_cast
    field_simp
    ring

/-! ### Mean word lengths -/

omit [DecidableEq α] in
/-- The return probability of the simple random walk at time two is `1 / (2k)`, where
`k = |α|`. -/
theorem measureReal_mconvolutionPower_two_freeWalkStep_singleton_one :
    ((freeWalkStep α).mconvolutionPower 2).real {1} = (2 * Fintype.card α : ℝ)⁻¹ := by
  classical
  simp only [measureReal_mconvolutionPower_two_freeWalkStep_singleton, ite_true]

omit [DecidableEq α] in
/-- The simple random walk on a free group does not return to `1` at odd times. -/
private theorem measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd {n : ℕ}
    (hn : Odd n) : ((freeWalkStep α).mconvolutionPower n).real {1} = 0 := by
  rw [measureReal_def, mconvolutionPower_freeWalkStep_singleton_one_of_odd hn, ENNReal.toReal_zero]

variable [Nonempty α]

/-- After one step the word length of the simple random walk is `1`. -/
theorem integral_norm_mconvolutionPower_one_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 1 = 1 := by
  rw [integral_norm_mconvolutionPower_freeWalkStep, sum_range_one, mconvolutionPower_zero]
  simp
  field_simp
  ring

/-- After two steps the mean word length of the simple random walk is `2 - 1/k`, where
`k = |α|`. -/
theorem integral_norm_mconvolutionPower_two_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 2 = 2 - 1 / Fintype.card α := by
  rw [integral_norm_mconvolutionPower_freeWalkStep, sum_range_succ, sum_range_one,
    measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd odd_one, mconvolutionPower_zero]
  simp
  field_simp
  ring

/-- After three steps the mean word length of the simple random walk is `3 - 2/k + 1/(2k²)`, where
`k = |α|`. -/
theorem integral_norm_mconvolutionPower_three_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 3 =
      3 - 2 / Fintype.card α + 1 / (2 * (Fintype.card α : ℝ) ^ 2) := by
  rw [integral_norm_mconvolutionPower_freeWalkStep, sum_range_succ, sum_range_succ, sum_range_one,
    measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd odd_one,
    measureReal_mconvolutionPower_two_freeWalkStep_singleton_one, mconvolutionPower_zero]
  simp
  field_simp
  ring

/-- After four steps the mean word length of the simple random walk is `4 - 3/k + 1/(2k²)`, where
`k = |α|`. -/
theorem integral_norm_mconvolutionPower_four_freeWalkStep :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower 4 =
      4 - 3 / Fintype.card α + 1 / (2 * (Fintype.card α : ℝ) ^ 2) := by
  rw [integral_norm_mconvolutionPower_freeWalkStep, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one, measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd odd_one,
    measureReal_mconvolutionPower_two_freeWalkStep_singleton_one,
    measureReal_mconvolutionPower_freeWalkStep_singleton_one_of_odd (by decide : Odd 3),
    mconvolutionPower_zero]
  simp
  field_simp
  ring

end TauCeti
