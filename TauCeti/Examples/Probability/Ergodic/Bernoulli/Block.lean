/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.Bernoulli.Block
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Probability.ProductMeasure

/-!
# Checks for block Bernoulli measures

The event `{ε 0 = ε 1 = 1}` has mass `s²` under `Bern(s)^{⊗ℤ}` and `(s + s²)/2` under the
phase-randomised block measure `β_s` (`infinitePi_bernoulli_real_apply_zero_one`,
`phaseBlockBernoulli_real_apply_zero_one`): at `s = 1/2` these are `1/4` and `3/8`
(`infinitePi_bernoulli_real_apply_zero_one_half`, `phaseBlockBernoulli_real_apply_zero_one_half`),
and they agree only at `s ∈ {0, 1}` (`sq_eq_add_sq_div_two_iff`), so for `0 < s < 1` the two
ergodic shift-invariant measures of density `s` are distinct
(`phaseBlockBernoulli_ne_infinitePi_bernoulli`). This is the edge-slope example of S. Sheffield,
*Random surfaces* (2005), Theorem 9.5.1, and R. Kenyon, *Lectures on dimers* (2009), Exercise 13;
see the references of `TauCeti.Probability.Ergodic.Bernoulli.Block`.
-/

public section

open MeasureTheory Set SymbolicDynamics.FullShift ProbabilityTheory unitInterval

namespace TauCeti.Examples.BlockBernoulli

private theorem measurableSet_setOf_and (i j : ℤ) :
    MeasurableSet {ε : ℤ → Bool | ε i = true ∧ ε j = true} :=
  (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)

variable (s : I)

/-- Under `Bern(s)^{⊗ℤ}`, `{ε 0 = ε 1 = 1}` has mass `s²`. -/
theorem infinitePi_bernoulli_real_apply_zero_one :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).real {ε | ε 0 = true ∧ ε 1 = true} =
      (s : ℝ) ^ 2 := by
  have h := infinitePi_real_setOf_mem_and_mem (fun _ : ℤ => Ber(true, false, s)) (i := 0) (j := 1)
    (by decide) (MeasurableSet.of_discrete (s := {true})) (MeasurableSet.of_discrete (s := {true}))
  simp only [mem_singleton_iff] at h
  rw [h]
  simp [sq]

/-- Under the block measure `β`, `{ε 0 = ε 1 = 1}` has mass `s`: positions `0` and `1` form one
block. -/
theorem blockBernoulli_real_apply_zero_one :
    (blockBernoulli s).real {ε | ε 0 = true ∧ ε 1 = true} = s := by
  have hpre : {ε : ℤ → Bool | ε 0 = true ∧ ε 1 = true} =
      (fun ε : ℤ → Bool => (ε (2 * 0), ε (2 * 0 + 1))) ⁻¹' {(true, true)} := by
    ext ε
    simp
  rw [hpre, (measurePreserving_block_blockBernoulli s 0).measureReal_preimage
    (MeasurableSet.of_discrete).nullMeasurableSet, pairBernoulli_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp)]

/-- Under `β`, `{ε (-1) = ε 0 = 1}` has mass `s²`: positions `-1` and `0` lie in different
blocks. -/
theorem blockBernoulli_real_apply_neg_one_zero :
    (blockBernoulli s).real {ε | ε (-1) = true ∧ ε 0 = true} = (s : ℝ) ^ 2 := by
  have hpre : interleavePairs ⁻¹' {ε : ℤ → Bool | ε (-1) = true ∧ ε 0 = true} =
      {p : ℤ → Bool × Bool | p (-1) ∈ {q | q.2 = true} ∧ p 0 ∈ {q | q.1 = true}} := by
    ext p
    have h1 := interleavePairs_two_mul_add_one p (-1)
    have h0 := interleavePairs_two_mul p 0
    norm_num at h0 h1
    simp [h0, h1]
  rw [blockBernoulli_def,
    map_measureReal_apply measurable_interleavePairs (measurableSet_setOf_and (-1) 0), hpre,
    infinitePi_real_setOf_mem_and_mem _ (by decide) MeasurableSet.of_discrete
      MeasurableSet.of_discrete, pairBernoulli_def, sq]
  congr 1 <;>
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp)
      (by simp)

/-- Under `β_s`, `{ε 0 = ε 1 = 1}` has mass `(s + s²)/2`. -/
theorem phaseBlockBernoulli_real_apply_zero_one :
    (phaseBlockBernoulli s).real {ε | ε 0 = true ∧ ε 1 = true} = (s + (s : ℝ) ^ 2) / 2 := by
  have hσ : shift (-1) ⁻¹' {ε : ℤ → Bool | ε 0 = true ∧ ε 1 = true} =
      {ε | ε (-1) = true ∧ ε 0 = true} := by
    ext ε
    simp
  rw [phaseBlockBernoulli_real_apply s (measurableSet_setOf_and 0 1), hσ,
    blockBernoulli_real_apply_zero_one, blockBernoulli_real_apply_neg_one_zero]

theorem infinitePi_bernoulli_real_apply_zero_one_half :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, ⟨1 / 2, by norm_num, by norm_num⟩)).real
      {ε | ε 0 = true ∧ ε 1 = true} = 1 / 4 := by
  rw [infinitePi_bernoulli_real_apply_zero_one]
  norm_num

theorem phaseBlockBernoulli_real_apply_zero_one_half :
    (phaseBlockBernoulli ⟨1 / 2, by norm_num, by norm_num⟩).real
      {ε | ε 0 = true ∧ ε 1 = true} = 3 / 8 := by
  rw [phaseBlockBernoulli_real_apply_zero_one]
  norm_num

/-- The two masses `s²` and `(s + s²)/2` agree only at `s ∈ {0, 1}`. -/
theorem sq_eq_add_sq_div_two_iff (s : ℝ) : s ^ 2 = (s + s ^ 2) / 2 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have : s * (s - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- For `0 < s < 1`, `β_s` and `Bern(s)^{⊗ℤ}` are distinct. -/
theorem phaseBlockBernoulli_ne_infinitePi_bernoulli (h0 : (s : ℝ) ≠ 0) (h1 : (s : ℝ) ≠ 1) :
    phaseBlockBernoulli s ≠ Measure.infinitePi fun _ : ℤ => Ber(true, false, s) := fun h => by
  have := phaseBlockBernoulli_real_apply_zero_one s
  rw [h, infinitePi_bernoulli_real_apply_zero_one] at this
  rcases (sq_eq_add_sq_div_two_iff s).1 this with h' | h'
  · exact h0 h'
  · exact h1 h'

end TauCeti.Examples.BlockBernoulli
