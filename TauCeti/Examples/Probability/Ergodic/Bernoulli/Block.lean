/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.Bernoulli.Block
import TauCeti.MeasureTheory.Constructions.FullShift.Shift

/-!
# Checks for block Bernoulli measures

The event `{ε 0 = ε 1 = 1}` has mass `s²` under `Bern(s)^{⊗ℤ}` and `(s + s²)/2` under the
phase-randomised block measure `β_s` (`infinitePi_bernoulli_real_apply_zero_one`,
`phaseBlockBernoulli_real_apply_zero_one`): at `s = 1/2` these are `1/4` and `3/8`
(`infinitePi_bernoulli_real_apply_zero_one_half`, `phaseBlockBernoulli_real_apply_zero_one_half`),
and they agree only at `s ∈ {0, 1}` (`sq_eq_add_sq_div_two_iff`), so for `0 < s < 1` the two
ergodic shift-invariant measures of density `s` are distinct
(`phaseBlockBernoulli_ne_infinitePi_bernoulli`).
-/

public section

open MeasureTheory Set SymbolicDynamics.FullShift ProbabilityTheory unitInterval

namespace TauCeti.Examples.BlockBernoulli

/-- Under a Bernoulli measure, two distinct coordinates are independent. -/
theorem infinitePi_const_real_and {A : Type*} [MeasurableSpace A] (p : Measure A)
    [IsProbabilityMeasure p] {i j : ℤ} (hij : i ≠ j) {a b : Set A} (ha : MeasurableSet a)
    (hb : MeasurableSet b) :
    (Measure.infinitePi fun _ : ℤ => p).real {ε | ε i ∈ a ∧ ε j ∈ b} = p.real a * p.real b := by
  classical
  have hset : {ε : ℤ → A | ε i ∈ a ∧ ε j ∈ b} =
      Set.pi (({i, j} : Finset ℤ) : Set ℤ) fun k => if k = i then a else b := by
    ext ε
    simp [hij.symm]
  rw [hset, measureReal_def, Measure.infinitePi_pi (X := fun _ : ℤ => A) (μ := fun _ => p)
    fun k _ => by split_ifs <;> assumption,
    Finset.prod_pair hij]
  simp [hij.symm, ENNReal.toReal_mul, measureReal_def]

theorem measurableSet_setOf_and (i j : ℤ) :
    MeasurableSet {ε : ℤ → Bool | ε i = true ∧ ε j = true} :=
  (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)

variable (s : I)

/-- Under `Bern(s)^{⊗ℤ}`, `{ε 0 = ε 1 = 1}` has mass `s²`. -/
theorem infinitePi_bernoulli_real_apply_zero_one :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).real {ε | ε 0 = true ∧ ε 1 = true} =
      (s : ℝ) ^ 2 := by
  have h := infinitePi_const_real_and (Ber(true, false, s)) (i := 0) (j := 1) (by decide)
    (MeasurableSet.of_discrete (s := {true})) (MeasurableSet.of_discrete (s := {true}))
  simp only [mem_singleton_iff] at h
  rw [h]
  simp [sq]

/-- Under the block measure `β`, `{ε 0 = ε 1 = 1}` has mass `s`: positions `0` and `1` form one
block. -/
theorem blockBernoulli_real_apply_zero_one :
    (blockBernoulli s).real {ε | ε 0 = true ∧ ε 1 = true} = s := by
  have hpre : interleavePairs ⁻¹' {ε : ℤ → Bool | ε 0 = true ∧ ε 1 = true} =
      (fun p : ℤ → Bool × Bool => p 0) ⁻¹' {q | q.1 = true ∧ q.2 = true} := by
    ext p
    have h1 := interleavePairs_two_mul_add_one p 0
    have h0 := interleavePairs_two_mul p 0
    simp only [mul_zero, zero_add] at h0 h1
    simp [h0, h1]
  rw [blockBernoulli_def,
    map_measureReal_apply measurable_interleavePairs (measurableSet_setOf_and 0 1),
    hpre,
    infinitePi_const_real_preimage_eval _ _ MeasurableSet.of_discrete, pairBernoulli_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp)]

/-- Under `σ_*β`, `{ε 0 = ε 1 = 1}` has mass `s²`: positions `-1` and `0` lie in different
blocks. -/
theorem map_blockBernoulli_real_apply_zero_one :
    ((blockBernoulli s).map (shift (-1))).real {ε | ε 0 = true ∧ ε 1 = true} = (s : ℝ) ^ 2 := by
  have hpre : shift (-1) ⁻¹' {ε : ℤ → Bool | ε 0 = true ∧ ε 1 = true} =
      {ε | ε (-1) = true ∧ ε 0 = true} := by
    ext ε
    simp
  have hpre' : interleavePairs ⁻¹' {ε : ℤ → Bool | ε (-1) = true ∧ ε 0 = true} =
      {p : ℤ → Bool × Bool | p (-1) ∈ {q | q.2 = true} ∧ p 0 ∈ {q | q.1 = true}} := by
    ext p
    have h1 := interleavePairs_two_mul_add_one p (-1)
    have h0 := interleavePairs_two_mul p 0
    norm_num at h0 h1
    simp [h0, h1]
  rw [map_measureReal_apply (measurable_shift _) (measurableSet_setOf_and 0 1), hpre,
    blockBernoulli_def,
    map_measureReal_apply measurable_interleavePairs (measurableSet_setOf_and (-1) 0),
    hpre',
    infinitePi_const_real_and _ (by decide) MeasurableSet.of_discrete MeasurableSet.of_discrete,
    pairBernoulli_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp),
    sq]

/-- Under `β_s`, `{ε 0 = ε 1 = 1}` has mass `(s + s²)/2`. -/
theorem phaseBlockBernoulli_real_apply_zero_one :
    (phaseBlockBernoulli s).real {ε | ε 0 = true ∧ ε 1 = true} = (s + (s : ℝ) ^ 2) / 2 := by
  rw [phaseBlockBernoulli_def, measureReal_ennreal_smul_apply, measureReal_add_apply,
    blockBernoulli_real_apply_zero_one, map_blockBernoulli_real_apply_zero_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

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
