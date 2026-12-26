/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.KemenyConstant.Lumping

/-!
# Examples: Kemeny's constant before and after lumping

Lumping an irreducible chain on `n` states along a surjective map onto `m` blocks lowers the trace
of its fundamental matrix by at least `(n - m) / 2`
(`ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`). This file works out two
examples.

* The rotation `x ↦ x + 1` of `ℤ/n` has Kemeny constant `(n - 1) / 2`, and for `m ∣ n` it lumps
  by reduction modulo `m` onto the rotation of `ℤ/m`. The drop is exactly `(n - m) / 2`, so the
  bound is sharp.
* The walk `TauCeti.Probability.cycleStep` on `ℤ/4` that steps `+1` with probability `2 / 3` and
  `-1` with probability `1 / 3` has period `2` and is not reversible. It lumps by parity onto the
  exchange chain on two states. The constants are `23 / 10` and `1 / 2`, so the drop `9 / 5` is
  larger than the guaranteed `1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.KemenyConstant

/-! ### Rotations -/

/-- The rotation of `ℤ/n` has Kemeny constant `(n - 1) / 2`, the least possible value on `n`
states. -/
theorem trace_fundamentalMatrix_cycleKernel (n : ℕ) [NeZero n] (π : Measure (Fin n))
    [IsProbabilityMeasure π] :
    ((cycleKernel n).fundamentalMatrix π).trace = ((n : ℝ) - 1) / 2 := by
  have h := (Kernel.trace_fundamentalMatrix_eq_card_sub_one_div_two_iff
    (κ := cycleKernel n) (π := π)).2 ⟨Equiv.addRight 1, fun x ↦ by simp⟩
  rwa [Fintype.card_fin] at h

/-- For `m ∣ n`, the rotation of `ℤ/n` lumps by reduction modulo `m` onto the rotation of
`ℤ/m`. -/
theorem isLumping_cycleKernel {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) :
    (cycleKernel n).IsLumping (fun x ↦ Fin.ofNat m x) (cycleKernel m) := by
  refine Kernel.isLumping_def.2 fun x t ↦ ?_
  have hstep : Fin.ofNat m (x + 1 : Fin n) = Fin.ofNat m x + 1 := by
    ext
    simp [Fin.val_add, Nat.mod_mod_of_dvd _ hmn]
  rw [cycleKernel_apply, cycleKernel_apply, Measure.dirac_apply' _ (.of_discrete),
    Measure.dirac_apply' _ (measurableSet_singleton t)]
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hstep, Pi.one_apply]

-- The bound for lumped chains is attained: from the rotation of `ℤ/n` to that of `ℤ/m`, Kemeny's
-- constant drops by exactly `(n - m) / 2`.
example {m n : ℕ} [NeZero m] [NeZero n] (π : Measure (Fin n)) [IsProbabilityMeasure π]
    (π' : Measure (Fin m)) [IsProbabilityMeasure π'] :
    ((cycleKernel m).fundamentalMatrix π').trace + ((n : ℝ) - m) / 2 =
      ((cycleKernel n).fundamentalMatrix π).trace := by
  rw [trace_fundamentalMatrix_cycleKernel, trace_fundamentalMatrix_cycleKernel]
  ring

/-! ### A biased walk on `ℤ/4` -/

/-- The nearest-neighbour walk on `ℤ/4` changes parity at each step, so whatever the probability `p`
of stepping `+1`, it lumps by parity onto the exchange chain. -/
theorem isLumping_cycleStep_four (p : unitInterval) :
    (cycleStep 4 p).IsLumping (fun x ↦ Fin.ofNat 2 x.val) (cycleKernel 2) := by
  refine Kernel.isLumping_def.2 fun x t ↦ ?_
  have hadd : Fin.ofNat 2 (x + 1).val = Fin.ofNat 2 x.val + 1 := by decide +revert
  have hsub : Fin.ofNat 2 (x - 1).val = Fin.ofNat 2 x.val + 1 := by decide +revert
  rw [← Measure.map_apply .of_discrete (measurableSet_singleton t), cycleStep_apply,
    map_bernoulliMeasure' _ _ .of_discrete, hadd, hsub, bernoulliMeasure_self_eq_dirac,
    cycleKernel_apply]

/-- The transition matrix of the walk on `ℤ/4` that steps `+1` with probability `2 / 3` and `-1`
with probability `1 / 3`. -/
theorem transitionMatrix_cycleStep_four_two_thirds :
    (cycleStep 4 ⟨2 / 3, by norm_num, by norm_num⟩).transitionMatrix =
      Matrix.of fun x y ↦ if y = x + 1 then 2 / 3 else if y = x - 1 then 1 / 3 else 0 := by
  ext x y
  have hne : x + 1 ≠ x - 1 := by decide +revert
  rw [Kernel.transitionMatrix_apply, cycleStep_apply, Matrix.of_apply]
  split_ifs with h h'
  · subst h
    simp [hne.symm]
  · subst h'
    rw [bernoulliMeasure_real_apply_singleton_right _ hne]
    norm_num
  · simp [Ne.symm h, Ne.symm h']

/-- With the uniform law, which is stationary (`TauCeti.Probability.cycleStep_invariant_uniformOn`),
the walk on `ℤ/4` that steps `+1` with probability `2 / 3` and `-1` with probability `1 / 3` has
Kemeny constant `23 / 10`. -/
theorem trace_fundamentalMatrix_cycleStep_four_two_thirds :
    ((cycleStep 4 ⟨2 / 3, by norm_num, by norm_num⟩).fundamentalMatrix
      (uniformOn Set.univ)).trace = 23 / 10 := by
  have hstat : (uniformOn (Set.univ : Set (ZMod 4))).stationaryMatrix =
      Matrix.of fun _ _ ↦ 1 / 4 := by
    ext x y
    simp [Measure.stationaryMatrix_apply, measureReal_def, uniformOn_univ]
  -- The inverse of `1 - P + Π` is the circulant matrix with first row `(33, 11, -3, -1) / 40`.
  have hinv : (1 - (cycleStep 4 ⟨2 / 3, by norm_num, by norm_num⟩).transitionMatrix +
      (uniformOn (Set.univ : Set (ZMod 4))).stationaryMatrix)⁻¹ =
        Matrix.of fun x y ↦ if y = x then 33 / 40 else if y = x + 1 then 11 / 40 else
          if y = x + 2 then -3 / 40 else -1 / 40 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [transitionMatrix_cycleStep_four_two_thirds, hstat]
    ext x y
    -- `ZMod 4` reduces to `Fin 4`, so the sum lemma for `Fin` applies definitionally.
    have hsum (f : ZMod 4 → ℝ) : ∑ z, f z = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
    have hcases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide +revert
    simp only [Matrix.mul_apply, hsum, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply]
    obtain rfl | rfl | rfl | rfl := hcases x <;> obtain rfl | rfl | rfl | rfl := hcases y <;>
      norm_num +decide
  rw [Kernel.fundamentalMatrix_def, hinv, hstat]
  norm_num [Matrix.trace]

-- Lumping this walk by parity lowers Kemeny's constant from `23 / 10` to `1 / 2`, by `9 / 5`,
-- which is more than the guaranteed `(4 - 2) / 2 = 1`.
example : ((cycleStep 4 ⟨2 / 3, by norm_num, by norm_num⟩).fundamentalMatrix
      (uniformOn Set.univ)).trace -
    ((cycleKernel 2).fundamentalMatrix (uniformOn Set.univ)).trace = 9 / 5 := by
  rw [trace_fundamentalMatrix_cycleStep_four_two_thirds, trace_fundamentalMatrix_cycleKernel]
  norm_num

end TauCeti.Examples.KemenyConstant
