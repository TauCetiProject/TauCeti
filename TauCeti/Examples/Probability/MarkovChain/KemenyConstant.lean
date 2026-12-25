/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Examples.Cycle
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
* The walk on `ℤ/4` that steps `+1` with probability `2 / 3` and `-1` with probability `1 / 3` has
  period `2` and is not reversible. It lumps by parity onto the exchange chain on two states.
  The constants are `23 / 10` and `1 / 2`, so the drop `9 / 5` is larger than the guaranteed `1`.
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

/-- The walk on `ℤ/4` that steps `+1` with probability `2 / 3` and `-1` with probability `1 / 3`. -/
def biasedWalk : Kernel (Fin 4) (Fin 4) :=
  Matrix.rowStochastic.toKernel ⟨!![0, 2 / 3, 0, 1 / 3; 1 / 3, 0, 2 / 3, 0;
    0, 1 / 3, 0, 2 / 3; 2 / 3, 0, 1 / 3, 0], by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.eq ?_⟩
      fin_cases i <;> norm_num [Fin.sum_univ_four]⟩

instance : IsMarkovKernel biasedWalk :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- The transition matrix of the biased walk. -/
theorem transitionMatrix_biasedWalk :
    biasedWalk.transitionMatrix = !![0, 2 / 3, 0, 1 / 3; 1 / 3, 0, 2 / 3, 0;
      0, 1 / 3, 0, 2 / 3; 2 / 3, 0, 1 / 3, 0] := by
  rw [Kernel.transitionMatrix_def, biasedWalk, Matrix.rowStochastic.toMatrix_toKernel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The biased walk changes parity at each step, so it lumps by parity onto the exchange chain. -/
theorem isLumping_biasedWalk :
    biasedWalk.IsLumping (fun x ↦ Fin.ofNat 2 x) (cycleKernel 2) := by
  refine Kernel.isLumping_def.2 fun x t ↦ ?_
  have hfib : (fun y : Fin 4 ↦ Fin.ofNat 2 y) ⁻¹' {t} =
      ↑(Finset.univ.filter fun y : Fin 4 ↦ Fin.ofNat 2 y = t) := by
    ext y
    simp
  have hcycle : (cycleKernel 2 (Fin.ofNat 2 x)).real {t} =
      if Fin.ofNat 2 x + 1 = t then 1 else 0 := by
    rw [cycleKernel_apply, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton t)]
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
    split_ifs <;> simp
  rw [← measureReal_eq_measureReal_iff, hfib, ← sum_measureReal_singleton, Finset.sum_filter,
    hcycle]
  simp only [← Kernel.transitionMatrix_apply, transitionMatrix_biasedWalk, Fin.sum_univ_four]
  fin_cases x <;> fin_cases t <;> norm_num
  -- Remaining: `3 + 1 = 0` modulo `2`.
  decide

/-- With the uniform law, which is stationary, the biased walk on `ℤ/4` has Kemeny constant
`23 / 10`. -/
theorem trace_fundamentalMatrix_biasedWalk :
    (biasedWalk.fundamentalMatrix (uniformOn Set.univ)).trace = 23 / 10 := by
  have hstat : (uniformOn (Set.univ : Set (Fin 4))).stationaryMatrix =
      Matrix.of fun _ _ ↦ 1 / 4 := by
    ext x y
    simp [Measure.stationaryMatrix_apply, measureReal_def, uniformOn_univ]
  -- The inverse of `1 - P + Π` is the circulant matrix with first row `(33, 11, -3, -1) / 40`.
  have hinv : (1 - biasedWalk.transitionMatrix +
      (uniformOn (Set.univ : Set (Fin 4))).stationaryMatrix)⁻¹ =
        !![33 / 40, 11 / 40, -3 / 40, -1 / 40; -1 / 40, 33 / 40, 11 / 40, -3 / 40;
          -3 / 40, -1 / 40, 33 / 40, 11 / 40; 11 / 40, -3 / 40, -1 / 40, 33 / 40] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [transitionMatrix_biasedWalk, hstat]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  rw [Kernel.fundamentalMatrix_def, hinv, hstat, Matrix.trace_sub]
  norm_num [Matrix.trace, Fin.sum_univ_four]

-- Lumping the biased walk by parity lowers Kemeny's constant from `23 / 10` to `1 / 2`, by `9 / 5`,
-- which is more than the guaranteed `(4 - 2) / 2 = 1`.
example : (biasedWalk.fundamentalMatrix (uniformOn Set.univ)).trace -
    ((cycleKernel 2).fundamentalMatrix (uniformOn Set.univ)).trace = 9 / 5 := by
  rw [trace_fundamentalMatrix_biasedWalk, trace_fundamentalMatrix_cycleKernel]
  norm_num

end TauCeti.Examples.KemenyConstant
