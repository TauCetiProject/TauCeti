/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.KemenyConstant.Lumping
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Probability.MarkovChain.Examples.LazyCycle.Spectrum

/-!
# Examples: Kemeny's constant before and after lumping

Lumping an irreducible chain on `n` states along a surjective map onto `m` blocks lowers the trace
of its fundamental matrix by at least `(n - m) / 2`
(`ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`). This file works out two
examples, and the constant of a walk on a triangle.

* The rotation `x ↦ x + 1` of `ℤ/n` has Kemeny constant `(n - 1) / 2`, and for `m ∣ n` it lumps
  by reduction modulo `m` onto the rotation of `ℤ/m`. The drop is exactly `(n - m) / 2`, so the
  bound is sharp.
* The walk `TauCeti.Probability.cycleStep` on `ℤ/4` that steps `+1` with probability `2 / 3` and
  `-1` with probability `1 / 3` has period `2` and is not reversible. It lumps by parity onto the
  exchange chain on two states. The constants are `23 / 10` and `1 / 2`, so the drop `9 / 5` is
  larger than the guaranteed `1`.
* The same walk on the triangle `ℤ/3` is not reversible either. Its eigenvalues other than `1` are a
  pair of complex conjugates, and its constant is `9 / 7`, above Hunter's lower bound `1`.
-/

public section

noncomputable section

open MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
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

/-! ### A biased walk on a triangle -/

/-- The walk on the triangle that steps `+1` with probability `2 / 3` and `-1` with probability
`1 / 3` has Kemeny constant `9 / 7`, for any probability measure `π`. Its eigenvalues other than `1`
are `-1/2 ± i √3/6`. -/
theorem trace_fundamentalMatrix_cycleStep_three_two_thirds (π : Measure (ZMod 3))
    [IsProbabilityMeasure π] :
    ((cycleStep 3 ⟨2 / 3, by norm_num, by norm_num⟩).fundamentalMatrix π).trace = 9 / 7 := by
  have hc₁ : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hs₁ : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc₂ : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    ring
  have hs₂ : Real.sin (2 * Real.pi * 2 / 3) = -(√3 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hroots : (cycleStep 3 ⟨2 / 3, by norm_num, by norm_num⟩).transitionMatrix.charpoly.aroots ℂ =
      {1, -1 / 2 + (√3 / 6 : ℝ) * Complex.I, -1 / 2 - (√3 / 6 : ℝ) * Complex.I} := by
    have hprod : ((cycleStep 3 ⟨2 / 3, by norm_num, by norm_num⟩).transitionMatrix.map
        (algebraMap ℝ ℂ)).charpoly = (Multiset.map (fun a ↦ X - C a)
          {1, -1 / 2 + (√3 / 6 : ℝ) * Complex.I, -1 / 2 - (√3 / 6 : ℝ) * Complex.I}).prod := by
      rw [charpoly_map_transitionMatrix_cycleStep]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, mul_zero,
        zero_div, Real.cos_zero, Real.sin_zero, Nat.cast_one, mul_one, Nat.cast_ofNat, hc₁, hs₁,
        hc₂, hs₂, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, ← mul_assoc]
      congr 4 <;> push_cast <;> ring
    rw [← Matrix.roots_charpoly_map_eq_aroots, hprod, roots_multiset_prod_X_sub_C]
  -- The two numbers `1 - λ` are complex conjugates with product `9/4 + 1/12 = 7/3`.
  have hmul : (1 - (-1 / 2 + (√3 / 6 : ℝ) * Complex.I)) *
      (1 - (-1 / 2 - (√3 / 6 : ℝ) * Complex.I)) = 7 / 3 := by
    have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_three, Complex.ofReal_ofNat]
    push_cast
    linear_combination (1 / 36 : ℂ) * h3 - (√3 : ℂ) ^ 2 / 36 * Complex.I_sq
  have hne := hmul.trans_ne (by norm_num : (7 / 3 : ℂ) ≠ 0)
  refine Complex.ofReal_injective ?_
  rw [Kernel.trace_fundamentalMatrix_eq_sum_roots, hroots]
  simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  rw [inv_add_inv (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hmul]
  push_cast
  ring

end TauCeti.Examples.KemenyConstant
