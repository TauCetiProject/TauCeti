/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.Lumpability
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.MarkovChain.Examples.LazyCycle.KemenyConstant
import TauCeti.Probability.MarkovChain.Examples.LazyCycle.Spectrum
import TauCeti.Probability.MarkovChain.KemenyConstant.Lumping

/-!
# The walk on a path with reflecting ends

`pathStep m` is the simple random walk on the path `0 — 1 — ⋯ — m` with reflection at both ends:
from an interior vertex it moves to each of the two neighbours with probability `1/2`, and from an
end it moves to the only neighbour.

Folding the cycle `ZMod (2m)` along the diameter through `0` and `m` identifies `x` with `-x`, and
maps the cycle onto this path by `cycleFold m`, that is by `x ↦ min x (2m - x)`. The fold lumps the
symmetric nearest-neighbour walk on the cycle onto the walk on the path: from `x` and from `-x` the
walk enters each block `{y, -y}` with the same probability.

The eigenvalues of the walk on the path are `cos (πj/m)` for `0 ≤ j ≤ m`, each with multiplicity
one, and the eigenfunctions are `k ↦ cos (πjk/m)`. On the cycle the eigenvalues with `0 < j < m`
have multiplicity two, so the characteristic polynomial of the path divides that of the cycle, with
quotient `∏_{0 < j < m} (X - cos (πj/m))`. Comparing the eigenvalue formula for Kemeny's constant on
both sides of the fold, the constant `((2m)² - 1) / 6` of the cycle gives `(2m² + 1) / 6` for the
path.

## Main definitions

* `TauCeti.Probability.pathStep`: the walk on `{0, …, m}` with reflection at both ends.
* `TauCeti.Probability.cycleFold`: the map `x ↦ min x (2m - x)` from `ZMod (2m)` to `{0, …, m}`.

## Main statements

* `TauCeti.Probability.cycleFold_eq_cycleFold_iff`: the blocks of the fold are the sets `{x, -x}`.
* `TauCeti.Probability.isLumping_cycleStep_pathStep`: the fold lumps the symmetric walk on the cycle
  onto the walk on the path.
* `TauCeti.Probability.transitionMatrix_pathStep_mulVec_cos`: the eigenfunctions.
* `TauCeti.Probability.charpoly_transitionMatrix_pathStep`: the characteristic polynomial is
  `∏_{j ≤ m} (X - cos (πj/m))`.
* `TauCeti.Probability.charpoly_transitionMatrix_cycleStep_eq_pathStep_mul`: its quotient in the
  characteristic polynomial of the cycle.
* `TauCeti.Probability.trace_fundamentalMatrix_pathStep`: Kemeny's constant is `(2m² + 1) / 6`.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, §6.3 for lumpability.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 12.3.2, where the eigenfunctions of
  walks on a path are obtained by projecting those of a walk on a cycle.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory unitInterval
open Real (cos)

namespace TauCeti.Probability

/-! ### The walk on the path -/

/-- The simple random walk on the path `{0, …, m}` with reflection at both ends: from `0` it moves
to `1`, from `m` to `m - 1`, and from any other `k` to `k + 1` or `k - 1` with probability `1/2`
each. For `m = 0` there is one state, and the walk stays there. -/
def pathStep (m : ℕ) : Kernel (Fin (m + 1)) (Fin (m + 1)) :=
  Kernel.ofFunOfCountable fun k ↦ if k = 0 then Measure.dirac (k + 1)
    else if k = Fin.last m then Measure.dirac (k - 1) else bernoulliMeasure (k + 1) (k - 1) half

/-- The rows of the walk on the path. -/
theorem pathStep_apply {m : ℕ} (k : Fin (m + 1)) :
    pathStep m k = if k = 0 then Measure.dirac (k + 1)
      else if k = Fin.last m then Measure.dirac (k - 1)
        else bernoulliMeasure (k + 1) (k - 1) half := by
  rw [pathStep, Kernel.ofFunOfCountable, Kernel.coe_mk]

/-- From `0`, the walk on the path moves to `1`. -/
@[simp]
theorem pathStep_apply_zero (m : ℕ) : pathStep m 0 = Measure.dirac 1 := by
  simp [pathStep_apply]

/-- From the last vertex, the walk on the path moves to the previous one. -/
@[simp]
theorem pathStep_apply_last (m : ℕ) :
    pathStep m (Fin.last m) = Measure.dirac (Fin.last m - 1) := by
  rcases eq_or_ne (Fin.last m) 0 with h | h
  · obtain rfl : m = 0 := by simpa using h
    exact congrArg Measure.dirac (Subsingleton.elim (α := Fin 1) _ _)
  · simp [pathStep_apply, h]

/-- From an interior vertex, the walk on the path moves to each neighbour with probability `1/2`. -/
theorem pathStep_apply_of_ne {m : ℕ} {k : Fin (m + 1)} (h₀ : k ≠ 0) (h : k ≠ Fin.last m) :
    pathStep m k = bernoulliMeasure (k + 1) (k - 1) half := by
  rw [pathStep_apply, ite_eq_right h₀, ite_eq_right h]

/-- Every row of the walk on the path is a probability measure. -/
instance (m : ℕ) : IsMarkovKernel (pathStep m) :=
  ⟨fun k ↦ by rw [pathStep_apply]; split_ifs <;> infer_instance⟩

/-! ### Folding the cycle onto the path -/

/-- The fold `x ↦ min x (2m - x)` of the cycle of length `2m` onto the path `{0, …, m}`, where `x`
is represented in `{0, …, 2m - 1}`. It identifies `x` with `-x`. -/
def cycleFold (m : ℕ) (x : ZMod (2 * m)) : Fin (m + 1) :=
  ⟨min x.val (2 * m - x.val), by omega⟩

/-- The value of the fold. -/
@[simp]
theorem val_cycleFold (m : ℕ) (x : ZMod (2 * m)) :
    (cycleFold m x : ℕ) = min x.val (2 * m - x.val) := by
  rw [cycleFold]

variable {m : ℕ}

/-- The fold maps the residue of `k ≤ m` to `k`. -/
@[simp]
theorem cycleFold_natCast (k : Fin (m + 1)) : cycleFold m (k : ℕ) = k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim (α := Fin 1) _ _
  · ext
    rw [val_cycleFold, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- The fold of the cycle maps onto the path. -/
theorem cycleFold_surjective (m : ℕ) : Function.Surjective (cycleFold m) :=
  fun k ↦ ⟨(k : ℕ), cycleFold_natCast k⟩

/-- The fold identifies `x` with `-x`. -/
@[simp]
theorem cycleFold_neg (x : ZMod (2 * m)) : cycleFold m (-x) = cycleFold m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim (α := Fin 1) _ _
  have : NeZero m := ⟨hm.ne'⟩
  ext
  rw [val_cycleFold, val_cycleFold, ZMod.neg_val]
  have := x.val_lt
  split_ifs with h
  · simp [h]
  · omega

/-- **The blocks of the fold.** Two vertices of the cycle have the same image in the path exactly
when they are equal or opposite. This needs `m ≥ 1`: for `m = 0` the cycle is `ℤ`, and the fold is
constant. -/
theorem cycleFold_eq_cycleFold_iff [NeZero m] {x y : ZMod (2 * m)} :
    cycleFold m x = cycleFold m y ↔ x = y ∨ x = -y := by
  rw [← ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs, ZMod.valMinAbs_natAbs_eq_min,
    ZMod.valMinAbs_natAbs_eq_min, ← val_cycleFold, ← val_cycleFold, Fin.val_inj]

/-- The image under the fold of the row of the walk on the cycle at the residue of a vertex `k` of
the path is the row at `k` of the walk on the path. -/
private theorem bernoulliMeasure_cycleFold_natCast [NeZero m] (k : Fin (m + 1)) :
    bernoulliMeasure (cycleFold m ((k : ℕ) + 1)) (cycleFold m ((k : ℕ) - 1)) half =
      pathStep m k := by
  have hadd (hk : k ≠ Fin.last m) : cycleFold m ((k : ℕ) + 1) = k + 1 := by
    rw [← cycleFold_natCast (k + 1), Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hk),
      Nat.cast_add_one]
  have hsub (hk : k ≠ 0) : cycleFold m ((k : ℕ) - 1) = k - 1 := by
    have hk' : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hk)
    rw [← cycleFold_natCast (k - 1), Fin.val_sub_one_of_ne_zero hk, Nat.cast_sub hk', Nat.cast_one]
  rcases eq_or_ne k 0 with rfl | h₀
  · -- Both neighbours of `0` in the cycle are mapped to `1`.
    have h := hadd Fin.last_pos'.ne
    have h' : cycleFold m (((0 : Fin (m + 1)) : ℕ) - 1) = 0 + 1 := by
      rw [← h, ← cycleFold_neg]
      simp
    rw [h, h', bernoulliMeasure_self_eq_dirac, zero_add, pathStep_apply_zero]
  rcases eq_or_ne k (Fin.last m) with rfl | h
  · -- Both neighbours of `m` in the cycle are mapped to `m - 1`.
    have h := hsub h₀
    have h' : cycleFold m (((Fin.last m : Fin (m + 1)) : ℕ) + 1) = Fin.last m - 1 := by
      rw [← h, ← cycleFold_neg]
      congr 1
      -- `-(m + 1) = m - 1` modulo `2m`.
      have h2m : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
      push_cast at h2m
      rw [Fin.val_last]
      linear_combination -h2m
    rw [h, h', bernoulliMeasure_self_eq_dirac, pathStep_apply_last]
  · rw [hadd h, hsub h₀, pathStep_apply_of_ne h₀ h]

/-- **Lumping the cycle onto the path.** For `m ≥ 1`, the fold of the cycle of length `2m` lumps the
symmetric nearest-neighbour walk on the cycle onto the walk on the path `{0, …, m}` with reflection
at both ends. -/
theorem isLumping_cycleStep_pathStep (m : ℕ) [NeZero m] :
    (cycleStep (2 * m) half).IsLumping (cycleFold m) (pathStep m) := by
  refine Kernel.isLumping_def.2 fun x t ↦ ?_
  rw [← Measure.map_apply .of_discrete (measurableSet_singleton t), cycleStep_apply,
    map_bernoulliMeasure' _ _ .of_discrete, ← bernoulliMeasure_cycleFold_natCast]
  -- The vertex `x` is the residue of `k = cycleFold m x` or its opposite.
  rcases cycleFold_eq_cycleFold_iff.1 (cycleFold_natCast (cycleFold m x)).symm with h | h
  · rw [← h]
  · rw [← bernoulliMeasure_symm, symm_half]
    generalize ((cycleFold m x : ℕ) : ZMod (2 * m)) = y at h ⊢
    subst h
    rw [← cycleFold_neg (-y + 1), ← cycleFold_neg (-y - 1)]
    congr 3 <;> ring

/-- The walk on the path is irreducible. -/
instance isIrreducible_pathStep (m : ℕ) : Kernel.IsIrreducible Measure.count (pathStep m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Kernel.isIrreducible_count_iff_forall_reaches.2 fun x y ↦ ?_
    rw [Subsingleton.elim (α := Fin 1) x y]
    simp
  · have : NeZero m := ⟨hm.ne'⟩
    exact (isLumping_cycleStep_pathStep m).isIrreducible .of_discrete (isIrreducible_cycleStep half)
      (cycleFold_surjective m)

/-! ### The spectrum -/

/-- One step of the walk on the path averages a function over the neighbours. -/
theorem transitionMatrix_pathStep_mulVec (m : ℕ) (f : Fin (m + 1) → ℝ) :
    (pathStep m).transitionMatrix.mulVec f = fun k ↦ if k = 0 then f (k + 1)
      else if k = Fin.last m then f (k - 1) else (f (k + 1) + f (k - 1)) / 2 := by
  ext k
  rw [Kernel.transitionMatrix_mulVec]
  beta_reduce
  rw [pathStep_apply]
  split_ifs
  · simp
  · simp
  · rw [integral_bernoulliMeasure, coe_half]
    simp only [smul_eq_mul]
    ring

/-- **The eigenfunctions of the walk on the path.** For every natural number `j`, the function
`k ↦ cos (πjk/m)` is an eigenfunction with eigenvalue `cos (πj/m)`. Those with `j ≤ m` have distinct
eigenvalues, so they exhaust the spectrum. -/
theorem transitionMatrix_pathStep_mulVec_cos (m j : ℕ) :
    (pathStep m).transitionMatrix.mulVec (fun k ↦ cos (Real.pi * j / m * (k : ℕ))) =
      cos (Real.pi * j / m) • fun k : Fin (m + 1) ↦ cos (Real.pi * j / m * (k : ℕ)) := by
  set θ : ℝ := Real.pi * j / m with hθ
  rw [transitionMatrix_pathStep_mulVec]
  ext k
  rw [Pi.smul_apply, smul_eq_mul]
  split_ifs with h₀ h
  · subst h₀
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hθ]
    · have : NeZero m := ⟨hm.ne'⟩
      rw [Fin.val_add_one_of_lt Fin.last_pos']
      simp
  · subst h
    have hm : m ≠ 0 := by simpa using h₀
    -- The angle at the last vertex is a multiple of `π`.
    have hlast : θ * m = j * Real.pi := by
      rw [hθ]
      field_simp
    rw [Fin.val_sub_one_of_ne_zero h₀, Fin.val_last, Nat.cast_pred (Nat.pos_of_ne_zero hm), mul_sub,
      hlast, mul_one, Real.cos_nat_mul_pi_sub, Real.cos_nat_mul_pi, mul_comm]
  · rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h), Fin.val_sub_one_of_ne_zero h₀,
      Nat.cast_pred (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 h₀)), Nat.cast_add_one, mul_add,
      mul_sub, mul_one, Real.cos_add, Real.cos_sub]
    ring

/-- **The characteristic polynomial of the walk on the path.** The eigenvalues are the `m + 1`
distinct numbers `cos (πj/m)` for `0 ≤ j ≤ m`. -/
theorem charpoly_transitionMatrix_pathStep (m : ℕ) :
    (pathStep m).transitionMatrix.charpoly =
      ∏ j ∈ range (m + 1), (X - C (cos (Real.pi * j / m))) := by
  have hmem (j : Fin (m + 1)) : Real.pi * (j : ℕ) / m ∈ Set.Icc 0 Real.pi := by
    have hj : ((j : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (Nat.le_of_lt_succ j.is_lt)
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right Real.pi_pos.le (div_le_one_of_le₀ hj (by positivity))
  have hinj : Function.Injective fun j : Fin (m + 1) ↦ cos (Real.pi * (j : ℕ) / m) := fun i j h ↦ by
    have h' := Real.injOn_cos (hmem i) (hmem j) h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim (α := Fin 1) _ _
    · field_simp at h'
      exact Fin.ext (by exact_mod_cast h')
  obtain ⟨P, hP⟩ := (pathStep m).transitionMatrix.exists_mul_eq_mul_diagonal_of_isRoot_charpoly
    hinj fun j ↦ by
      rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      exact ⟨_, fun h ↦ by simpa using congrFun h 0, transitionMatrix_pathStep_mulVec_cos m j⟩
  rw [Matrix.charpoly_eq_prod_of_mul_eq_mul_diagonal hP,
    Fin.prod_univ_eq_prod_range fun j ↦ X - C (cos (Real.pi * j / m))]

/-- **The quotient of the characteristic polynomials under the fold.** The characteristic polynomial
of the symmetric walk on the cycle of length `2m` is that of the walk on the path times
`∏_{0 < j < m} (X - cos (πj/m))`: the eigenvalues `cos (πj/m)` with `0 < j < m` are simple on the
path and double on the cycle, while `1` and `-1` are simple on both. -/
theorem charpoly_transitionMatrix_cycleStep_eq_pathStep_mul (m : ℕ) [NeZero m] :
    (cycleStep (2 * m) half).transitionMatrix.charpoly =
      (pathStep m).transitionMatrix.charpoly * ∏ j ∈ Ioo 0 m, (X - C (cos (Real.pi * j / m))) := by
  have hm := NeZero.pos m
  have hm' : (m : ℝ) ≠ 0 := NeZero.ne _
  have hangle (j : ℕ) : 2 * Real.pi * j / (2 * m : ℕ) = Real.pi * j / m := by
    push_cast
    field_simp
  rw [charpoly_transitionMatrix_cycleStep_of_eq_inv_two (by rw [coe_half, one_div]),
    charpoly_transitionMatrix_pathStep]
  simp only [hangle]
  rw [← prod_range_mul_prod_Ico _ (show m + 1 ≤ 2 * m by omega)]
  congr 1
  -- The reflection `j ↦ 2m - j` exchanges the two arcs between `0` and `m`.
  refine prod_nbij' (fun j ↦ 2 * m - j) (fun j ↦ 2 * m - j) ?_ ?_ ?_ ?_ fun j hj ↦ ?_
  any_goals
    intro j hj
    simp only [mem_Ico, mem_Ioo] at hj ⊢
    omega
  have hj' : j ≤ 2 * m := (mem_Ico.1 hj).2.le
  have h : Real.pi * (2 * m - j : ℕ) / m = 2 * Real.pi - Real.pi * j / m := by
    push_cast [hj']
    field_simp
  rw [h, Real.cos_two_pi_sub]

/-! ### Kemeny's constant -/

/-- **Kemeny's constant of the walk on the path.** For the walk on `{0, …, m}` with reflection at
both ends, `m ≥ 1`, and any probability measure `π`, the trace of the fundamental matrix is
`(2m² + 1) / 6`. -/
theorem trace_fundamentalMatrix_pathStep {m : ℕ} [NeZero m] (π : Measure (Fin (m + 1)))
    [IsProbabilityMeasure π] :
    ((pathStep m).fundamentalMatrix π).trace = (2 * (m : ℝ) ^ 2 + 1) / 6 := by
  have hm := NeZero.pos m
  have hm' : (m : ℝ) ≠ 0 := NeZero.ne _
  set q : ℝ[X] := ∏ j ∈ Ioo 0 m, (X - C (cos (Real.pi * j / m)))
  have hq₀ : q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  -- Besides the roots of `q`, the path has the simple eigenvalues `1` and `-1`.
  have hpath : (pathStep m).transitionMatrix.charpoly = (X - C 1) * ((X - C (-1)) * q) := by
    rw [charpoly_transitionMatrix_pathStep, prod_range_succ, ← Nat.Ico_zero_eq_range,
      ← insert_left_Ioo hm, prod_insert (by simp), mul_assoc, mul_comm q]
    simp [hm']
  have hpath' : (pathStep m).transitionMatrix.charpoly.aroots ℂ = 1 ::ₘ -1 ::ₘ q.aroots ℂ := by
    have h₁ := ((monic_X_sub_C (-1 : ℝ)).mul hq₀)
    rw [hpath, aroots_mul ((monic_X_sub_C _).mul h₁).ne_zero, aroots_mul h₁.ne_zero,
      aroots_X_sub_C, aroots_X_sub_C]
    simp [Multiset.singleton_add, Multiset.cons_swap]
  have hcycle : (cycleStep (2 * m) half).transitionMatrix.charpoly.aroots ℂ =
      (pathStep m).transitionMatrix.charpoly.aroots ℂ + q.aroots ℂ := by
    rw [charpoly_transitionMatrix_cycleStep_eq_pathStep_mul,
      aroots_mul ((Matrix.charpoly_monic _).mul hq₀).ne_zero]
  -- So the constant `K` of the path and the constant `K'` of the cycle satisfy
  -- `K = 1/2 + s` and `K' - K = s`, with `s` the sum of `1 / (1 - λ)` over the roots of `q`.
  have h₁ := Kernel.trace_fundamentalMatrix_eq_sum_roots (κ := pathStep m) (π := π)
  have h₂ := (isLumping_cycleStep_pathStep m).trace_fundamentalMatrix_sub_eq_sum_roots
    (π := uniformOn Set.univ) (π' := π) (cycleFold_surjective m)
  rw [hpath', Multiset.erase_cons_head, Multiset.map_cons, Multiset.sum_cons] at h₁
  rw [hcycle, add_tsub_cancel_left, trace_fundamentalMatrix_cycleStep coe_half] at h₂
  have h : ((pathStep m).fundamentalMatrix π).trace =
      (((2 * m : ℕ) : ℝ) ^ 2 - 1) / 6 - ((pathStep m).fundamentalMatrix π).trace + 1 / 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_sub, h₂, h₁]
    push_cast
    ring
  push_cast at h
  linarith

end TauCeti.Probability
