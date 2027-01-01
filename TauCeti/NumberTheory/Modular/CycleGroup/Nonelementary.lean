/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
public import TauCeti.NumberTheory.Modular.CycleGroup

/-!
# Nonelementarity of the cycle groups `Γ(n)`

For an admissible cycle `n` (all digits at least `2`, not all equal to `2`), the cycle group
`Γ(n) = cycleGroup n` contains the translation `T ^ n.sum` and the half-turn about `0`. The
translation is parabolic with fixed point `∞`, while the half-turn is `pslS = z ↦ -1 / z` and
moves `∞` to `0`. Hence `Γ(n)` contains a parabolic element and an element moving its fixed point,
so its limit set is infinite (`Subgroup.infinite_limitSet_of_isParabolic`): `Γ(n)` is
nonelementary.

## Main results

* `TauCeti.ModularGroup.limitSet_cycleGroup_infinite`: the limit set of `Γ(n)` is infinite.
* `TauCeti.ModularGroup.not_finite_limitSet_cycleGroup`: the limit set of `Γ(n)` is not finite;
  in particular `Γ(n)` has infinitely many limit points.
-/

public section

noncomputable section

open scoped MatrixGroups OnePoint Pointwise
open TauCeti.UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup

namespace TauCeti.ModularGroup

variable {n : List ℕ}

/-- The image of `Γ(n)` in `PSL(2, ℝ)` is nonelementary: its limit set is infinite. -/
theorem limitSet_cycleGroup_infinite (h : AdmissibleCycle n) :
    ((cycleGroup n).map psl2zToPSL2R).limitSet.Infinite := by
  let Γ : Subgroup PSL(2, ℝ) := (cycleGroup n).map psl2zToPSL2R
  let g : PSL(2, ℝ) := psl2zToPSL2R ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ n.sum)
  let hturn : PSL(2, ℝ) := psl2zToPSL2R (halfTurn 0)
  have hsum_pos : 0 < n.sum := lt_of_lt_of_le (by norm_num) h.three_le_sum
  have hsum_ne : (n.sum : ℝ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
  have hg_eq : g = upperRightHom (n.sum : ℝ) := by
    dsimp only [g]
    rw [map_pow, psl2zToPSL2R_T]
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  have hgmem : g ∈ Γ := by
    refine Subgroup.mem_map.mpr
      ⟨(_root_.ModularGroup.T : PSL(2, ℤ)) ^ n.sum, T_pow_sum_mem_cycleGroup n, ?_⟩
    rfl
  have hpar : IsParabolic g := by
    rw [hg_eq]
    exact isParabolic_upperRightHom_iff.mpr hsum_ne
  have hzero_mem : (0 : ℤ) ∈ cycleCenters n := by
    rw [mem_cycleCenters_iff]
    refine ⟨0, ?_, 0, by simp⟩
    cases n with
    | nil => exact (h.ne_nil rfl).elim
    | cons _ _ => simp
  have hh_mem : hturn ∈ Γ := by
    refine Subgroup.mem_map.mpr
      ⟨halfTurn 0, halfTurn_mem_cycleGroup_of_mem_cycleCenters hzero_mem, ?_⟩
    rfl
  have hturn_eq : hturn = pslS := by
    dsimp only [hturn]
    rw [halfTurn_zero, pslS_def]
  have hh_move : hturn • parabolicFixedPoint g ≠ parabolicFixedPoint g := by
    rw [hg_eq, parabolicFixedPoint_upperRightHom, hturn_eq, pslS_smul_infty]
    simp
  exact Subgroup.infinite_limitSet_of_isParabolic Γ hgmem hpar hh_mem hh_move

/-- The limit set of `Γ(n)` is not finite (it is empty or infinite). -/
theorem not_finite_limitSet_cycleGroup (h : AdmissibleCycle n) :
    ¬ ((cycleGroup n).map psl2zToPSL2R).limitSet.Finite := by
  intro hfin
  exact (limitSet_cycleGroup_infinite h).not_finite hfin

end TauCeti.ModularGroup

end

end
