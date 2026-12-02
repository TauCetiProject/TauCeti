/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.Expansive.Toral
import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.Analysis.Normed.Group.AddCircle.Basic

/-!
# Worked examples: `!![2, 0; 0, 2]` and the cat map `!![2, 1; 1, 1]`

The toral endomorphism of `!![2, 0; 0, 2]` has both eigenvalues `2`, so it is positively expansive
(`TauCeti.exists_isPositivelyExpansive_toralEndomorphism`), although it is not injective: it sends
`([1/2], 0)` and `0` to `0`. Positive expansiveness does not need injectivity.

The cat map `TauCeti.catMap = !![2, 1; 1, 1]` has determinant `1` and eigenvalues `(3 ± √5)/2`,
none of modulus `1` (`TauCeti.norm_ne_one_of_mem_aroots_catMap`), so its toral automorphism is
expansive (`TauCeti.exists_isExpansive_toralAutomorphism`). It is not positively expansive: points
`t (1, λ - 2)` of the contracting eigenline, `λ = (3 - √5)/2`, are multiplied by `λⁿ` and stay near
`0` under all forward iterates.
-/

public section

open Matrix Polynomial

namespace TauCeti.ToralExpansiveExamples

/-- Every complex root of the characteristic polynomial of `!![2, 0; 0, 2]` is `2`. -/
theorem eq_two_of_mem_aroots {z : ℂ}
    (hz : z ∈ ((!![(2 : ℤ), 0; 0, 2]).map ((↑) : ℤ → ℝ)).charpoly.aroots ℂ) : z = 2 := by
  have hA : (!![(2 : ℤ), 0; 0, 2]).map ((↑) : ℤ → ℝ) = diagonal ![2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, charpoly_diagonal, mem_aroots] at hz
  simpa [Fin.prod_univ_two, sub_eq_zero] using hz.2

/-- **Check.** The toral endomorphism of `!![2, 0; 0, 2]` is positively expansive. -/
example : ∃ δ > 0, IsPositivelyExpansive (toralEndomorphism !![(2 : ℤ), 0; 0, 2]) δ :=
  exists_isPositivelyExpansive_toralEndomorphism _ fun z hz ↦ by
    rw [eq_two_of_mem_aroots hz]
    norm_num

/-- **Check.** The toral endomorphism of `!![2, 0; 0, 2]` is not injective: it sends `([1/2], 0)`
and `0` to `0`. -/
example : ¬ Function.Injective (toralEndomorphism !![(2 : ℤ), 0; 0, 2]) := by
  have hmul : !![(2 : ℤ), 0; 0, 2] = !![1, 0; 0, 2] * !![2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmul, toralEndomorphism_mul, ContinuousAddMonoidHom.coe_comp]
  exact fun h ↦ not_injective_toralEndomorphism_two_zero_zero_one (Function.Injective.of_comp h)

/-- **Check.** The toral automorphism of the cat map `!![2, 1; 1, 1]` is expansive. -/
example : ∃ δ > 0, IsExpansive (toralAutomorphism catMap (det_catMap ▸ isUnit_one)).toEquiv δ :=
  exists_isExpansive_toralAutomorphism _ _ fun _ hz ↦ norm_ne_one_of_mem_aroots_catMap hz

/-- **Check.** The toral endomorphism of the cat map is not positively expansive, with any
constant `δ > 0`: the point `t (1, λ - 2)` of the contracting eigenline, `λ = (3 - √5)/2`, stays
within `δ` of the fixed point `0` under all forward iterates. -/
theorem not_isPositivelyExpansive_toralEndomorphism_catMap {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsPositivelyExpansive (toralEndomorphism catMap) δ := by
  -- The contracting eigenvalue `λ = (3 - √5)/2` is `1 + ψ` for the golden conjugate `ψ`.
  obtain ⟨l, hl0, hl1, hl2⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ l ^ 2 = 3 * l - 1 :=
    ⟨1 + Real.goldenConj, by linarith [Real.neg_one_lt_goldenConj],
      by linarith [Real.goldenConj_neg], by linear_combination Real.goldenConj_sq⟩
  set t : ℝ := min δ 1 / 4
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by simp only [t]; linarith [min_le_right δ 1]
  have htδ : t ≤ δ / 4 := by simp only [t]; linarith [min_le_left δ 1]
  set u : Fin 2 → ℝ := ![t, t * (l - 2)]
  set f := (Matrix.map catMap ((↑) : ℤ → ℝ)).toLin'
  have hfu : f u = l • u := by
    ext i
    fin_cases i <;> simp [f, u, catMap_def, mulVec, dotProduct, Fin.sum_univ_two]
    · ring
    · linear_combination -t * hl2
  have hpow (n : ℕ) : (f ^ n) u = l ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hfu, smul_smul, ← pow_succ]
  have hu : ‖u‖ ≤ 2 * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    · simp [u, abs_of_pos ht0]
      linarith
    · simp [u, abs_of_pos ht0, abs_of_neg (show l - 2 < 0 by linarith)]
      nlinarith
  have hsmall (n : ℕ) : ‖l ^ n • u‖ ≤ 2 * t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hl0 n)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hl0.le hl1.le)).trans hu
  have habs (n : ℕ) (i : Fin 2) : |(l ^ n • u) i| ≤ 1 / 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (by linarith [hsmall n])
  intro hexp
  have hzero := hexp.eq_of_forall_dist_le (x := fun i ↦ (u i : UnitAddCircle)) (y := 0)
    fun n ↦ by
      rw [toralEndomorphism_iterate_coe_pi, iterate_map_zero, dist_zero_right, hpow,
        UnitAddTorus.norm_coe_pi_of_abs_le (habs n)]
      linarith [hsmall n]
  have hnorm := UnitAddTorus.norm_coe_pi_of_abs_le (t := u) fun i ↦ by simpa using habs 0 i
  rw [hzero, norm_zero] at hnorm
  have : ‖u 0‖ ≤ 0 := (norm_le_pi_norm u 0).trans hnorm.symm.le
  simp [u, abs_of_pos ht0] at this
  linarith

end TauCeti.ToralExpansiveExamples
