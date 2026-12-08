/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Dynamics.OrderedSimplex.CoreCusp

/-!
# Single-move derivative bounds for the ordered simplex

We measure derivatives in the operator norm induced by the ℓ¹ norm on chart coordinates.
The accelerated branches satisfy a bound in terms of their denominator, and the last move
has an explicit norm formula and is nonexpansive at the level of derivatives. In particular,
the unaccelerated branches have the bounds used in short compositions of moves.

The column computations follow Gamburd, Magee and Ronan, *An asymptotic formula for integer
points on Markoff–Hurwitz varieties*, Ann. of Math. 190 (2019), §5.2, (5.1)–(5.2).
-/

public section

open ContinuousLinearMap

namespace TauCeti

variable {d : ℕ}

/-- The ordered simplex chart with its ℓ¹ coordinates identified with the usual function space. -/
noncomputable def orderedSimplexL1Equiv (d : ℕ) : lp (fun _ : Fin d => ℝ) 1 ≃L[ℝ] Fin d → ℝ :=
  (lpPiLpₗᵢ (fun _ : Fin d => ℝ) ℝ).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ))

@[simp]
theorem orderedSimplexL1Equiv_apply (x : lp (fun _ : Fin d => ℝ) 1) (i : Fin d) :
    orderedSimplexL1Equiv d x i = x i := (rfl)

@[simp]
theorem orderedSimplexL1Equiv_symm_apply (x : Fin d → ℝ) (i : Fin d) :
    ((orderedSimplexL1Equiv d).symm x) i = x i := (rfl)

/-- Applying a chart operator to the ℓ¹ unit vector at a coordinate gives the absolute sum of
the corresponding column when measured in the ℓ¹ norm. -/
theorem norm_conj_orderedSimplexL1Equiv_apply_single (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (k : Fin d) :
    ‖(orderedSimplexL1Equiv d).symm.conjContinuousAlgEquiv T (lp.single 1 k 1)‖ =
      ∑ i, |T (Pi.single k 1) i| := by
  have he : orderedSimplexL1Equiv d (lp.single 1 k 1) = Pi.single k 1 := by
    ext i
    simp
  rw [← (lp.hasSum_norm_one _).tsum_eq, tsum_fintype]
  simp [he, Real.norm_eq_abs]

private theorem simplexPointCoordFDeriv_last_single (k : Fin d) :
    simplexPointCoordFDeriv (Fin.last d) (Pi.single k 1) = -1 := by
  simp

private theorem sum_abs_simplexPointCoordFDeriv_succAbove_single (j k : Fin d) :
    (∑ i, |simplexPointCoordFDeriv (j.castSucc.succAbove i) (Pi.single k 1)|) =
      2 - (Pi.single k 1 : Fin d → ℝ) j := by
  have h := Fin.sum_univ_succAbove
    (fun i => |simplexPointCoordFDeriv i (Pi.single k 1)|) j.castSucc
  rw [Fin.sum_univ_castSucc] at h
  simp only [simplexPointCoordFDeriv_castSucc, proj_apply,
    simplexPointCoordFDeriv_last_single, abs_neg, abs_one] at h
  have hs : (∑ i : Fin d, |(Pi.single k 1 : Fin d → ℝ) i|) = 1 := by
    rw [Fintype.sum_eq_single k]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi]
  have hp : 0 ≤ (Pi.single k 1 : Fin d → ℝ) := Pi.single_nonneg.mpr zero_le_one
  rw [hs, abs_of_nonneg (hp j)] at h
  linarith

private theorem norm_l1_fderiv_branchMap_column_le (a : ℕ × Fin d) {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ simplexPoint x i) (k : Fin d) :
    ‖(orderedSimplexL1Equiv d).symm.conjContinuousAlgEquiv (fderiv ℝ (branchMap a) x)
        (lp.single 1 k 1)‖ ≤ 2 / branchDenom a x := by
  have hxj : x a.2 ≤ 1 := calc
    x a.2 = simplexPoint x a.2.castSucc := (simplexPoint_castSucc x a.2).symm
    _ ≤ ∑ i, simplexPoint x i := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ _)
    _ = 1 := sum_simplexPoint x
  have hq := branchDenom_pos a hxj
  have hp : 0 ≤ (Pi.single k 1 : Fin d → ℝ) := Pi.single_nonneg.mpr zero_le_one
  rw [norm_conj_orderedSimplexL1Equiv_apply_single, (hasFDerivAt_branchMap a hq.ne').fderiv]
  simp only [pi_apply, branchMapCoordFDeriv_def, smul_apply, add_apply, proj_apply,
    smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hq]
  have hrow (i : Fin d) :
      0 ≤ ((a.1 : ℝ) + 1) * branchMap a x i * (Pi.single k 1 : Fin d → ℝ) a.2 := by
    have hi : 0 ≤ branchMap a x i := by
      rw [branchMap_apply]
      exact div_nonneg (hx _) hq.le
    exact mul_nonneg (mul_nonneg (by positivity) hi) (hp a.2)
  calc
    _ ≤ ∑ i, (|simplexPointCoordFDeriv (a.2.castSucc.succAbove i) (Pi.single k 1)| +
        ((a.1 : ℝ) + 1) * branchMap a x i * (Pi.single k 1 : Fin d → ℝ) a.2) / branchDenom a x := by
      gcongr with i _
      exact (abs_add_le ..).trans_eq (by rw [abs_of_nonneg (hrow i)])
    _ = (2 - (Pi.single k 1 : Fin d → ℝ) a.2 +
        ((a.1 : ℝ) + 1) * ((1 - x a.2) / branchDenom a x) * (Pi.single k 1 : Fin d → ℝ) a.2) /
        branchDenom a x := by
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_abs_simplexPointCoordFDeriv_succAbove_single, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_branchMap]
    _ ≤ _ := by
      rw [div_le_div_iff_of_pos_right hq]
      have hfrac : ((a.1 : ℝ) + 1) * ((1 - x a.2) / branchDenom a x) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hq, one_mul, branchDenom_def]
        linarith
      linarith [mul_le_mul_of_nonneg_right hfrac (hp a.2)]

/-- An accelerated branch has ℓ¹ derivative norm at most twice the reciprocal of its denominator
where the full simplex coordinates are nonnegative. -/
theorem norm_l1_fderiv_branchMap_le (a : ℕ × Fin d) {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ simplexPoint x i) :
    ‖(orderedSimplexL1Equiv d).symm.conjContinuousAlgEquiv (fderiv ℝ (branchMap a) x)‖ ≤
      2 / branchDenom a x := by
  have hcol := norm_l1_fderiv_branchMap_column_le a hx
  exact ContinuousLinearMap.opNorm_lpOne_le _ ((norm_nonneg _).trans (hcol a.2)) hcol

/-- A uniform ℓ¹ derivative bound for accelerated branches when the deleted coordinate is at most
one half. This applies on the whole ordered simplex, including the core. -/
theorem norm_l1_fderiv_branchMap_le_four_thirds (a : ℕ × Fin d) {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ simplexPoint x i) (hj : x a.2 ≤ 1 / 2) :
    ‖(orderedSimplexL1Equiv d).symm.conjContinuousAlgEquiv (fderiv ℝ (branchMap a) x)‖ ≤ 4 / 3 := by
  refine (norm_l1_fderiv_branchMap_le a hx).trans ?_
  have hq : 3 / 2 ≤ branchDenom a x := by
    linarith [add_three_div_two_le_branchDenom a hj, (a.1.cast_nonneg : (0 : ℝ) ≤ a.1)]
  rw [div_le_div_iff₀ (by linarith : 0 < branchDenom a x) (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Unaccelerated branches that delete a chart coordinate have ℓ¹ derivative norm at most
six fifths on the cusp. -/
theorem norm_l1_fderiv_branchMap_zero_le_six_fifths (j : Fin (d + 1)) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ simplexCusp d) :
    ‖(orderedSimplexL1Equiv (d + 1)).symm.conjContinuousAlgEquiv
        (fderiv ℝ (branchMap (0, j)) x)‖ ≤ 6 / 5 := by
  have hs := (mem_simplexCusp_iff.mp hx).1
  have hn := (mem_orderedSimplex_iff_simplexPoint.mp hs).1
  have hj := (mem_orderedSimplex_iff.mp hs).2.1 (Fin.le_last j)
  have hq : 5 / 3 ≤ branchDenom (0, j) x := by
    simp only [branchDenom_def, Nat.cast_zero, zero_add, one_mul]
    linarith [le_one_div_three_of_mem_simplexCusp hx]
  refine (norm_l1_fderiv_branchMap_le (0, j) hn).trans ?_
  rw [div_le_div_iff₀ (by linarith : 0 < branchDenom (0, j) x) (by norm_num : (0 : ℝ) < 5)]
  linarith

private theorem norm_l1_fderiv_lastMoveMap_column {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (k : Fin d) :
    ‖(orderedSimplexL1Equiv d).symm.conjContinuousAlgEquiv (fderiv ℝ lastMoveMap x)
        (lp.single 1 k 1)‖ =
      (1 + 2 * (∑ i, x i) - 2 * x k) / (1 + ∑ i, x i) ^ 2 := by
  have hb : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hq : 0 < 1 + ∑ i, x i := by positivity
  have hk : x k ≤ ∑ i, x i := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ k)
  have hden : 2 - simplexPoint x (Fin.last d) = 1 + ∑ m, x m := by
    rw [simplexPoint_last]
    ring
  have h := hasFDerivAt_unaccelBranchMap (Fin.last d) (x := x) (hden.symm ▸ hq.ne')
  have he : unaccelBranchMap (Fin.last d) = (lastMoveMap : (Fin d → ℝ) → _) :=
    funext unaccelBranchMap_last
  rw [he] at h
  have hentry (i : Fin d) :
      fderiv ℝ lastMoveMap x (Pi.single k 1) i =
        ((Pi.single k 1 : Fin d → ℝ) i * (1 + ∑ m, x m) - x i) / (1 + ∑ m, x m) ^ 2 := by
    rw [h.fderiv]
    simp only [pi_apply, unaccelBranchMapCoordFDeriv_def, Fin.succAbove_last, smul_apply,
      add_apply, smul_eq_mul, simplexPointCoordFDeriv_castSucc, proj_apply,
      simplexPointCoordFDeriv_last_single, unaccelBranchMap_last, lastMoveMap_apply, hden]
    field_simp; ring
  rw [norm_conj_orderedSimplexL1Equiv_apply_single]
  simp_rw [hentry, abs_div, abs_of_nonneg (sq_nonneg (1 + ∑ i, x i))]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Pi.single_eq_same, one_mul,
    abs_of_nonneg (by linarith : 0 ≤ 1 + (∑ m, x m) - x k)]
  have hsum : ∑ i ∈ Finset.univ.erase k,
      |(Pi.single k 1 : Fin d → ℝ) i * (1 + ∑ m, x m) - x i| = ∑ i ∈ Finset.univ.erase k, x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), abs_of_nonneg (hx i)]
  rw [hsum]
  linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)]

/-- On nonnegative coordinates whose minimum is at the first coordinate, the ℓ¹ operator norm
of the last-move derivative is the absolute sum of its first column. -/
theorem norm_l1_fderiv_lastMoveMap_eq {x : Fin (d + 1) → ℝ}
    (hx : 0 ≤ x 0) (hmin : ∀ i, x 0 ≤ x i) :
    ‖(orderedSimplexL1Equiv (d + 1)).symm.conjContinuousAlgEquiv (fderiv ℝ lastMoveMap x)‖ =
      (1 + 2 * (∑ i, x i) - 2 * x 0) / (1 + ∑ i, x i) ^ 2 := by
  have hn i := hx.trans (hmin i)
  rw [← norm_l1_fderiv_lastMoveMap_column hn 0]
  refine le_antisymm (ContinuousLinearMap.opNorm_lpOne_le _ (norm_nonneg _) ?_)
    (ContinuousLinearMap.norm_apply_lp_single_le _ _)
  intro k
  rw [norm_l1_fderiv_lastMoveMap_column hn k, norm_l1_fderiv_lastMoveMap_column hn 0]
  exact div_le_div_of_nonneg_right (by linarith [hmin k]) (sq_nonneg _)

/-- The ℓ¹ norm of the last-move derivative is at most one on the nonnegative orthant. -/
theorem norm_l1_fderiv_lastMoveMap_le_one {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ‖(orderedSimplexL1Equiv d).symm.conjContinuousAlgEquiv (fderiv ℝ lastMoveMap x)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_lpOne_le _ zero_le_one fun k => ?_
  have hb : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  rw [norm_l1_fderiv_lastMoveMap_column hx k, div_le_iff₀ (by positivity)]
  nlinarith [hx k, sq_nonneg (∑ i, x i)]

end TauCeti
