/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
import TauCeti.Analysis.Matrix.Trace.Convex
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Matrix.Trace.Superadditive

/-!
# Clarkson's inequalities for the Schatten classes of matrices

For `x, y : CStarMatrix n n ℂ` and the Schatten `p`-gauge `‖x‖ₚ = tr(|x|ᵖ) ^ (1 / p)`
(`TauCeti.matrixLpGauge`, with the unnormalized trace), Clarkson's inequalities compare
`‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ` with `‖x‖ₚᵖ + ‖y‖ₚᵖ`:

* for `2 ≤ p`, `2 (‖x‖ₚᵖ + ‖y‖ₚᵖ) ≤ ‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ ≤ 2 ^ (p - 1) (‖x‖ₚᵖ + ‖y‖ₚᵖ)`;
* for `p ≤ 2`, `2 ^ (p - 1) (‖x‖ₚᵖ + ‖y‖ₚᵖ) ≤ ‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ ≤ 2 (‖x‖ₚᵖ + ‖y‖ₚᵖ)`.

At `p = 2` all four are the parallelogram identity. Each constant is attained: `2 ^ (p - 1)` at
`y = x`, and `2` at orthogonal rank-one projections such as `x = e₁₁`, `y = e₂₂`. The upper bound
for `2 ≤ p` is the one from which uniform convexity of the Schatten classes for `2 ≤ p` is
derived. The bounds for `p ≤ 2` hold for every `0 < p`, where `‖·‖ₚ` is only a quasi-norm, and at
`p = 0` through the convention `matrixLpGauge 0 x = 1`.

## Proof

The upper bound for `2 ≤ p` and the lower bound for `p ≤ 2` are proved through the trace form
`‖x‖ₚᵖ = Re tr (x⋆x) ^ (p / 2)` of the gauge (`TauCeti.matrixLpGauge_rpow_eq_re_trace_cfc`).
Write `r = p / 2`. The parallelogram identity `(x + y)⋆(x + y) + (x - y)⋆(x - y) = 2 (x⋆x + y⋆y)`
writes the sum of the two positive matrices on the left as the midpoint of `(2x)⋆(2x)` and
`(2y)⋆(2y)`. McCarthy's inequality compares the sum of `Re tr aʳ` over the two positive matrices
with `Re tr` of the `r`-th power of their sum (superadditivity for `1 ≤ r`,
`Matrix.PosSemidef.re_trace_cfc_add_re_trace_cfc_le_re_trace_cfc_add`; subadditivity for `r ≤ 1`),
and convexity (resp. concavity) of the trace function `a ↦ Re tr aʳ`
(`Matrix.IsHermitian.re_trace_cfc_smul_add_smul_le`) compares the midpoint with the average of
`‖2x‖ₚᵖ = 2ᵖ ‖x‖ₚᵖ` and `‖2y‖ₚᵖ`. The two remaining bounds follow by substituting `x + y` and
`x - y` for `x` and `y`.

## Main statements

* `TauCeti.matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_rpow_mul` and
  `TauCeti.two_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow`: Clarkson's inequalities
  for `2 ≤ p`.
* `TauCeti.two_rpow_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow` and
  `TauCeti.matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_mul`: Clarkson's inequalities
  for `p ≤ 2`.

## References

* J. A. Clarkson, *Uniformly convex spaces*, Trans. Amer. Math. Soc. **40** (1936), 396–414.
* C. A. McCarthy, *cₚ*, Israel J. Math. **5** (1967), 249–271 (Clarkson's inequalities for the
  Schatten classes, and the trace-power inequalities used here).
-/

public section

noncomputable section

open scoped NNReal ComplexOrder MatrixOrder

namespace TauCeti

variable {n : Type*} [Fintype n]

/-! ### Auxiliary identities -/

/-- The parallelogram identity for `x⋆x`, read as ordinary matrices: the sum of
`(x + y)⋆(x + y)` and `(x - y)⋆(x - y)` is the midpoint of `(x + x)⋆(x + x)` and
`(y + y)⋆(y + y)`. -/
private theorem ofMatrix_symm_parallelogram (x y : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (star (x + y) * (x + y)) +
        CStarMatrix.ofMatrix.symm (star (x - y) * (x - y)) =
      (1 / 2 : ℝ) • CStarMatrix.ofMatrix.symm (star (x + x) * (x + x)) +
        (1 / 2 : ℝ) • CStarMatrix.ofMatrix.symm (star (y + y) * (y + y)) := by
  rw [← CStarMatrix.ofMatrix_symm_add, ← CStarMatrix.ofMatrix_symm_smul,
    ← CStarMatrix.ofMatrix_symm_smul, ← CStarMatrix.ofMatrix_symm_add]
  congr 1
  simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub]
  module

/-- Doubling multiplies `‖x‖ₚᵖ` by `2 ^ p`. -/
private theorem matrixLpGauge_add_self_rpow {p : ℝ≥0} (hp : 0 < p) (x : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + x) ^ (p : ℝ) = 2 ^ (p : ℝ) * matrixLpGauge p x ^ (p : ℝ) := by
  rw [← two_smul ℂ x, matrixLpGauge_smul hp, Complex.norm_ofNat,
    Real.mul_rpow zero_le_two (matrixLpGauge_nonneg p x)]

/-- Substituting `x + y` and `x - y` for `x` and `y` turns `‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ` into
`2 ^ (p - 1) (2 (‖x‖ₚᵖ + ‖y‖ₚᵖ))`, which exchanges the constants `2` and `2 ^ (p - 1)` in
Clarkson's inequalities. -/
private theorem matrixLpGauge_add_add_sub_rpow_add_matrixLpGauge_add_sub_sub_rpow {p : ℝ≥0}
    (hp : 0 < p) (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y + (x - y)) ^ (p : ℝ) + matrixLpGauge p (x + y - (x - y)) ^ (p : ℝ) =
      2 ^ ((p : ℝ) - 1) * (2 * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ))) := by
  rw [show x + y + (x - y) = x + x by abel, show x + y - (x - y) = y + y by abel,
    matrixLpGauge_add_self_rpow hp, matrixLpGauge_add_self_rpow hp,
    Real.rpow_sub_one two_ne_zero]
  ring

/-- `x⋆x`, read as an ordinary matrix, is positive semidefinite. -/
private theorem posSemidef_ofMatrix_symm_star_mul_self (z : CStarMatrix n n ℂ) :
    (CStarMatrix.ofMatrix.symm (star z * z)).PosSemidef :=
  CStarMatrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg z)

/-- The spectrum of `x⋆x`, read as an ordinary matrix, is nonnegative. -/
private theorem spectrum_ofMatrix_symm_star_mul_self_subset_Ici [DecidableEq n]
    (z : CStarMatrix n n ℂ) :
    spectrum ℝ (CStarMatrix.ofMatrix.symm (star z * z)) ⊆ Set.Ici 0 :=
  fun _ ht ↦ spectrum_nonneg_of_nonneg (posSemidef_ofMatrix_symm_star_mul_self z).nonneg ht

/-- The common core of Clarkson's inequalities for `2 ≤ p`: McCarthy's superadditivity and the
convexity of `a ↦ Re tr aʳ` for `r = p / 2 ≥ 1`. -/
private theorem matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le {p : ℝ≥0} (hp : 2 ≤ p)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) ≤
      (matrixLpGauge p (x + x) ^ (p : ℝ) + matrixLpGauge p (y + y) ^ (p : ℝ)) / 2 := by
  classical
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hr : 1 ≤ (p : ℝ) / 2 := by
    rw [le_div_iff₀ zero_lt_two, one_mul]
    exact_mod_cast hp
  have hφ := convexOn_rpow hr
  have hP := posSemidef_ofMatrix_symm_star_mul_self (n := n)
  have hS := spectrum_ofMatrix_symm_star_mul_self_subset_Ici (n := n)
  have hM := (hP (x + y)).re_trace_cfc_add_re_trace_cfc_le_re_trace_cfc_add (hP (x - y)) hφ
    (Real.zero_rpow (by positivity)).le
  have hJ := (hP (x + x)).isHermitian.re_trace_cfc_smul_add_smul_le (hP (y + y)).isHermitian hφ
    (hS _) (hS _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [ofMatrix_symm_parallelogram] at hM
  simp only [RCLike.re_to_complex] at hM hJ
  simp only [matrixLpGauge_rpow_eq_re_trace_cfc hp0]
  linarith

/-- The common core of Clarkson's inequalities for `p ≤ 2`: McCarthy's subadditivity and the
concavity of `a ↦ Re tr aʳ` for `r = p / 2 ≤ 1`. -/
private theorem le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow {p : ℝ≥0} (hp0 : 0 < p)
    (hp : p ≤ 2) (x y : CStarMatrix n n ℂ) :
    (matrixLpGauge p (x + x) ^ (p : ℝ) + matrixLpGauge p (y + y) ^ (p : ℝ)) / 2 ≤
      matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) := by
  classical
  have hr0 : 0 < (p : ℝ) / 2 := by positivity
  have hr : (p : ℝ) / 2 ≤ 1 := by
    rw [div_le_iff₀ zero_lt_two, one_mul]
    exact_mod_cast hp
  have hφ := Real.concaveOn_rpow hr0.le hr
  have hP := posSemidef_ofMatrix_symm_star_mul_self (n := n)
  have hS := spectrum_ofMatrix_symm_star_mul_self_subset_Ici (n := n)
  have hM := (hP (x + y)).re_trace_cfc_add_le_re_trace_cfc_add_re_trace_cfc (hP (x - y)) hφ
    (Real.zero_rpow hr0.ne').ge
  have hJ := (hP (x + x)).isHermitian.le_re_trace_cfc_smul_add_smul (hP (y + y)).isHermitian hφ
    (hS _) (hS _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [ofMatrix_symm_parallelogram] at hM
  simp only [RCLike.re_to_complex] at hM hJ
  simp only [matrixLpGauge_rpow_eq_re_trace_cfc hp0]
  linarith

/-! ### Clarkson's inequalities -/

/-- **Clarkson's inequality** for the Schatten classes, `2 ≤ p`:
`‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ ≤ 2 ^ (p - 1) (‖x‖ₚᵖ + ‖y‖ₚᵖ)`. -/
theorem matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_rpow_mul {p : ℝ≥0} (hp : 2 ≤ p)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) ≤
      2 ^ ((p : ℝ) - 1) * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  refine (matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le hp x y).trans_eq ?_
  rw [matrixLpGauge_add_self_rpow hp0, matrixLpGauge_add_self_rpow hp0,
    Real.rpow_sub_one two_ne_zero]
  ring

/-- **Clarkson's inequality** for the Schatten classes, `2 ≤ p`, lower bound:
`2 (‖x‖ₚᵖ + ‖y‖ₚᵖ) ≤ ‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ`. -/
theorem two_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow {p : ℝ≥0} (hp : 2 ≤ p)
    (x y : CStarMatrix n n ℂ) :
    2 * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) ≤
      matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  -- Apply the upper bound to `x + y` and `x - y`, whose sum and difference are `x + x`, `y + y`.
  have h := matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_rpow_mul hp (x + y) (x - y)
  rw [matrixLpGauge_add_add_sub_rpow_add_matrixLpGauge_add_sub_sub_rpow hp0] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- **Clarkson's inequality** for the Schatten classes, `p ≤ 2`:
`2 ^ (p - 1) (‖x‖ₚᵖ + ‖y‖ₚᵖ) ≤ ‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ`. For `p < 1` the gauge `‖·‖ₚ` is only a
quasi-norm; at `p = 0` the inequality reads `1 ≤ 2` through the convention
`matrixLpGauge 0 x = 1`. -/
theorem two_rpow_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow {p : ℝ≥0} (hp : p ≤ 2)
    (x y : CStarMatrix n n ℂ) :
    2 ^ ((p : ℝ) - 1) * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) ≤
      matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) := by
  rcases eq_zero_or_pos p with rfl | hp0
  · norm_num
  refine le_of_eq_of_le ?_ (le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow hp0 hp x y)
  rw [matrixLpGauge_add_self_rpow hp0, matrixLpGauge_add_self_rpow hp0,
    Real.rpow_sub_one two_ne_zero]
  ring

/-- **Clarkson's inequality** for the Schatten classes, `p ≤ 2`, upper bound:
`‖x + y‖ₚᵖ + ‖x - y‖ₚᵖ ≤ 2 (‖x‖ₚᵖ + ‖y‖ₚᵖ)`. At `p = 0` it reads `2 ≤ 4` through the convention
`matrixLpGauge 0 x = 1`. -/
theorem matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_mul {p : ℝ≥0} (hp : p ≤ 2)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) ≤
      2 * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) := by
  rcases eq_zero_or_pos p with rfl | hp0
  · norm_num
  -- Apply the lower bound to `x + y` and `x - y`, whose sum and difference are `x + x`, `y + y`.
  have h := two_rpow_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow hp (x + y) (x - y)
  rw [matrixLpGauge_add_add_sub_rpow_add_matrixLpGauge_add_sub_sub_rpow hp0] at h
  exact le_of_mul_le_mul_left h (by positivity)

end TauCeti
