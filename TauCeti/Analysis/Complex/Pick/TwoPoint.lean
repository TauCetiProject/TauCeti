/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.Analysis.Complex.Pick.Interpolation
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# The Pick matrix at two points

At two points `z 0`, `z 1` of the open unit disc, the Pick matrix compares two pseudo-hyperbolic
distances: it is positive semidefinite exactly when the values `w 0`, `w 1` lie in the closed unit
disc and are at most as far apart as the points. With Pick's theorem
(`TauCeti.exists_isSchurFunction_interpolating_iff`) this is the Schwarz–Pick lemma together with
its converse: a contraction of two points extends to a Schur function.

## Main statements

* `TauCeti.posSemidef_pickMatrix_fin_two_iff`, `TauCeti.posDef_pickMatrix_fin_two_iff`: positive
  semidefiniteness and positive definiteness of a Pick matrix at two points of the open unit disc,
  in terms of the pseudo-hyperbolic distance.
* `TauCeti.posSemidef_pickMatrix_conj_fin_two`: every Pick matrix of the complex conjugation at two
  points off the unit circle is positive semidefinite.
-/

public section

open Matrix ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

/-- The determinant of the Pick matrix at two points is a nonnegative multiple of the difference of
the squared pseudo-hyperbolic distances of the points and of the values. -/
private lemma re_mul_re_sub_norm_sq_pickMatrix {z w : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    RCLike.re (pickMatrix z w 0 0) * RCLike.re (pickMatrix z w 1 1) -
        ‖pickMatrix z w 0 1‖ ^ 2 =
      ‖1 - conj (w 1) * w 0‖ ^ 2 / ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2)) *
        (pseudoHyperbolicExpr (z 0) (z 1) ^ 2 - pseudoHyperbolicExpr (w 0) (w 1) ^ 2) := by
  have hp (i : Fin 2) := one_sub_sq_norm_pos_of_norm_lt_one (hz i)
  have hp₀ := (hp 0).ne'
  have hp₁ := (hp 1).ne'
  have hD := norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hz 0).le (hz 1)
  have hz' := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z 0) (z 1)
  have hw' := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w 0) (w 1)
  rw [pickMatrix_apply_self, pickMatrix_apply_self, pickMatrix_apply, RCLike.re_to_complex,
    RCLike.re_to_complex, Complex.ofReal_re, Complex.ofReal_re, norm_div, mul_comm (w 0),
    mul_comm (z 0), pseudoHyperbolicExpr_eq_norm_div_norm, pseudoHyperbolicExpr_eq_norm_div_norm]
  rcases (norm_nonneg (1 - conj (w 1) * w 0)).eq_or_lt with hE | hE
  · -- Here `conj (w 1) * w 0 = 1`, so `(1 - ‖w 0‖ ^ 2) * (1 - ‖w 1‖ ^ 2) = 0`.
    have hq (i : Fin 2) : 0 ≤ 1 - ‖w i‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hw i))
    have h0 : (1 - ‖w 0‖ ^ 2) * (1 - ‖w 1‖ ^ 2) = 0 :=
      le_antisymm (by rw [← hw', ← hE]; nlinarith [sq_nonneg ‖w 0 - w 1‖])
        (mul_nonneg (hq 0) (hq 1))
    rw [div_mul_div_comm, h0, ← hE]
    simp
  · field_simp
    linear_combination ‖1 - conj (w 1) * w 0‖ ^ 2 * hz' - ‖1 - conj (z 1) * z 0‖ ^ 2 * hw'

/-- The factor in `re_mul_re_sub_norm_sq_pickMatrix` is positive when `conj (w 1) * w 0 ≠ 1`. -/
private lemma norm_sq_div_pos {z w : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (hw : 1 - conj (w 1) * w 0 ≠ 0) :
    0 < ‖1 - conj (w 1) * w 0‖ ^ 2 / ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2)) :=
  div_pos (pow_pos (norm_pos_iff.mpr hw) 2) (mul_pos (one_sub_sq_norm_pos_of_norm_lt_one (hz 0))
    (one_sub_sq_norm_pos_of_norm_lt_one (hz 1)))

/-- **The Pick matrix at two points.** For points `z 0`, `z 1` of the open unit disc, the Pick
matrix is positive semidefinite if and only if the values `w 0`, `w 1` lie in the closed unit disc
and their pseudo-hyperbolic distance is at most that of the points. -/
theorem posSemidef_pickMatrix_fin_two_iff {z : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : Fin 2 → ℂ) :
    (pickMatrix z w).PosSemidef ↔ (∀ i, ‖w i‖ ≤ 1) ∧
      pseudoHyperbolicExpr (w 0) (w 1) ≤ pseudoHyperbolicExpr (z 0) (z 1) := by
  have hsq := pow_le_pow_iff_left₀ (pseudoHyperbolicExpr_nonneg (w 0) (w 1))
    (pseudoHyperbolicExpr_nonneg (z 0) (z 1)) two_ne_zero
  refine ⟨fun hP ↦ ?_, fun ⟨hw, hρ⟩ ↦ ?_⟩
  · have hw (i : Fin 2) := norm_le_one_of_posSemidef_pickMatrix hP (hz i)
    refine ⟨hw, ?_⟩
    rcases eq_or_ne (1 - conj (w 1) * w 0) 0 with h0 | h0
    · rw [pseudoHyperbolicExpr_def, h0, div_zero, norm_zero]
      exact pseudoHyperbolicExpr_nonneg _ _
    · have hdet := ((isHermitian_pickMatrix z w).posSemidef_fin_two_iff.mp hP).2.2
      rw [← sub_nonneg, re_mul_re_sub_norm_sq_pickMatrix hz hw,
        mul_nonneg_iff_of_pos_left (norm_sq_div_pos hz h0), sub_nonneg] at hdet
      exact hsq.mp hdet
  · have hdiag (i : Fin 2) : 0 ≤ RCLike.re (pickMatrix z w i i) := by
      rw [pickMatrix_apply_self, RCLike.re_to_complex, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hw i)))
        (one_sub_sq_norm_pos_of_norm_lt_one (hz i)).le
    refine (isHermitian_pickMatrix z w).posSemidef_fin_two_iff.mpr ⟨hdiag 0, hdiag 1, ?_⟩
    rw [← sub_nonneg, re_mul_re_sub_norm_sq_pickMatrix hz hw]
    exact mul_nonneg (div_nonneg (sq_nonneg _)
      (mul_pos (one_sub_sq_norm_pos_of_norm_lt_one (hz 0))
        (one_sub_sq_norm_pos_of_norm_lt_one (hz 1))).le) (sub_nonneg.mpr (hsq.mpr hρ))

/-- For points `z 0`, `z 1` of the open unit disc, the Pick matrix is positive definite if and only
if the values `w 0`, `w 1` lie in the open unit disc and their pseudo-hyperbolic distance is less
than that of the points. -/
theorem posDef_pickMatrix_fin_two_iff {z : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : Fin 2 → ℂ) :
    (pickMatrix z w).PosDef ↔ (∀ i, ‖w i‖ < 1) ∧
      pseudoHyperbolicExpr (w 0) (w 1) < pseudoHyperbolicExpr (z 0) (z 1) := by
  have hdiag (i : Fin 2) : 0 < RCLike.re (pickMatrix z w i i) ↔ ‖w i‖ < 1 := by
    rw [pickMatrix_apply_self, RCLike.re_to_complex, Complex.ofReal_re,
      div_pos_iff_of_pos_right (one_sub_sq_norm_pos_of_norm_lt_one (hz i)), sub_pos,
      sq_lt_one_iff₀ (norm_nonneg _)]
  have hdet (hw : ∀ i, ‖w i‖ < 1) :
      ‖pickMatrix z w 0 1‖ ^ 2 < RCLike.re (pickMatrix z w 0 0) * RCLike.re (pickMatrix z w 1 1) ↔
        pseudoHyperbolicExpr (w 0) (w 1) < pseudoHyperbolicExpr (z 0) (z 1) := by
    rw [← sub_pos, re_mul_re_sub_norm_sq_pickMatrix hz fun i ↦ (hw i).le,
      mul_pos_iff_of_pos_left (norm_sq_div_pos hz
        (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw 0).le (hw 1))), sub_pos,
      pow_lt_pow_iff_left₀ (pseudoHyperbolicExpr_nonneg _ _) (pseudoHyperbolicExpr_nonneg _ _)
        two_ne_zero]
  have hH := isHermitian_pickMatrix z w
  refine ⟨fun hP ↦ ?_, fun ⟨hw, hρ⟩ ↦ hH.posDef_fin_two_iff.mpr
    ⟨(hdiag 0).mpr (hw 0), (hdet hw).mpr hρ⟩⟩
  have hw (i : Fin 2) : ‖w i‖ < 1 := (hdiag i).mp (RCLike.pos_iff.mp hP.diag_pos).1
  exact ⟨hw, (hdet hw).mp (hH.posDef_fin_two_iff.mp hP).2⟩

/-- At two points off the unit circle, in particular at two points of the open unit disc, the Pick
matrix of the complex conjugation is positive semidefinite, although the conjugation is not
holomorphic. -/
theorem posSemidef_pickMatrix_conj_fin_two {z : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ ≠ 1) :
    (pickMatrix z (conj ∘ z)).PosSemidef := by
  have hdiag (i : Fin 2) : pickMatrix z (conj ∘ z) i i = 1 := by
    have hi : 1 - ‖z i‖ ^ 2 ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      exact hz i
    rw [pickMatrix_apply_self, Function.comp_apply, Complex.norm_conj, div_self hi,
      Complex.ofReal_one]
  have hoff : ‖pickMatrix z (conj ∘ z) 0 1‖ ≤ 1 := by
    have h : 1 - conj (z 0) * conj (conj (z 1)) = conj (1 - z 0 * conj (z 1)) := by simp
    rw [pickMatrix_apply, Function.comp_apply, Function.comp_apply, h, norm_div, Complex.norm_conj]
    exact div_self_le_one _
  rw [(isHermitian_pickMatrix _ _).posSemidef_fin_two_iff, hdiag, hdiag]
  simpa only [RCLike.one_re, mul_one, zero_le_one, true_and] using
    pow_le_one₀ (norm_nonneg _) hoff

end TauCeti
