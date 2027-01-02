/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Complex.Pick.InverseStep
import Mathlib.Data.Fintype.Option
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Pick's interpolation theorem

For points `z i` of the open unit disc and complex numbers `w i`, indexed by a finite type, some
Schur function `f` has `f (z i) = w i` for every `i` if and only if the Pick matrix
`((1 - w i * conj (w j)) / (1 - z i * conj (z j)))` is positive semidefinite. The points need not
be distinct. When they are distinct, any two Schur interpolants agree on the disc exactly when the
Pick matrix is not positive definite; in particular, an interpolant exists and is unique on the disc
exactly when the Pick matrix is positive semidefinite but not positive definite.

## Main definitions

* `TauCeti.pickMatrix`: the Pick matrix of points `z` and values `w`.

## Main statements

* `TauCeti.exists_isSchurFunction_interpolating_iff`: Pick's theorem.
* `TauCeti.posSemidef_pickMatrix_iff_of_unique`: the criterion at one point is `‖w‖ ≤ 1`.
* `TauCeti.interpolant_unique_iff_not_posDef`: for distinct points, any two Schur interpolants
  agree on the disc if and only if the Pick matrix is not positive definite.
* `TauCeti.pickMatrix_moebius_left_apply`, `TauCeti.pickMatrix_moebius_right_apply`: a disc
  automorphism of the points or of the values changes the Pick matrix by a diagonal congruence,
  so positive semidefiniteness (`TauCeti.posSemidef_pickMatrix_moebius_left_iff`,
  `TauCeti.posSemidef_pickMatrix_moebius_right_iff`), positive definiteness
  (`TauCeti.posDef_pickMatrix_moebius_left_iff`, `TauCeti.posDef_pickMatrix_moebius_right_iff`)
  and interpolation
  (`TauCeti.exists_interpolating_moebius_left_iff`,
  `TauCeti.exists_interpolating_moebius_right_iff`) do not change.
* `TauCeti.pickMatrix_submatrix_optionEquivSumPUnit_symm`,
  `TauCeti.pickMatrix_sub_ones_mul_conjTranspose_apply`: with the point and the value `0` added,
  the Pick matrix is a block matrix whose Schur complement is a diagonal congruence of the Pick
  matrix of the values `w j / z j` (`TauCeti.posSemidef_pickMatrix_option_zero_iff`,
  `TauCeti.posDef_pickMatrix_option_zero_iff`, `TauCeti.exists_interpolating_option_zero_iff`).
* `TauCeti.rank_pickMatrix_moebius_left`, `TauCeti.rank_pickMatrix_moebius_right`: a disc
  automorphism of the points or of the values does not change the rank of the Pick matrix.
* `TauCeti.rank_pickMatrix_option_zero`: for finitely many nonzero points `z j` of the open unit
  disc, the Pick matrix of the points `0, z j` and the values `0, w j` has rank one more than that
  of the points `z j` and the values `w j / z j`.

## Implementation notes

The proof is the Schur algorithm. Repeated points carry equal values on either side, so they may
be removed. For distinct points, induct on the index type with `Finite.induction_empty_option`.
Move the new point `z none` to `0` with a disc automorphism; the Pick matrix changes by a
congruence with an invertible diagonal matrix. If `‖w none‖ = 1`, both sides say that every value
equals `w none`. Otherwise move `w none` to `0` in the same way. Then the Schur complement of the
new diagonal entry `1` is a diagonal congruence of the Pick matrix of the values `w j / z j`, and
a Schur function vanishing at `0` takes the values `w j` exactly when its divided difference at `0`
takes the values `w j / z j`.

Uniqueness follows the same induction. Each of these steps is a bijection between the Schur
interpolants of the two problems that respects agreement on the disc, and positive definiteness is
transferred along the same congruences and through the Schur complement
(`Matrix.posDef_fromBlocks₂₂_iff`). If `‖w none‖ = 1` at some stage, every interpolant of
that stage is the constant `w none` on the disc and the diagonal entry at `none` vanishes. If no
stage reaches the circle, the empty problem at the end has the two interpolants `0` and `1 / 2`.

## References

* D. Sarason, *Generalized interpolation in H∞*, Trans. Amer. Math. Soc. 127 (1967), 179–203,
  §4, pp. 186–188, for distinct points; the theorem is Pick's (1916). §5, Corollary, p. 189,
  gives the uniqueness of the interpolant when the Pick matrix is singular.
-/

public section

open Metric Set Matrix ComplexConjugate Function Filter Topology
open scoped ComplexOrder

namespace TauCeti

variable {ι κ : Type*}

/-- The Pick matrix of points `z` and values `w`: the entry in row `i` and column `j` is
`(1 - w i * conj (w j)) / (1 - z i * conj (z j))`. -/
noncomputable def pickMatrix (z w : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (1 - w i * conj (w j)) / (1 - z i * conj (z j))

/-- The entry of the Pick matrix in row `i` and column `j`. -/
@[simp]
theorem pickMatrix_apply (z w : ι → ℂ) (i j : ι) :
    pickMatrix z w i j = (1 - w i * conj (w j)) / (1 - z i * conj (z j)) := by
  rw [pickMatrix, of_apply]

/-- Reindexing a Pick matrix reindexes its points and values. -/
theorem pickMatrix_submatrix (z w : ι → ℂ) (e : κ → ι) :
    (pickMatrix z w).submatrix e e = pickMatrix (z ∘ e) (w ∘ e) := by
  ext i j
  simp

/-- A Pick matrix is Hermitian. -/
theorem isHermitian_pickMatrix (z w : ι → ℂ) : (pickMatrix z w).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, pickMatrix_apply, star_div₀, star_sub, star_one, star_mul',
    Complex.star_def, Complex.conj_conj]
  ring

/-- The diagonal entries of a Pick matrix are the real numbers
`(1 - ‖w i‖ ^ 2) / (1 - ‖z i‖ ^ 2)`. -/
theorem pickMatrix_apply_self (z w : ι → ℂ) (i : ι) :
    pickMatrix z w i i = ((1 - ‖w i‖ ^ 2) / (1 - ‖z i‖ ^ 2) : ℝ) := by
  rw [pickMatrix_apply, one_sub_mul_conj_eq_ofReal, one_sub_mul_conj_eq_ofReal,
    Complex.ofReal_div]

/-- If a Pick matrix is positive semidefinite and `‖z i‖ < 1`, then `‖w i‖ ≤ 1`. -/
theorem norm_le_one_of_posSemidef_pickMatrix {z w : ι → ℂ} (hP : (pickMatrix z w).PosSemidef)
    {i : ι} (hz : ‖z i‖ < 1) : ‖w i‖ ≤ 1 := by
  have h := hP.diag_nonneg (i := i)
  rw [pickMatrix_apply_self, Complex.zero_le_real] at h
  have hd := one_sub_sq_norm_pos_of_norm_lt_one hz
  have h' := mul_nonneg h hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at h'
  nlinarith [norm_nonneg (w i)]

/-- If a Pick matrix is positive semidefinite, then equal points in the open unit disc carry
equal values. -/
theorem eq_of_posSemidef_pickMatrix {z w : ι → ℂ} (hP : (pickMatrix z w).PosSemidef) {i j : ι}
    (hz : ‖z i‖ < 1) (hij : z i = z j) : w i = w j := by
  have hr := one_sub_sq_norm_pos_of_norm_lt_one hz
  -- The `2 × 2` minor of the rows `i` and `j`, divided by `(1 - ‖z i‖ ^ 2) ^ 2`.
  have h' : ‖1 - conj (w j) * w i‖ ^ 2 ≤ (1 - ‖w i‖ ^ 2) * (1 - ‖w j‖ ^ 2) := by
    have h := hP.normSq_le i j
    have hd : 1 - z i * conj (z j) = ((1 - ‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hij, one_sub_mul_conj_eq_ofReal]
    rw [pickMatrix_apply_self, pickMatrix_apply_self, pickMatrix_apply, hd, ← hij] at h
    simp only [RCLike.normSq_eq_def', RCLike.re_to_complex, Complex.ofReal_re, norm_div,
      Complex.norm_of_nonneg hr.le] at h
    have hd2 : 0 < (1 - ‖z i‖ ^ 2) ^ 2 := by positivity
    rw [mul_comm (conj (w j)), ← div_le_div_iff_of_pos_right hd2]
    rwa [div_pow, div_mul_div_comm, ← sq] at h
  have key := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w i) (w j)
  exact sub_eq_zero.mp (norm_eq_zero.mp
    ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith) (by positivity))))

/-- Moving the points by the disc automorphism `φ_a(ξ) = (ξ - a) / (1 - conj a * ξ)` multiplies
the entry `(i, j)` of the Pick matrix by `(1 - ‖a‖ ^ 2)⁻¹ * d i * conj (d j)`, where
`d i = 1 - conj a * z i`, where `1 - ‖a‖ ^ 2`, `d i` and `d j` do not vanish. -/
theorem pickMatrix_moebius_left_apply {a : ℂ} (ha : 1 - ‖a‖ ^ 2 ≠ 0) {z : ι → ℂ} (w : ι → ℂ)
    {i j : ι} (hi : 1 - conj a * z i ≠ 0) (hj : 1 - conj a * z j ≠ 0) :
    pickMatrix (fun i ↦ (z i - a) / (1 - conj a * z i)) w i j =
      ((1 - ‖a‖ ^ 2)⁻¹ : ℝ) * ((1 - conj a * z i) * pickMatrix z w i j *
        conj (1 - conj a * z j)) := by
  have ha' := one_sub_mul_conj_eq_ofReal a
  have ha0 : 1 - a * conj a ≠ 0 := by rw [ha']; exact_mod_cast ha
  have hj' : conj (1 - conj a * z j) ≠ 0 := (map_ne_zero _).mpr hj
  rw [pickMatrix_apply, pickMatrix_apply,
    one_sub_unitDiscMoebiusFormula_mul_conj_unitDiscMoebiusFormula hi hj,
    Complex.ofReal_inv, ← ha']
  field_simp

/-- `pickMatrix_moebius_left_apply` for points and a parameter in the open unit disc. -/
private theorem pickMatrix_moebius_left_apply_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : ι → ℂ) (i j : ι) :
    pickMatrix (fun i ↦ (z i - a) / (1 - conj a * z i)) w i j =
      ((1 - ‖a‖ ^ 2)⁻¹ : ℝ) * ((1 - conj a * z i) * pickMatrix z w i j *
        conj (1 - conj a * z j)) :=
  pickMatrix_moebius_left_apply (one_sub_sq_norm_pos_of_norm_lt_one ha).ne' w
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz _).le ha)
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz _).le ha)

/-- Moving the points by the disc automorphism `φ_a` changes the Pick matrix by a congruence, so
it does not change positive semidefiniteness. -/
theorem posSemidef_pickMatrix_moebius_left_iff {a : ℂ} (ha : ‖a‖ < 1)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : ι → ℂ) :
    (pickMatrix (fun i ↦ (z i - a) / (1 - conj a * z i)) w).PosSemidef ↔
      (pickMatrix z w).PosSemidef :=
  posSemidef_iff_of_apply_eq_mul_mul_conj (inv_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one ha))
    (fun i ↦ one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz i).le ha)
    (pickMatrix_moebius_left_apply_of_norm_lt_one ha hz w)

/-- Moving the points by the disc automorphism `φ_a` changes the Pick matrix by a congruence, so
it does not change positive definiteness. -/
theorem posDef_pickMatrix_moebius_left_iff {a : ℂ} (ha : ‖a‖ < 1)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : ι → ℂ) :
    (pickMatrix (fun i ↦ (z i - a) / (1 - conj a * z i)) w).PosDef ↔
      (pickMatrix z w).PosDef :=
  posDef_iff_of_apply_eq_mul_mul_conj (inv_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one ha))
    (fun i ↦ one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz i).le ha)
    (pickMatrix_moebius_left_apply_of_norm_lt_one ha hz w)

/-- Moving the points by `φ_a(ξ) = (ξ - a) / (1 - conj a * ξ)` does not change the rank of the Pick
matrix, if `‖a‖ ≠ 1` and no denominator `1 - conj a * z i` vanishes. -/
theorem rank_pickMatrix_moebius_left {a : ℂ} (ha : 1 - ‖a‖ ^ 2 ≠ 0) {z : ι → ℂ}
    (hz : ∀ i, 1 - conj a * z i ≠ 0) (w : ι → ℂ) :
    (pickMatrix (fun i ↦ (z i - a) / (1 - conj a * z i)) w).rank = (pickMatrix z w).rank := by
  refine rank_eq_of_apply_eq_mul_mul (d := fun i ↦ ((1 - ‖a‖ ^ 2)⁻¹ : ℝ) * (1 - conj a * z i))
    (e := fun j ↦ conj (1 - conj a * z j))
    (fun i ↦ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero ha)) (hz i)).isUnit)
    (fun j ↦ ((map_ne_zero _).mpr (hz j)).isUnit) fun i j ↦ ?_
  rw [pickMatrix_moebius_left_apply ha w (hz i) (hz j)]
  ring

/-- Moving the values by the disc automorphism `φ_b(ξ) = (ξ - b) / (1 - conj b * ξ)` multiplies
the entry `(i, j)` of the Pick matrix by `(1 - ‖b‖ ^ 2) * e i * conj (e j)`, where
`e i = (1 - conj b * w i)⁻¹`, where `1 - conj b * w i` and `1 - conj b * w j` do not vanish. -/
theorem pickMatrix_moebius_right_apply {b : ℂ} {z w : ι → ℂ} {i j : ι}
    (hi : 1 - conj b * w i ≠ 0) (hj : 1 - conj b * w j ≠ 0) :
    pickMatrix z (fun i ↦ (w i - b) / (1 - conj b * w i)) i j =
      ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * ((1 - conj b * w i)⁻¹ * pickMatrix z w i j *
        conj (1 - conj b * w j)⁻¹) := by
  have hb' := one_sub_mul_conj_eq_ofReal b
  have hj' : conj (1 - conj b * w j) ≠ 0 := (map_ne_zero _).mpr hj
  rw [pickMatrix_apply, pickMatrix_apply,
    one_sub_unitDiscMoebiusFormula_mul_conj_unitDiscMoebiusFormula hi hj,
    ← hb', map_inv₀]
  field_simp

/-- `pickMatrix_moebius_right_apply` for values in the closed unit disc and a parameter in the
open unit disc. -/
private theorem pickMatrix_moebius_right_apply_of_norm_lt_one {b : ℂ} (hb : ‖b‖ < 1)
    {z w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) (i j : ι) :
    pickMatrix z (fun i ↦ (w i - b) / (1 - conj b * w i)) i j =
      ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * ((1 - conj b * w i)⁻¹ * pickMatrix z w i j *
        conj (1 - conj b * w j)⁻¹) :=
  pickMatrix_moebius_right_apply
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw _) hb)
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw _) hb)

/-- Moving the values by the disc automorphism `φ_b` changes the Pick matrix by a congruence
when every value lies in the closed unit disc, so it does not change positive
semidefiniteness. -/
theorem posSemidef_pickMatrix_moebius_right_iff {b : ℂ} (hb : ‖b‖ < 1)
    {z w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    (pickMatrix z (fun i ↦ (w i - b) / (1 - conj b * w i))).PosSemidef ↔
      (pickMatrix z w).PosSemidef :=
  posSemidef_iff_of_apply_eq_mul_mul_conj (one_sub_sq_norm_pos_of_norm_lt_one hb)
    (fun i ↦ inv_ne_zero (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hb))
    (pickMatrix_moebius_right_apply_of_norm_lt_one hb hw)

/-- Moving the values by the disc automorphism `φ_b` changes the Pick matrix by a congruence
when every value lies in the closed unit disc, so it does not change positive definiteness. -/
theorem posDef_pickMatrix_moebius_right_iff {b : ℂ} (hb : ‖b‖ < 1)
    {z w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    (pickMatrix z (fun i ↦ (w i - b) / (1 - conj b * w i))).PosDef ↔
      (pickMatrix z w).PosDef :=
  posDef_iff_of_apply_eq_mul_mul_conj (one_sub_sq_norm_pos_of_norm_lt_one hb)
    (fun i ↦ inv_ne_zero (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hb))
    (pickMatrix_moebius_right_apply_of_norm_lt_one hb hw)

/-- Moving the values by `φ_b(ξ) = (ξ - b) / (1 - conj b * ξ)` does not change the rank of the Pick
matrix, if `‖b‖ ≠ 1` and no denominator `1 - conj b * w i` vanishes. -/
theorem rank_pickMatrix_moebius_right {b : ℂ} (hb : 1 - ‖b‖ ^ 2 ≠ 0) (z : ι → ℂ) {w : ι → ℂ}
    (hw : ∀ i, 1 - conj b * w i ≠ 0) :
    (pickMatrix z (fun i ↦ (w i - b) / (1 - conj b * w i))).rank = (pickMatrix z w).rank := by
  refine rank_eq_of_apply_eq_mul_mul
    (d := fun i ↦ ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * (1 - conj b * w i)⁻¹)
    (e := fun j ↦ conj (1 - conj b * w j)⁻¹)
    (fun i ↦ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) (inv_ne_zero (hw i))).isUnit)
    (fun j ↦ ((map_ne_zero _).mpr (inv_ne_zero (hw j))).isUnit) fun i j ↦ ?_
  rw [pickMatrix_moebius_right_apply (hw i) (hw j)]
  ring

/-- Interpolation is unchanged when the points are moved by the disc automorphism `φ_a`. -/
theorem exists_interpolating_moebius_left_iff {a : ℂ} (ha : ‖a‖ < 1) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (w : ι → ℂ) :
    (∃ f, IsSchurFunction f ∧ ∀ i, f (z i) = w i) ↔
      ∃ g, IsSchurFunction g ∧ ∀ i, g ((z i - a) / (1 - conj a * z i)) = w i := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  constructor
  · rintro ⟨f, hf, hfw⟩
    refine ⟨f ∘ fun ξ ↦ (ξ - -a) / (1 - conj (-a) * ξ),
      hf.comp (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha')
        (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha'), fun i ↦ ?_⟩
    have hinv := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (mem_ball_zero_iff.mpr (hz i))
    beta_reduce at hinv
    rw [Function.comp_apply, hinv, hfw]
  · rintro ⟨g, hg, hgw⟩
    exact ⟨g ∘ fun ξ ↦ (ξ - a) / (1 - conj a * ξ),
      hg.comp (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha)
        (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha), hgw⟩

/-- Interpolation is unchanged when the values are moved by the disc automorphism `φ_b`, if some
point `z i₀ = 0` carries the value `b` and every value lies in the closed unit disc. -/
theorem exists_interpolating_moebius_right_iff {b : ℂ} (hb : ‖b‖ < 1) {z w : ι → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 1) {i₀ : ι} (hz₀ : z i₀ = 0) (hw₀ : w i₀ = b) :
    (∃ f, IsSchurFunction f ∧ ∀ i, f (z i) = w i) ↔
      ∃ g, IsSchurFunction g ∧ ∀ i, g (z i) = (w i - b) / (1 - conj b * w i) := by
  constructor
  · rintro ⟨f, hf, hfw⟩
    have hf₀ : ‖f 0‖ < 1 := by rwa [← hz₀, hfw, hw₀]
    exact ⟨_, isSchurFunction_unitDiscMoebiusFormula_comp hb hf.differentiableOn
      (hf.mapsTo_ball_of_norm_apply_zero_lt_one hf₀), fun i ↦ by rw [hfw]⟩
  · rintro ⟨g, hg, hgw⟩
    have hg₀ : g 0 = 0 := by
      have := hgw i₀
      rwa [hz₀, hw₀, sub_self, zero_div] at this
    have hb' : ‖-b‖ < 1 := by rwa [norm_neg]
    refine ⟨_, isSchurFunction_unitDiscMoebiusFormula_comp hb' hg.differentiableOn
      (hg.mapsTo_ball_of_norm_apply_zero_lt_one (by rw [hg₀, norm_zero]; exact one_pos)),
      fun i ↦ ?_⟩
    simp only [hgw, map_neg, neg_mul, sub_neg_eq_add]
    exact unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hb)
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hb.le hb)

/-- A Schur function vanishing at `0` takes the values `w j` at the nonzero points `z j` exactly
when its divided difference at `0` takes the values `w j / z j`. -/
theorem exists_interpolating_option_zero_iff {z w : Option ι → ℂ} (hz₀ : z none = 0)
    (hw₀ : w none = 0) (hz : ∀ j, z (some j) ≠ 0) :
    (∃ f, IsSchurFunction f ∧ ∀ o, f (z o) = w o) ↔
      ∃ h, IsSchurFunction h ∧ ∀ j, h (z (some j)) = w (some j) / z (some j) := by
  constructor
  · rintro ⟨f, hf, hfw⟩
    have hf₀ : f 0 = 0 := by
      have := hfw none
      rwa [hz₀, hw₀] at this
    refine ⟨dslope f 0, hf.dslope_zero hf₀, fun j ↦ ?_⟩
    rw [dslope_of_ne _ (hz j), slope_def_field, hf₀, sub_zero, sub_zero, hfw]
  · rintro ⟨h, hh, hhw⟩
    refine ⟨fun ξ ↦ ξ * h ξ, schurUnstep_zero h ▸ hh.schurUnstep (by simp), ?_⟩
    rintro (_ | j)
    · beta_reduce
      rw [hz₀, hw₀, zero_mul]
    · beta_reduce
      rw [hhw, mul_div_cancel₀ _ (hz j)]

/-- If the point `z none` and the value `w none` are `0`, the Pick matrix, reindexed along
`Option ι ≃ ι ⊕ PUnit`, is the block matrix of the Pick matrix of the other points, the columns of
ones and the corner entry `1`. -/
theorem pickMatrix_submatrix_optionEquivSumPUnit_symm {z w : Option ι → ℂ} (hz₀ : z none = 0)
    (hw₀ : w none = 0) :
    -- `.{0}` sets the universe parameter `v` of `Equiv.optionEquivSumPUnit` to `0`: the new
    -- block is indexed by `PUnit.{1} : Type`, and the elaborator cannot infer `v` here.
    (pickMatrix z w).submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm
        (Equiv.optionEquivSumPUnit.{0} ι).symm =
      fromBlocks (pickMatrix (z ∘ some) (w ∘ some)) (of fun _ _ ↦ 1)
        (of fun _ _ ↦ 1 : Matrix ι PUnit ℂ)ᴴ 1 := by
  ext (i | i) (j | j) <;> simp [hz₀, hw₀]

/-- For nonzero points `z i`, `z j` with `1 - z i * conj (z j) ≠ 0`, the Schur complement of
the corner entry `1` in the block matrix of `pickMatrix_submatrix_optionEquivSumPUnit_symm` has
the entries
`z i * pickMatrix z (w / z) i j * conj (z j)`. -/
theorem pickMatrix_sub_ones_mul_conjTranspose_apply {z w : ι → ℂ} {i j : ι} (hi : z i ≠ 0)
    (hj : z j ≠ 0) (hij : 1 - z i * conj (z j) ≠ 0) :
    (pickMatrix z w - (of fun _ _ ↦ 1 : Matrix ι PUnit ℂ) * (1 : Matrix PUnit PUnit ℂ)⁻¹ *
        (of fun _ _ ↦ 1 : Matrix ι PUnit ℂ)ᴴ) i j =
      z i * pickMatrix z (fun j ↦ w j / z j) i j * conj (z j) := by
  have hj' : conj (z j) ≠ 0 := (map_ne_zero _).mpr hj
  simp only [inv_one, Matrix.mul_one, Matrix.sub_apply, pickMatrix_apply, Matrix.mul_apply,
    Finset.univ_unique, PUnit.default_eq_unit, of_apply, conjTranspose_apply, star_one, mul_one,
    Finset.sum_const, Finset.card_singleton, one_smul, map_div₀]
  field_simp
  ring

/-- `pickMatrix_sub_ones_mul_conjTranspose_apply` for the points `z (some j)`, nonzero and in the
open unit disc, written as a congruence with factor `1`. -/
private theorem pickMatrix_sub_ones_mul_conjTranspose_apply_of_norm_lt_one {z w : Option ι → ℂ}
    (hz : ∀ j, z (some j) ≠ 0) (hz₁ : ∀ j, ‖z (some j)‖ < 1) (i j : ι) :
    (pickMatrix (z ∘ some) (w ∘ some) -
        (of fun _ _ ↦ 1 : Matrix ι PUnit ℂ) * (1 : Matrix PUnit PUnit ℂ)⁻¹ *
          (of fun _ _ ↦ 1 : Matrix ι PUnit ℂ)ᴴ) i j =
      ((1 : ℝ) : ℂ) * (z (some i) * pickMatrix (z ∘ some) (fun j ↦ w (some j) / z (some j)) i j *
        conj (z (some j))) := by
  have hij : 1 - z (some i) * conj (z (some j)) ≠ 0 := by
    rw [mul_comm]
    exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz₁ i).le (hz₁ j)
  have h := pickMatrix_sub_ones_mul_conjTranspose_apply (z := z ∘ some) (w := w ∘ some)
    (hz i) (hz j) hij
  simpa only [Function.comp_apply, Complex.ofReal_one, one_mul] using h

/-- A Pick matrix whose point `z none` and value `w none` are `0` is positive semidefinite exactly
when the Pick matrix of the other points and the values `w j / z j` is. -/
theorem posSemidef_pickMatrix_option_zero_iff {z w : Option ι → ℂ}
    (hz₀ : z none = 0) (hw₀ : w none = 0) (hz : ∀ j, z (some j) ≠ 0)
    (hz₁ : ∀ j, ‖z (some j)‖ < 1) :
    (pickMatrix z w).PosSemidef ↔
      (pickMatrix (z ∘ some) fun j ↦ w (some j) / z (some j)).PosSemidef := by
  classical
  have : Invertible (1 : Matrix PUnit PUnit ℂ) := invertibleOne
  rw [← posSemidef_submatrix_equiv (Equiv.optionEquivSumPUnit.{0} ι).symm,
    pickMatrix_submatrix_optionEquivSumPUnit_symm hz₀ hw₀, PosDef.fromBlocks₂₂ _ _ PosDef.one]
  exact posSemidef_iff_of_apply_eq_mul_mul_conj one_pos hz
    (pickMatrix_sub_ones_mul_conjTranspose_apply_of_norm_lt_one hz hz₁)

/-- A Pick matrix on finitely many points whose point `z none` and value `w none` are `0` is
positive definite exactly when the Pick matrix of the other points and the values `w j / z j` is. -/
theorem posDef_pickMatrix_option_zero_iff {z w : Option ι → ℂ}
    (hz₀ : z none = 0) (hw₀ : w none = 0) (hz : ∀ j, z (some j) ≠ 0)
    (hz₁ : ∀ j, ‖z (some j)‖ < 1) :
    (pickMatrix z w).PosDef ↔
      (pickMatrix (z ∘ some) fun j ↦ w (some j) / z (some j)).PosDef := by
  classical
  have : Invertible (1 : Matrix PUnit PUnit ℂ) := invertibleOne
  rw [← posDef_submatrix_equiv (Equiv.optionEquivSumPUnit.{0} ι).symm,
    pickMatrix_submatrix_optionEquivSumPUnit_symm hz₀ hw₀, posDef_fromBlocks₂₂_iff _ _ PosDef.one]
  exact posDef_iff_of_apply_eq_mul_mul_conj one_pos hz
    (pickMatrix_sub_ones_mul_conjTranspose_apply_of_norm_lt_one hz hz₁)

/-- If the point `z none` and the value `w none` are `0`, the other points are nonzero and no
denominator `1 - z i * conj (z j)` of the other points vanishes, then the rank of the Pick matrix is
one more than that of the Pick matrix of the other points and the values `w j / z j`. -/
theorem rank_pickMatrix_option_zero [Finite ι] {z w : Option ι → ℂ} (hz₀ : z none = 0)
    (hw₀ : w none = 0) (hz : ∀ j, z (some j) ≠ 0)
    (hz₁ : ∀ i j, 1 - z (some i) * conj (z (some j)) ≠ 0) :
    (pickMatrix z w).rank =
      (pickMatrix (z ∘ some) fun j ↦ w (some j) / z (some j)).rank + 1 := by
  rw [← rank_submatrix _ (Equiv.optionEquivSumPUnit.{0} ι).symm
      (Equiv.optionEquivSumPUnit.{0} ι).symm,
    pickMatrix_submatrix_optionEquivSumPUnit_symm hz₀ hw₀,
    -- Put the corner entry `1` first.
    ← rank_submatrix _ (Equiv.sumComm PUnit ι) (Equiv.sumComm PUnit ι), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap,
    rank_fromBlocks_eq_add_rank_sub (G := (1 : Matrix PUnit PUnit ℂ)⁻¹) _ (by simp) (by simp),
    rank_one, Fintype.card_punit, add_comm, add_left_inj]
  exact rank_eq_of_apply_eq_mul_mul (d := z ∘ some) (e := conj ∘ z ∘ some)
    (fun i ↦ (hz i).isUnit) (fun j ↦ ((map_ne_zero _).mpr (hz j)).isUnit) fun i j ↦
      pickMatrix_sub_ones_mul_conjTranspose_apply (hz i) (hz j) (hz₁ i j)

/-- Pick's theorem for every injective family `z` of points in the open unit disc. -/
private def PickIff (α : Type*) : Prop :=
  ∀ z w : α → ℂ, Injective z → (∀ i, ‖z i‖ < 1) →
    ((∃ f, IsSchurFunction f ∧ ∀ i, f (z i) = w i) ↔ (pickMatrix z w).PosSemidef)

/-- The inductive step of Pick's theorem, with the new point at `0`. -/
private lemma pickIff_option_of_apply_none_eq_zero {α : Type*} (IH : PickIff α)
    {z : Option α → ℂ} (w : Option α → ℂ) (hinj : Injective z) (hz : ∀ i, ‖z i‖ < 1)
    (hz₀ : z none = 0) :
    (∃ f, IsSchurFunction f ∧ ∀ i, f (z i) = w i) ↔ (pickMatrix z w).PosSemidef := by
  by_cases hw : ∀ i, ‖w i‖ ≤ 1
  swap
  · refine ⟨fun ⟨f, hf, hfw⟩ ↦ (hw fun i ↦ ?_).elim, fun hP ↦ (hw fun i ↦ ?_).elim⟩
    · rw [← hfw]
      exact hf.norm_apply_le_one (mem_ball_zero_iff.mpr (hz i))
    · exact norm_le_one_of_posSemidef_pickMatrix hP (hz i)
  rcases (hw none).lt_or_eq with hb | hb
  · have hne (j : α) : z (some j) ≠ 0 := fun h ↦ Option.some_ne_none j (hinj (h.trans hz₀.symm))
    let ω : Option α → ℂ := fun i ↦ (w i - w none) / (1 - conj (w none) * w i)
    have hω₀ : ω none = 0 := by simp [ω]
    have hIH := IH (z ∘ some) (fun j ↦ ω (some j) / z (some j))
      (hinj.comp (Option.some_injective α)) fun j ↦ hz _
    exact (exists_interpolating_moebius_right_iff hb hw hz₀ rfl).trans
      ((exists_interpolating_option_zero_iff hz₀ hω₀ hne).trans
        (hIH.trans ((posSemidef_pickMatrix_option_zero_iff hz₀ hω₀ hne fun j ↦ hz _).symm.trans
          (posSemidef_pickMatrix_moebius_right_iff hb hw))))
  · have hbb : w none * conj (w none) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]
      norm_num
    have hb0 : w none ≠ 0 := by
      rintro h
      rw [h, norm_zero] at hb
      exact zero_ne_one hb
    constructor
    · rintro ⟨f, hf, hfw⟩
      have hc (i : Option α) : w i = w none := by
        have := hf.eqOn_const_of_norm_apply_zero_eq_one (by rw [← hz₀, hfw, hb])
          (mem_ball_zero_iff.mpr (hz i))
        rw [← hfw, this, Function.const_apply, ← hz₀, hfw]
      have : pickMatrix z w = 0 := by
        ext i j
        simp [hc, hbb]
      rw [this]
      exact PosSemidef.zero
    · intro hP
      have hd : pickMatrix z w none none = 0 := by simp [hbb]
      have hc (j : Option α) : w j = w none := by
        have h := hP.eq_zero_of_apply_self_eq_zero_left hd (b := j)
        rw [pickMatrix_apply, hz₀, zero_mul, sub_zero, div_one, sub_eq_zero] at h
        have h' := mul_left_cancel₀ hb0 (h.symm.trans hbb.symm)
        simpa using congrArg conj h'
      exact ⟨fun _ ↦ w none, IsSchurFunction.const hb.le, fun i ↦ (hc i).symm⟩

/-- Pick's theorem for distinct points. -/
private lemma pickIff_of_finite (α : Type*) [Finite α] : PickIff α := by
  refine Finite.induction_empty_option ?_ ?_ ?_ α
  · intro α β e h z w hinj hz
    rw [← posSemidef_submatrix_equiv e, pickMatrix_submatrix,
      ← h _ _ (hinj.comp e.injective) fun i ↦ hz _]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ⟨fun hfw i ↦ hfw (e i), fun hfw j ↦ ?_⟩
    simpa using hfw (e.symm j)
  · intro z w _ _
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨fun _ ↦ 0, IsSchurFunction.const (by simp), fun i ↦ i.elim⟩⟩
    rw [Subsingleton.elim (pickMatrix z w) 0]
    exact PosSemidef.zero
  · intro α _ IH z w hinj hz
    have ha := hz none
    rw [exists_interpolating_moebius_left_iff ha hz,
      ← posSemidef_pickMatrix_moebius_left_iff ha hz]
    refine pickIff_option_of_apply_none_eq_zero IH w (fun i j h ↦ hinj ?_) (fun i ↦ ?_)
      (by simp)
    · exact (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha).injOn
        (mem_ball_zero_iff.mpr (hz i)) (mem_ball_zero_iff.mpr (hz j)) h
    · exact mem_ball_zero_iff.mp
        (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha (mem_ball_zero_iff.mpr (hz i)))

/-- **Pick's theorem.** For finitely many points `z i` of the open unit disc, not necessarily
distinct, and complex numbers `w i`, some Schur function takes the value `w i` at `z i` for every
`i` if and only if the Pick matrix `pickMatrix z w` is positive semidefinite. -/
theorem exists_isSchurFunction_interpolating_iff [Finite ι] {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (w : ι → ℂ) :
    (∃ f, IsSchurFunction f ∧ ∀ i, f (z i) = w i) ↔ (pickMatrix z w).PosSemidef := by
  by_cases hw : ∀ i j, z i = z j → w i = w j
  swap
  · refine ⟨fun ⟨f, _, hfw⟩ ↦ (hw fun i j h ↦ ?_).elim, fun hP ↦ (hw fun i j h ↦ ?_).elim⟩
    · rw [← hfw, ← hfw, h]
    · exact eq_of_posSemidef_pickMatrix hP (hz i) h
  let s : range z → ι := fun y ↦ y.property.choose
  have hs (y : range z) : z (s y) = y := y.property.choose_spec
  have hσ (i : ι) : w (s (rangeFactorization z i)) = w i := hw _ _ (hs _)
  have key := pickIff_of_finite (range z) Subtype.val (w ∘ s) Subtype.val_injective
    fun y ↦ by rw [← hs y]; exact hz _
  have hP : pickMatrix z w = (pickMatrix Subtype.val (w ∘ s)).submatrix (rangeFactorization z)
      (rangeFactorization z) := by
    rw [pickMatrix_submatrix]
    congr 1
    exact funext fun i ↦ (hσ i).symm
  constructor
  · rintro ⟨f, hf, hfw⟩
    rw [hP]
    refine (key.mp ⟨f, hf, fun y ↦ ?_⟩).submatrix _
    rw [Function.comp_apply, ← hfw, hs]
  · intro h
    have h' : (pickMatrix Subtype.val (w ∘ s)).PosSemidef := by
      have := h.submatrix s
      rwa [pickMatrix_submatrix, show z ∘ s = Subtype.val from funext hs] at this
    obtain ⟨f, hf, hfw⟩ := key.mpr h'
    exact ⟨f, hf, fun i ↦ by rw [← hσ i]; exact hfw (rangeFactorization z i)⟩

/-- **Pick's criterion at one point.** At one point of the open unit disc, the Pick matrix is
positive semidefinite if and only if the value lies in the closed unit disc. -/
theorem posSemidef_pickMatrix_iff_of_unique [Unique ι] {z : ι → ℂ} (hz : ‖z default‖ < 1)
    (w : ι → ℂ) : (pickMatrix z w).PosSemidef ↔ ‖w default‖ ≤ 1 :=
  ⟨fun h ↦ norm_le_one_of_posSemidef_pickMatrix h hz, fun hw ↦
    (exists_isSchurFunction_interpolating_iff (Unique.forall_iff.mpr hz) w).mp
      ⟨fun _ ↦ w default, .const hw, Unique.forall_iff.mpr rfl⟩⟩

/-! ### Uniqueness of the interpolant -/

/-- Any two Schur functions taking the values `w i` at the points `z i` agree on the open unit
disc. -/
private def InterpolantUnique {α : Type*} (z w : α → ℂ) : Prop :=
  ∀ f g, IsSchurFunction f → IsSchurFunction g → (∀ i, f (z i) = w i) → (∀ i, g (z i) = w i) →
    EqOn f g (ball 0 1)

/-- Uniqueness of the interpolant is unchanged when the points are moved by the disc
automorphism `φ_a`. -/
private lemma interpolantUnique_moebius_left_iff {α : Type*} {a : ℂ} (ha : ‖a‖ < 1)
    {z : α → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : α → ℂ) :
    InterpolantUnique (fun i ↦ (z i - a) / (1 - conj a * z i)) w ↔ InterpolantUnique z w := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hφ := mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hψ := mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha'
  have hψφ := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hφψ := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha'
  simp only [neg_neg] at hφψ
  have hinv (i : α) := hψφ (mem_ball_zero_iff.mpr (hz i))
  beta_reduce at hinv
  constructor
  · intro hU f g hf hg hfw hgw
    refine ((hψφ.surjOn hφ).cancel_right hψ).mp (hU _ _
      (hf.comp (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha') hψ)
      (hg.comp (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha') hψ)
      (fun i ↦ ?_) fun i ↦ ?_)
    · rw [Function.comp_apply, hinv, hfw]
    · rw [Function.comp_apply, hinv, hgw]
  · intro hU f g hf hg hfw hgw
    exact ((hφψ.surjOn hψ).cancel_right hφ).mp (hU _ _
      (hf.comp (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha) hφ)
      (hg.comp (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha) hφ) hfw hgw)

/-- Uniqueness of the interpolant is unchanged when the values are moved by the disc
automorphism `φ_b`, if some point `z i₀ = 0` carries the value `b` and every value lies in the
closed unit disc. -/
private lemma interpolantUnique_moebius_right_iff {α : Type*} {b : ℂ} (hb : ‖b‖ < 1)
    {z w : α → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) {i₀ : α} (hz₀ : z i₀ = 0) (hw₀ : w i₀ = b) :
    InterpolantUnique z (fun i ↦ (w i - b) / (1 - conj b * w i)) ↔ InterpolantUnique z w := by
  have hb' : ‖-b‖ < 1 := by rwa [norm_neg]
  have hφ := (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hb).injOn
  have hψ := (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hb').injOn
  constructor
  · intro hU f g hf hg hfw hgw
    have hf₀ : ‖f 0‖ < 1 := by rwa [← hz₀, hfw, hw₀]
    have hg₀ : ‖g 0‖ < 1 := by rwa [← hz₀, hgw, hw₀]
    have hfb := hf.mapsTo_ball_of_norm_apply_zero_lt_one hf₀
    have hgb := hg.mapsTo_ball_of_norm_apply_zero_lt_one hg₀
    exact (hφ.cancel_left hfb hgb).mp (hU _ _
      (isSchurFunction_unitDiscMoebiusFormula_comp hb hf.differentiableOn hfb)
      (isSchurFunction_unitDiscMoebiusFormula_comp hb hg.differentiableOn hgb)
      (fun i ↦ by simp only [Function.comp_apply, hfw]) fun i ↦ by
        simp only [Function.comp_apply, hgw])
  · intro hU f g hf hg hfw hgw
    have hf₀ : ‖f 0‖ < 1 := by simp [show f 0 = 0 by simpa [hz₀, hw₀] using hfw i₀]
    have hg₀ : ‖g 0‖ < 1 := by simp [show g 0 = 0 by simpa [hz₀, hw₀] using hgw i₀]
    have hfb := hf.mapsTo_ball_of_norm_apply_zero_lt_one hf₀
    have hgb := hg.mapsTo_ball_of_norm_apply_zero_lt_one hg₀
    -- `φ_{-b}` undoes `φ_b` on the values, which lie in the closed unit disc.
    have hinv (i : α) :
        ((w i - b) / (1 - conj b * w i) - -b) /
          (1 - conj (-b) * ((w i - b) / (1 - conj b * w i))) = w i := by
      simp only [map_neg, neg_mul, sub_neg_eq_add]
      exact unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
        (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hb)
        (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hb.le hb)
    exact (hψ.cancel_left hfb hgb).mp (hU _ _
      (isSchurFunction_unitDiscMoebiusFormula_comp hb' hf.differentiableOn hfb)
      (isSchurFunction_unitDiscMoebiusFormula_comp hb' hg.differentiableOn hgb)
      (fun i ↦ by simp only [Function.comp_apply, hfw, hinv]) fun i ↦ by
        simp only [Function.comp_apply, hgw, hinv])

/-- With the point and the value `0` added, uniqueness of the interpolant is uniqueness for the
other points and the values `w j / z j`: a Schur function vanishing at `0` is determined on the
disc by its divided difference at `0`. -/
private lemma interpolantUnique_option_zero_iff {α : Type*} {z w : Option α → ℂ}
    (hz₀ : z none = 0) (hw₀ : w none = 0) (hz : ∀ j, z (some j) ≠ 0) :
    InterpolantUnique z w ↔
      InterpolantUnique (z ∘ some) fun j ↦ w (some j) / z (some j) := by
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  constructor
  · intro hU f g hf hg hfw hgw
    have hmul {h : ℂ → ℂ} (hh : IsSchurFunction h)
        (hhw : ∀ j, h (z (some j)) = w (some j) / z (some j)) :
        IsSchurFunction (fun ξ ↦ ξ * h ξ) ∧ ∀ o, z o * h (z o) = w o := by
      refine ⟨schurUnstep_zero h ▸ hh.schurUnstep (by simp), ?_⟩
      rintro (_ | j)
      · rw [hz₀, hw₀, zero_mul]
      · rw [hhw, mul_div_cancel₀ _ (hz j)]
    have hfg := hU _ _ (hmul hf hfw).1 (hmul hg hgw).1 (hmul hf hfw).2 (hmul hg hgw).2
    -- Off `0` cancel the factor `ξ`; at `0` use continuity.
    have hne : f =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ξ hξ hξ0
      exact mul_left_cancel₀ hξ0 (hfg hξ)
    have hcont {h : ℂ → ℂ} (hh : IsSchurFunction h) : ContinuousAt h 0 :=
      hh.differentiableOn.continuousOn.continuousAt hmem
    have h0 : f 0 = g 0 :=
      ((hcont hf).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hcont hg)).mp hne |>.eq_of_nhds
    intro ξ hξ
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · exact h0
    · exact mul_left_cancel₀ hξ0 (hfg hξ)
  · intro hU f g hf hg hfw hgw
    have hf₀ : f 0 = 0 := by simpa [hz₀, hw₀] using hfw none
    have hg₀ : g 0 = 0 := by simpa [hz₀, hw₀] using hgw none
    have hslope {h : ℂ → ℂ} (hhw : ∀ o, h (z o) = w o) (h₀ : h 0 = 0) (j : α) :
        dslope h 0 (z (some j)) = w (some j) / z (some j) := by
      rw [dslope_of_ne _ (hz j), slope_def_field, h₀, sub_zero, sub_zero, hhw]
    have hfg := hU _ _ (hf.dslope_zero hf₀) (hg.dslope_zero hg₀) (hslope hfw hf₀) (hslope hgw hg₀)
    intro ξ hξ
    have hf' := sub_smul_dslope f 0 ξ
    have hg' := sub_smul_dslope g 0 ξ
    simp only [hf₀, sub_zero, smul_eq_mul] at hf'
    simp only [hg₀, sub_zero, smul_eq_mul] at hg'
    rw [← hf', ← hg', hfg hξ]

/-- The uniqueness criterion for every injective family `z` of points in the open unit disc. -/
private def UniqueIff (α : Type*) : Prop :=
  ∀ z w : α → ℂ, Injective z → (∀ i, ‖z i‖ < 1) →
    (InterpolantUnique z w ↔ ¬(pickMatrix z w).PosDef)

/-- The inductive step of the uniqueness criterion, with the new point at `0`. -/
private lemma uniqueIff_option_of_apply_none_eq_zero {α : Type*} (IH : UniqueIff α)
    {z : Option α → ℂ} (w : Option α → ℂ) (hinj : Injective z) (hz : ∀ i, ‖z i‖ < 1)
    (hz₀ : z none = 0) :
    InterpolantUnique z w ↔ ¬(pickMatrix z w).PosDef := by
  by_cases hw : ∀ i, ‖w i‖ ≤ 1
  swap
  · -- Some value lies outside the closed disc: no interpolant exists, and the matrix is not
    -- even positive semidefinite.
    refine ⟨fun _ hP ↦ hw fun i ↦ norm_le_one_of_posSemidef_pickMatrix hP.posSemidef (hz i),
      fun _ f g hf _ hfw _ ↦ (hw fun i ↦ ?_).elim⟩
    rw [← hfw]
    exact hf.norm_apply_le_one (mem_ball_zero_iff.mpr (hz i))
  rcases (hw none).lt_or_eq with hb | hb
  · have hne (j : α) : z (some j) ≠ 0 := fun h ↦ Option.some_ne_none j (hinj (h.trans hz₀.symm))
    let ω : Option α → ℂ := fun i ↦ (w i - w none) / (1 - conj (w none) * w i)
    have hω₀ : ω none = 0 := by simp [ω]
    have hIH := IH (z ∘ some) (fun j ↦ ω (some j) / z (some j))
      (hinj.comp (Option.some_injective α)) fun j ↦ hz _
    exact (interpolantUnique_moebius_right_iff hb hw hz₀ rfl).symm.trans
      ((interpolantUnique_option_zero_iff hz₀ hω₀ hne).trans
        (hIH.trans (not_congr ((posDef_pickMatrix_option_zero_iff hz₀ hω₀ hne
          fun j ↦ hz _).symm.trans (posDef_pickMatrix_moebius_right_iff hb hw)))))
  · -- The value at `0` has modulus one: every interpolant is that constant on the disc, and the
    -- diagonal entry at the new point vanishes.
    refine ⟨fun _ hP ↦ (hP.diag_pos (i := none)).ne' ?_, fun _ f g hf hg hfw hgw ↦ ?_⟩
    · rw [pickMatrix_apply_self, hb, hz₀]
      simp
    · have hf₀ : ‖f 0‖ = 1 := by rw [← hz₀, hfw, hb]
      have hg₀ : ‖g 0‖ = 1 := by rw [← hz₀, hgw, hb]
      intro ξ hξ
      rw [hf.eqOn_const_of_norm_apply_zero_eq_one hf₀ hξ,
        hg.eqOn_const_of_norm_apply_zero_eq_one hg₀ hξ, Function.const_apply,
        Function.const_apply, ← hz₀, hfw, hgw]

/-- The uniqueness criterion for distinct points. -/
private lemma uniqueIff_of_finite (α : Type*) [Finite α] : UniqueIff α := by
  refine Finite.induction_empty_option ?_ ?_ ?_ α
  · intro α β e h z w hinj hz
    rw [← posDef_submatrix_equiv e, pickMatrix_submatrix,
      ← h _ _ (hinj.comp e.injective) fun i ↦ hz _]
    have hiff (f : ℂ → ℂ) : (∀ i, f (z i) = w i) ↔ ∀ i, f ((z ∘ e) i) = (w ∘ e) i :=
      ⟨fun hfw i ↦ hfw (e i), fun hfw j ↦ by simpa using hfw (e.symm j)⟩
    simp only [InterpolantUnique, hiff]
  · intro z w _ _
    refine ⟨fun hU ↦ ?_, fun h ↦ (h (PosDef.of_isEmpty _)).elim⟩
    -- With no points, the constants `0` and `1 / 2` both interpolate.
    have h0 := hU (fun _ ↦ 0) (fun _ ↦ 1 / 2) (IsSchurFunction.const (by simp))
      (IsSchurFunction.const (by norm_num)) (fun i ↦ i.elim) (fun i ↦ i.elim)
      (mem_ball_self one_pos)
    norm_num at h0
  · intro α _ IH z w hinj hz
    have ha := hz none
    rw [← interpolantUnique_moebius_left_iff ha hz, ← posDef_pickMatrix_moebius_left_iff ha hz]
    refine uniqueIff_option_of_apply_none_eq_zero IH w (fun i j h ↦ hinj ?_) (fun i ↦ ?_)
      (by simp)
    · exact (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha).injOn
        (mem_ball_zero_iff.mpr (hz i)) (mem_ball_zero_iff.mpr (hz j)) h
    · exact mem_ball_zero_iff.mp
        (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha (mem_ball_zero_iff.mpr (hz i)))

/-- **Uniqueness in Pick's theorem.** For finitely many distinct points `z i` of the open unit
disc and complex numbers `w i`, any two Schur functions taking the value `w i` at `z i` for every
`i` agree on the open unit disc if and only if the Pick matrix `pickMatrix z w` is not positive
definite. When it is positive definite there are two interpolants that differ on the disc; when
it is not positive semidefinite there is no interpolant at all. -/
theorem interpolant_unique_iff_not_posDef [Finite ι] {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (hinj : Injective z) (w : ι → ℂ) :
    (∀ f g, IsSchurFunction f → IsSchurFunction g → (∀ i, f (z i) = w i) →
        (∀ i, g (z i) = w i) → EqOn f g (ball 0 1)) ↔
      ¬(pickMatrix z w).PosDef :=
  uniqueIff_of_finite ι z w hinj hz

end TauCeti
