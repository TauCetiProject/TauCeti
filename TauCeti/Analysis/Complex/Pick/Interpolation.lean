/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Complex.Pick.SchurUnstep
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Option
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Pick's interpolation theorem

For points `z i` of the open unit disc and complex numbers `w i`, indexed by a finite type, some
Schur function `f` has `f (z i) = w i` for every `i` if and only if the Pick matrix
`((1 - w i * conj (w j)) / (1 - z i * conj (z j)))` is positive semidefinite. The points need not
be distinct.

The proof is the Schur algorithm. Repeated points carry equal values on either side, so they may
be removed. For distinct points, induct on the index type with `Finite.induction_empty_option`.
Move the new point `z none` to `0` with a disc automorphism; the Pick matrix changes by a
congruence with an invertible diagonal matrix. If `‖w none‖ = 1`, both sides say that every value
equals `w none`. Otherwise move `w none` to `0` in the same way. Then the Schur complement of the
new diagonal entry `1` is a diagonal congruence of the Pick matrix of the values `w j / z j`, and
a Schur function vanishing at `0` takes the values `w j` exactly when its divided difference at `0`
takes the values `w j / z j`.

## Main definitions

* `TauCeti.pickMatrix`: the Pick matrix of points `z` and values `w`.

## Main statements

* `TauCeti.exists_isSchurFunction_interpolating_iff`: Pick's theorem.

## References

* D. Sarason, *Nevanlinna–Pick interpolation with boundary data*, Integral Equations Operator
  Theory 30 (1998), §4, pp. 186–188.
-/

public section

open Metric Set Matrix ComplexConjugate Function
open scoped ComplexOrder

namespace TauCeti

variable {ι κ : Type*}

/-- The Pick matrix of points `z` and values `w`: the entry in row `i` and column `j` is
`(1 - w i * conj (w j)) / (1 - z i * conj (z j))`. -/
noncomputable def pickMatrix (z w : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (1 - w i * conj (w j)) / (1 - z i * conj (z j))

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
  simp only [pickMatrix_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- If a Pick matrix is positive semidefinite and `‖z i‖ < 1`, then `‖w i‖ ≤ 1`. -/
theorem norm_le_one_of_posSemidef_pickMatrix {z w : ι → ℂ} (hP : (pickMatrix z w).PosSemidef)
    {i : ι} (hz : ‖z i‖ < 1) : ‖w i‖ ≤ 1 := by
  have h := hP.diag_nonneg (i := i)
  rw [pickMatrix_apply_self, Complex.zero_le_real] at h
  have hd := one_sub_sq_norm_pos_of_norm_lt_one hz
  have h' := mul_nonneg h hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at h'
  nlinarith [norm_nonneg (w i)]

/-- The determinant of a principal `2 × 2` submatrix of a positive semidefinite complex matrix is
nonnegative. -/
private lemma apply_mul_apply_sub_nonneg_of_posSemidef {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (i j : ι) : 0 ≤ M i i * M j j - M i j * M j i := by
  have h := (hM.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at h
  simpa using h

/-- A row of a positive semidefinite complex matrix with a zero diagonal entry vanishes. -/
private lemma apply_eq_zero_of_posSemidef_of_apply_self_eq_zero {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {i : ι} (hi : M i i = 0) (j : ι) : M i j = 0 := by
  have h := apply_mul_apply_sub_nonneg_of_posSemidef hM i j
  rw [hi, zero_mul, zero_sub, ← hM.isHermitian.apply j i, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_neg, Complex.zero_le_real] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))

/-- If a Pick matrix is positive semidefinite, then equal points in the open unit disc carry
equal values. -/
theorem eq_of_posSemidef_pickMatrix {z w : ι → ℂ} (hP : (pickMatrix z w).PosSemidef) {i j : ι}
    (hz : ‖z i‖ < 1) (hij : z i = z j) : w i = w j := by
  have h := apply_mul_apply_sub_nonneg_of_posSemidef hP i j
  have hr := one_sub_sq_norm_pos_of_norm_lt_one hz
  have hd : 1 - z i * conj (z i) = ((1 - ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hd0 : ((1 - ‖z i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have key : pickMatrix z w i i * pickMatrix z w j j - pickMatrix z w i j * pickMatrix z w j i =
      ((-Complex.normSq (w i - w j) / (1 - ‖z i‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [show ((-Complex.normSq (w i - w j) / (1 - ‖z i‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        -((w i - w j) * conj (w i - w j)) / ((1 - ‖z i‖ ^ 2 : ℝ) : ℂ) ^ 2 by
      rw [Complex.mul_conj]
      push_cast
      ring]
    simp only [pickMatrix_apply, ← hij, hd, map_sub]
    field_simp
    ring
  rw [key, Complex.zero_le_real] at h
  have hq : 0 < (1 - ‖z i‖ ^ 2) ^ 2 := by positivity
  have h' := mul_nonneg h hq.le
  rw [div_mul_cancel₀ _ hq.ne'] at h'
  exact sub_eq_zero.mp
    (Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _)))

/-- A congruence with an invertible diagonal matrix, times a positive real number, preserves
positive semidefiniteness. -/
private lemma posSemidef_iff_of_apply_eq [Finite ι] {M N : Matrix ι ι ℂ} {r : ℝ} (hr : 0 < r)
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) (h : ∀ i j, N i j = r * (d i * M i j * conj (d j))) :
    N.PosSemidef ↔ M.PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hs : (Real.sqrt r : ℂ) * Real.sqrt r = r := by exact_mod_cast Real.mul_self_sqrt hr.le
  have hs0 : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hN : N = diagonal (fun i ↦ (Real.sqrt r : ℂ) * d i) * M *
      star (diagonal fun i ↦ (Real.sqrt r : ℂ) * d i) := by
    ext i j
    rw [h, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    linear_combination (d i * M i j * conj (d j)) * hs.symm
  rw [hN]
  exact IsUnit.posSemidef_star_right_conjugate_iff
    (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (mul_ne_zero hs0 (hd i)).isUnit))

/-- For the Moebius formula `φ(x) = (x - c) / (1 - conj c * x)`, the identity
`1 - φ(x) conj φ(y) = (1 - |c|²) (1 - x conj y) / ((1 - conj c x) conj (1 - conj c y))`. -/
private lemma one_sub_moebius_mul_conj_moebius {c x y : ℂ} (hx : 1 - conj c * x ≠ 0)
    (hy : 1 - conj c * y ≠ 0) :
    1 - (x - c) / (1 - conj c * x) * conj ((y - c) / (1 - conj c * y)) =
      (1 - c * conj c) * (1 - x * conj y) / ((1 - conj c * x) * conj (1 - conj c * y)) := by
  have hy' : conj (1 - conj c * y) ≠ 0 := (map_ne_zero _).mpr hy
  simp only [map_div₀, map_sub, map_mul, map_one, Complex.conj_conj] at hy' ⊢
  have hx' : 1 - x * conj c ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- Moving the points by the disc automorphism `φ_a` changes the Pick matrix by a congruence. -/
private lemma posSemidef_pickMatrix_moebius_left_iff [Finite ι] {a : ℂ} (ha : ‖a‖ < 1)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (w : ι → ℂ) :
    (pickMatrix (fun i ↦ (z i - a) / (1 - conj a * z i)) w).PosSemidef ↔
      (pickMatrix z w).PosSemidef := by
  have hden i := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz i).le ha
  have hr := one_sub_sq_norm_pos_of_norm_lt_one ha
  have ha' : 1 - a * conj a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have ha0 : 1 - a * conj a ≠ 0 := by rw [ha']; exact_mod_cast hr.ne'
  refine posSemidef_iff_of_apply_eq (inv_pos.mpr hr) hden fun i j ↦ ?_
  have hj' : conj (1 - conj a * z j) ≠ 0 := (map_ne_zero _).mpr (hden j)
  rw [pickMatrix_apply, pickMatrix_apply, one_sub_moebius_mul_conj_moebius (hden i) (hden j),
    Complex.ofReal_inv, ← ha']
  field_simp

/-- Moving the values by the disc automorphism `φ_b` changes the Pick matrix by a congruence
when every value lies in the closed unit disc. -/
private lemma posSemidef_pickMatrix_moebius_right_iff [Finite ι] {b : ℂ} (hb : ‖b‖ < 1)
    {z w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    (pickMatrix z (fun i ↦ (w i - b) / (1 - conj b * w i))).PosSemidef ↔
      (pickMatrix z w).PosSemidef := by
  have hden i := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hb
  have hr := one_sub_sq_norm_pos_of_norm_lt_one hb
  have hb' : 1 - b * conj b = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  refine posSemidef_iff_of_apply_eq hr (fun i ↦ inv_ne_zero (hden i)) fun i j ↦ ?_
  have hj' : conj (1 - conj b * w j) ≠ 0 := (map_ne_zero _).mpr (hden j)
  rw [pickMatrix_apply, pickMatrix_apply, one_sub_moebius_mul_conj_moebius (hden i) (hden j),
    ← hb', map_inv₀]
  field_simp

/-- Interpolation is unchanged when the points are moved by the disc automorphism `φ_a`. -/
private lemma exists_interpolating_moebius_left_iff {a : ℂ} (ha : ‖a‖ < 1) {z : ι → ℂ}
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
private lemma exists_interpolating_moebius_right_iff {b : ℂ} (hb : ‖b‖ < 1) {z w : ι → ℂ}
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
private lemma exists_interpolating_option_zero_iff {z w : Option ι → ℂ} (hz₀ : z none = 0)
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

/-- A Pick matrix whose point `z none` and value `w none` are `0` is positive semidefinite exactly
when the Pick matrix of the other points and the values `w j / z j` is. -/
private lemma posSemidef_pickMatrix_option_zero_iff [Finite ι] {z w : Option ι → ℂ}
    (hz₀ : z none = 0) (hw₀ : w none = 0) (hz : ∀ j, z (some j) ≠ 0)
    (hz₁ : ∀ j, ‖z (some j)‖ < 1) :
    (pickMatrix z w).PosSemidef ↔
      (pickMatrix (z ∘ some) fun j ↦ w (some j) / z (some j)).PosSemidef := by
  classical
  have hzz (i j : ι) : 1 - z (some i) * conj (z (some j)) ≠ 0 := by
    rw [mul_comm]
    exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz₁ i).le (hz₁ j)
  rw [← posSemidef_submatrix_equiv (Equiv.optionEquivSumPUnit.{0} ι).symm]
  have hblk : (pickMatrix z w).submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm
      (Equiv.optionEquivSumPUnit.{0} ι).symm =
      fromBlocks (pickMatrix (z ∘ some) (w ∘ some)) (of fun _ _ ↦ 1)
        (of fun _ _ ↦ 1 : Matrix ι PUnit ℂ)ᴴ 1 := by
    ext (i | i) (j | j) <;> simp [hz₀, hw₀]
  have : Invertible (1 : Matrix PUnit PUnit ℂ) := invertibleOne
  rw [hblk, PosDef.fromBlocks₂₂ _ _ PosDef.one]
  refine posSemidef_iff_of_apply_eq one_pos (fun j ↦ hz j) fun i j ↦ ?_
  have hj : conj (z (some j)) ≠ 0 := (map_ne_zero _).mpr (hz j)
  have hi := hz i
  have hij := hzz i j
  simp [Matrix.mul_apply, map_div₀]
  field_simp
  ring

/-- Both sides of Pick's theorem for points `z` in the open unit disc. -/
private def PickIff (α : Type*) : Prop :=
  ∀ z w : α → ℂ, Injective z → (∀ i, ‖z i‖ < 1) →
    ((∃ f, IsSchurFunction f ∧ ∀ i, f (z i) = w i) ↔ (pickMatrix z w).PosSemidef)

/-- The inductive step of Pick's theorem, with the new point at `0`. -/
private lemma pickIff_option_of_apply_none_eq_zero {α : Type*} [Finite α] (IH : PickIff α)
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
        have h := apply_eq_zero_of_posSemidef_of_apply_self_eq_zero hP hd j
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

end TauCeti
