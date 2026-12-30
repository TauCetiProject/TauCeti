/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.CenteredSpecialization
public import TauCeti.Combinatorics.Young.WenzlDimension
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Combinatorics.Young.Covers
import TauCeti.Order.Grade
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Schur weights for the unit-circle Hecke tower

For `k ≤ l` and diagrams of height at most `k`, the centered Schur evaluation at
`θ = π / l` is the Wenzl dimension. It is strictly positive on the alcove and zero on
its first affine wall. For `0 < k < l`, the normalized weights satisfy the one-box
branching identity on the alcove.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Sections 2–3.
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti.TypeAHeckeAlgebra

/-- The centered Schur evaluation equals the Wenzl dimension in the rank-`k` alcove
normalization. The identity holds throughout the height bound, including at the affine wall. -/
theorem eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension {k l : ℕ} (hkl : k ≤ l)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ k) :
    eval (schurWeightAlphabet k (Real.pi / l)) (diagramSchurPoly k ℂ μ) =
      μ.wenzlDimension k l := by
  rw [eval_schurWeightAlphabet_diagramSchurPoly hμ (fun d hd hdk => by
    rw [← mul_div_assoc]
    exact (sin_mul_pi_div_pos (Nat.cast_pos.mpr hd) (Nat.cast_lt.mpr (hdk.trans_le hkl))).ne'),
    Complex.ofReal_inj, wenzlDimension_def]
  -- Reverse the order of the triangular product, keeping the same pairs of rows.
  rw [prod_comm' (t' := range k) (s' := fun j => range j) (by
    intro i j
    simp only [mem_range, mem_Ico]
    omega)]
  refine prod_congr rfl fun j hj => prod_congr rfl fun i hi => ?_
  have hjk := mem_range.mp hj
  have hij := mem_range.mp hi
  have hrow := μ.rowLen_anti i j hij.le
  have hβ : μ.betaNumber k i - μ.betaNumber k j =
      μ.rowLen i - μ.rowLen j + (j - i) := by
    simp only [betaNumber_def]
    omega
  rw [← Nat.cast_sub (μ.betaNumber_lt_betaNumber hij hjk).le, hβ,
    ← Nat.cast_sub hij.le, ← mul_div_assoc, ← mul_div_assoc]

private theorem eval_schurWeightAlphabet_eq_zero_of_covBy {k l : ℕ} (hkl : k ≤ l)
    {μ ν : YoungDiagram} (hμ : μ.IsHeckeAdmissible k l) (hedge : μ ⋖ ν)
    (hν : ¬ ν.IsHeckeAdmissible k l) :
    eval (schurWeightAlphabet k (Real.pi / l)) (diagramSchurPoly k ℂ ν) = 0 := by
  by_cases hheight : ν.colLen 0 ≤ k
  · rw [eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl hheight,
      Complex.ofReal_eq_zero]
    obtain ⟨c, hc, rfl⟩ := YoungDiagram.covBy_iff.mp hedge
    exact not_not.mp ((hμ.wenzlDimension_addCell_ne_zero_iff hkl hc hheight).not.mpr hν)
  · rw [diagramSchurPoly_eq_zero_of_lt_colLen (Nat.lt_of_not_ge hheight), map_zero]

open scoped Classical in
/-- One-box branching for centered Schur evaluations. Only alcove successors contribute
to the Pieri sum at angle `π / l`. -/
theorem sum_eval_schurWeightAlphabet_diagramSchurPoly {k l : ℕ} (hkl : k ≤ l)
    {μ : YoungDiagram} (hμ : μ.IsHeckeAdmissible k l) :
    let x := schurWeightAlphabet k (Real.pi / l)
    (∑ j, x j) * eval x (diagramSchurPoly k ℂ μ) =
      ∑ p : (μ.card + 1).Partition with
        (ofPartition p).InterlacedBy μ ∧ (ofPartition p).IsHeckeAdmissible k l,
        eval x (diagramSchurPoly k ℂ (ofPartition p)) := by
  let x := schurWeightAlphabet k (Real.pi / l)
  have h := congrArg (eval x) (hsymm_mul_diagramSchurPoly (N := k) (R := ℂ) μ 1)
  simp only [hsymm_one, map_mul, map_sum, eval_X] at h
  refine h.trans (sum_subset ?_ ?_).symm
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  · intro p hp hp'
    have hinter := (mem_filter.mp hp).2
    have hedge : μ ⋖ ofPartition p :=
      hinter.le.covBy_iff_grade_eq_add_one.mpr (by simp [grade_eq_card])
    exact eval_schurWeightAlphabet_eq_zero_of_covBy hkl hμ hedge
      (fun hν => hp' (mem_filter.mpr ⟨mem_univ _, hinter, hν⟩))

/-- The sum of the centered alphabet at angle `π / l` is the Wenzl dimension of one box. -/
theorem sum_schurWeightAlphabet_eq_wenzlDimension {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    (∑ i, schurWeightAlphabet k (Real.pi / l) i) = (rect 1 1).wenzlDimension k l := by
  have h := eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl
    (μ := rect 1 1) (by simpa [colLen_rect] using (show 1 ≤ k from hk))
  simpa [diagramSchurPoly_eq_hsymm_of_colLen_le_one (μ := rect 1 1) (by simp [colLen_rect]),
    card_rect, hsymm_one] using h

open scoped Classical in
/-- The fundamental Wenzl dimension is the branching eigenvalue for one-box
extensions that stay in the Young alcove. -/
theorem wenzlDimension_mul_eq_sum {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) {μ : YoungDiagram}
    (hμ : μ.IsHeckeAdmissible k l) :
    (rect 1 1).wenzlDimension k l * μ.wenzlDimension k l =
      ∑ p : (μ.card + 1).Partition with
        (ofPartition p).InterlacedBy μ ∧ (ofPartition p).IsHeckeAdmissible k l,
        (ofPartition p).wenzlDimension k l := by
  have h := sum_eval_schurWeightAlphabet_diagramSchurPoly hkl hμ
  dsimp only at h
  rw [sum_schurWeightAlphabet_eq_wenzlDimension hk hkl,
    eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl
      ((isHeckeAdmissible_iff μ k l).mp hμ).1] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h]
  exact sum_congr rfl fun p hp =>
    eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl
      ((isHeckeAdmissible_iff (ofPartition p) k l).mp (mem_filter.mp hp).2.2).1

open scoped Classical in
/-- The weight of an alcove path is the sum of the weights of its one-box extensions
within the alcove at parameters `0 < k < l`. -/
theorem alcoveSchurWeight_eq_sum {k l : ℕ} (hk : 0 < k) (hkl : k < l) {μ : YoungDiagram}
    (hμ : μ.IsHeckeAdmissible k l) :
    alcoveSchurWeight k l μ =
      ∑ p : (μ.card + 1).Partition with
        (ofPartition p).InterlacedBy μ ∧ (ofPartition p).IsHeckeAdmissible k l,
        alcoveSchurWeight k l (ofPartition p) := by
  simp only [alcoveSchurWeight_def, card_ofPartition, div_eq_mul_inv]
  rw [← sum_mul, ← wenzlDimension_mul_eq_sum hk hkl.le hμ, ← div_eq_mul_inv, ← div_eq_mul_inv,
    pow_succ', mul_div_mul_left _ _ (wenzlDimension_rect_one_one_pos hkl).ne']

end TauCeti.TypeAHeckeAlgebra
