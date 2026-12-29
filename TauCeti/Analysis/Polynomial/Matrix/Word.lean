/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.WordInterpolation
public import TauCeti.Analysis.Polynomial.Matrix.Flow

import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Polynomial coordinates along words of powers

For a fixed number of factors, the coordinates of a product of equal
natural powers are polynomials in the exponent. The degree bound is
uniform over all factors and all right translates.
-/

public section

open Set Polynomial

open TauCeti TauCeti.Polynomial

namespace TauCeti

variable {G ι J : Type*} [Group G]

variable [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G}
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hn

private theorem exists_power_matrix_path (u : U) :
    ∃ M : ℝ → Matrix ι ι ℝ,
      IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ Function.uncurry (M t)) ∧
      ∀ n : ℕ, M n = (ρ (u ^ n).val).val := by
  let P (i j : ι) := newtonPolyPow (Fintype.card ι) (ρ u.val).val
    (Matrix.entryAddMonoidHom ℝ i j)
  refine ⟨fun t ↦ Matrix.of fun i j ↦ (P i j).eval t, ⟨fun ij ↦
    ⟨P ij.1 ij.2, natDegree_newtonPolyPow_le _ _ _, fun _ ↦ rfl⟩⟩, fun n ↦ ?_⟩
  ext i j
  simp only [Matrix.of_apply, Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
  exact eval_newtonPolyPow_natCast (Matrix.pow_card_eq_zero_of_isNilpotent (hn _ u.property))
    (Matrix.entryAddMonoidHom ℝ i j) n

private theorem exists_word_matrix_path (l : List U) (g : G) :
    ∃ M : ℝ → Matrix ι ι ℝ,
      IsPolynomialPath (l.length * (Fintype.card ι - 1)) (fun t ↦ Function.uncurry (M t)) ∧
      ∀ n : ℕ, M n = (ρ ((l.map (· ^ n)).prod.val * g)).val := by
  induction l with
  | nil =>
    simp only [List.length_nil, zero_mul]
    exact ⟨fun _ ↦ (ρ g).val, IsPolynomialPath.const _, fun _ ↦ by simp⟩
  | cons u l ih =>
    obtain ⟨M, hm, he⟩ := ih
    obtain ⟨A, ha, ha'⟩ := exists_power_matrix_path hn u
    rw [List.length_cons, Nat.succ_mul, add_comm]
    refine ⟨fun t ↦ A t * M t, ha.matrix_mul hm, fun n ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, mul_assoc, map_mul,
      Units.val_mul, ha', he]

/-- If the image of `U` consists of unipotent matrices, the matrix entries of a right
translate of a product of `k` powers are polynomials in the common exponent.
For each `k`, one degree bound applies to all choices of factors and right translates. -/
theorem polynomialWordPaths_matrixCoordinates : PolynomialWordPaths U (matrixCoordinates ρ) := by
  apply polynomialWordPaths_iff.mpr
  intro k
  -- Each of the `k` factors contributes at most the matrix size minus one to this bound.
  refine ⟨k * (Fintype.card ι - 1), fun x g ↦ ?_⟩
  obtain ⟨M, hm, he⟩ := exists_word_matrix_path hn (List.ofFn x) g
  rw [List.length_ofFn] at hm
  refine ⟨fun t ↦ Function.uncurry (M t), hm, fun n ↦ ?_⟩
  simp only [he, List.map_ofFn, Function.comp_def, matrixCoordinates_def]

omit hn in
/-- Composition with a finite family of polynomials preserves the polynomial word
path property. For each `k`, one degree bound applies to the whole family and all
choices of the `k` factors and the right translate. -/
theorem PolynomialWordPaths.eval {q : G → J → ℝ} (h : PolynomialWordPaths U q)
    {κ : Type*} [Finite κ] (p : κ → MvPolynomial J ℝ) :
    PolynomialWordPaths U (fun g i ↦ MvPolynomial.eval (q g) (p i)) := by
  apply polynomialWordPaths_iff.mpr
  intro k
  obtain ⟨d, hd⟩ := polynomialWordPaths_iff.mp h k
  -- For the witness, multiply the old bound by each total degree and take the maximum.
  let e (i : κ) := (p i).totalDegree * d
  let := Fintype.ofFinite κ
  refine ⟨Finset.univ.sup e, fun x g ↦ ?_⟩
  obtain ⟨P, hp, hs⟩ := hd x g
  refine ⟨fun t i ↦ MvPolynomial.eval (P t) (p i), ⟨fun i ↦ ?_⟩,
    fun n ↦ by simp only [hs]⟩
  obtain ⟨p', hdeg, hval⟩ := hp.exists_polynomial_mvPolynomial_eval (p i)
  exact ⟨p', hdeg.trans (Finset.le_sup (f := e) (Finset.mem_univ i)), hval⟩

end TauCeti
