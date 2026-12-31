/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.Computability.AlgebraicCircuit.Valiant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resolvent
import TauCeti.Computability.AlgebraicCircuit.Extension
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
# The determinant family is in VP

`TauCeti.computes_det_and_detFamily_mem_VP` gives a circuit with `4 * (n + 1) ^ 4` gates for
the generic determinant over any commutative ring and proves membership of the row-major
determinant family in Valiant's class VP.

We compute all coefficients of `det (1 - X A)` together. Write `c k` for the coefficient of
degree `k` and `v k` for the corresponding coefficient of column `j` of the adjugate. Then
`v 0` is the unit vector at `j` and `v (k + 1) = A *ᵥ v k + c (k + 1) • v 0`. Recursion on
the matrix with row and column `j` deleted supplies the diagonal entries `v k j`. Thus each
matrix-vector product gives all the off-diagonal entries of the next vector and, by subtraction
from the known diagonal entry, the next coefficient. We use the Fredholm resolvent formula
`Matrix.coeff_adjugate_one_sub_X_smul_apply` and its one-step recurrence.

At dimension `m`, we perform `m` steps costing `2m² + 3` gates each. The matrix entries and
the constants zero and one are shared across all dimensions. A final multiplication by
`(-1) ^ n` recovers the determinant from `c n`.

## References

* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1
  (2024), Proposition 2.17, for the quartic circuit bound.
-/

public section

noncomputable section

namespace TauCeti.Circuit

open Polynomial

variable {V R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- Given the diagonal of the chosen column in every degree, compute the coefficients through
degree `k` while retaining the current column for the next step. -/
private theorem exists_extend_column (c : Circuit V R s) (A : Matrix ι ι (MvPolynomial V R))
    (j : ι) (hA : ∀ i t, A i t ∈ Set.range c.val)
    (hd : ∀ k, (A.submatrix ((↑) : {i // i ≠ j} → ι) (↑)).charpolyRev.coeff k ∈
      Set.range c.val) (k : ℕ) :
    ∃ d : Circuit V R (s + k * (Fintype.card ι * (Fintype.card ι * 2) + 3)),
      Set.range c.val ⊆ Set.range d.val ∧
      (∀ l ≤ k, A.charpolyRev.coeff l ∈ Set.range d.val) ∧
      ∀ i, ((1 - (X : (MvPolynomial V R)[X]) • A.map C).adjugate i j).coeff k ∈
        Set.range d.val := by
  -- The smaller matrix supplies both constants, even when it has size zero.
  have ho : 1 ∈ Set.range c.val := by simpa using hd 0
  have hz : 0 ∈ Set.range c.val := by
    simpa only [Matrix.coeff_charpolyRev_eq_zero _ (Nat.lt_succ_self _)] using
      hd (Fintype.card {i : ι // i ≠ j} + 1)
  rw [Matrix.charpolyRev_submatrix_ne] at hd
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    refine ⟨c, subset_rfl, fun l hl ↦ ?_, fun i ↦ ?_⟩
    · simpa [Nat.eq_zero_of_le_zero hl] using ho
    · rw [Matrix.coeff_adjugate_one_sub_X_smul_apply]
      by_cases hij : i = j
      · simpa [hij] using ho
      · simpa [Matrix.one_apply, hij] using hz
  | succ k ih =>
    obtain ⟨d, hcd, hc, hv⟩ := ih
    let v := fun i ↦ ((1 - (X : (MvPolynomial V R)[X]) • A.map C).adjugate i j).coeff k
    let w := fun i ↦ ∑ t, A i t * v t
    obtain ⟨e, hde, hw⟩ := d.exists_extend_family w (Fintype.card ι * 2) fun i {_} b hdb ↦ by
      simpa only [Finset.card_univ, w] using
        b.exists_extend_sum_mul Finset.univ (A i) v (hdb (hcd hz))
          (fun t _ ↦ hdb (hcd (hA i t))) (fun t _ ↦ hdb (hv t))
    have hce := hcd.trans hde
    obtain ⟨f, hef, hsub⟩ := e.exists_extend_sub (hce (hd (k + 1))) (hw j)
    rw [Nat.succ_mul, ← add_assoc, ← add_assoc]
    refine ⟨f, hce.trans hef, fun l hl ↦ ?_, fun i ↦ ?_⟩
    · rcases Nat.eq_or_lt_of_le hl with rfl | hlt
      · simpa [Matrix.coeff_adjugate_one_sub_X_smul_succ_apply, w, v] using hsub
      · exact hef (hde (hc l (Nat.le_of_lt_succ hlt)))
    · by_cases hij : i = j
      · subst i
        exact hef (hce (hd _))
      · rw [Matrix.coeff_adjugate_one_sub_X_smul_succ_apply, ite_eq_right hij, zero_add]
        exact hef (hw i)

/-- From a circuit containing the entries of `A`, zero and one, compute all coefficients of
`det (1 - X A)` with at most `2n⁴ + 3n²` additional gates, where `n` is the matrix size. -/
theorem exists_extend_coeff_charpolyRev (c : Circuit V R s) (A : Matrix ι ι (MvPolynomial V R))
    (hz : 0 ∈ Set.range c.val) (ho : 1 ∈ Set.range c.val)
    (hA : ∀ i j, A i j ∈ Set.range c.val) :
    ∃ d : Circuit V R (s + (2 * Fintype.card ι ^ 4 + 3 * Fintype.card ι ^ 2)),
      Set.range c.val ⊆ Set.range d.val ∧ ∀ k, A.charpolyRev.coeff k ∈ Set.range d.val := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    refine ⟨c, subset_rfl, fun k ↦ ?_⟩
    cases k with
    | zero => rwa [Matrix.coeff_charpolyRev_zero]
    | succ k => rwa [Matrix.coeff_charpolyRev_eq_zero _ (by omega)]
  | succ n ih =>
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hn ▸ Nat.succ_pos n : 0 < Fintype.card ι)
    have hcard : Fintype.card {i : ι // i ≠ j} = n := by
      rw [Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq, hn, Nat.add_sub_cancel]
    obtain ⟨b, hcb, hb⟩ := ih (A.submatrix ((↑) : {i // i ≠ j} → ι) (↑))
      (fun i t ↦ hA i t) hcard
    obtain ⟨d, hbd, hc, -⟩ :=
      b.exists_extend_column A j (fun i t ↦ hcb (hA i t)) hb (n + 1)
    have hsize : s + (2 * n ^ 4 + 3 * n ^ 2) +
        (n + 1) * (Fintype.card ι * (Fintype.card ι * 2) + 3) ≤
        s + (2 * (n + 1) ^ 4 + 3 * (n + 1) ^ 2) := by
      rw [hn]
      ring_nf
      omega
    obtain ⟨e, he⟩ := d.exists_val_castLE hsize
    have hde : Set.range d.val ⊆ Set.range e.val := by
      rintro _ ⟨k, rfl⟩
      exact ⟨_, he k⟩
    refine ⟨e, (hcb.trans hbd).trans hde, fun k ↦ hde ?_⟩
    by_cases hk : k ≤ n + 1
    · exact hc k hk
    · rw [Matrix.coeff_charpolyRev_eq_zero _ (by omega)]
      exact hbd (hcb hz)

end TauCeti.Circuit

open MvPolynomial

open TauCeti in
/-- The determinant of a matrix of variables and constants has an arithmetic circuit of
size `2n⁴ + 4n² + 4`, including input gates. -/
theorem Matrix.computes_det_of_isProjEntry {V R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι (MvPolynomial V R)) (hA : ∀ i j, IsProjEntry (A i j)) :
    Computes A.det (2 * Fintype.card ι ^ 4 + 4 * Fintype.card ι ^ 2 + 4) := by
  obtain ⟨c, hc⟩ := computesAll_iff.mp (computesAll_of_isProjEntry
    (f := fun p : ι × ι ↦ A p.fst p.snd) fun p ↦ hA _ _)
  let z := c.snoc (.const 0)
  let b := z.snoc (.const 1)
  have hcb : Set.range c.val ⊆ Set.range b.val :=
    (c.range_val_subset_range_val_snoc _).trans (z.range_val_subset_range_val_snoc _)
  obtain ⟨d, -, hd⟩ := b.exists_extend_coeff_charpolyRev A
    ⟨(Fin.last _).castSucc, by simp [b, z]⟩ ⟨Fin.last _, by simp [b]⟩
    (fun i j ↦ hcb (hc (i, j)))
  have hcoeff := computes_iff.mpr ⟨d, hd (Fintype.card ι)⟩
  have hdet := (computes_C ((-1 : R) ^ Fintype.card ι)).mul hcoeff
  simp [Matrix.coeff_charpolyRev_card, ← mul_assoc, ← mul_pow] at hdet
  exact hdet.mono (le_of_eq (by ring))

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The determinant of the generic square matrix of each size, with variables numbered
in row-major order. -/
@[expose]
def detFamily : PolyFamily R where
  nvars n := n * n
  poly n := rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).det

@[simp]
theorem detFamily_nvars (n : ℕ) : (detFamily R).nvars n = n * n :=
  rfl

@[simp]
theorem detFamily_poly (n : ℕ) :
    (detFamily R).poly n = rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).det :=
  rfl

/-- The generic determinant is computed with `4 * (n + 1) ^ 4` gates over every commutative
ring, and the determinant family belongs to VP. -/
theorem computes_det_and_detFamily_mem_VP :
    (∀ n : ℕ, Computes (Matrix.mvPolynomialX (Fin n) (Fin n) R).det (4 * (n + 1) ^ 4)) ∧
      detFamily R ∈ VP R := by
  have h (n : ℕ) : Computes (Matrix.mvPolynomialX (Fin n) (Fin n) R).det (4 * (n + 1) ^ 4) := by
    refine (Matrix.computes_det_of_isProjEntry _ (fun i j ↦ by simp)).mono ?_
    rw [Fintype.card_fin]
    ring_nf
    omega
  refine ⟨h, mem_VP_iff.mpr ⟨4 * (Polynomial.X + 1) ^ 4, fun n ↦ ?_⟩⟩
  simp only [detFamily_nvars, detFamily_poly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine ⟨?_, (totalDegree_rename_le _ _).trans ?_, ?_⟩
  · ring_nf
    omega
  · refine (totalDegree_det_le (d := 1) fun i j ↦ ?_).trans ?_
    · rw [Matrix.mvPolynomialX_apply]
      exact totalDegree_X_le _
    · rw [Fintype.card_fin]
      ring_nf
      omega
  · rw [rename_eq_aeval]
    exact (h n).aeval fun _ ↦ isProjEntry_X _

end TauCeti
