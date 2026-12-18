/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# The eigenmatrices of an association scheme

The Bose–Mesner algebra of a symmetric association scheme has, besides the adjacency matrices
`A_0, …, A_d`, a second basis of primitive idempotents `E_0, …, E_d`
(`TauCeti.IsAssocScheme.exists_isPrimitiveIdempotents`). Expanding each basis in the other gives
the eigenmatrices `P` (`TauCeti.eigenmatrix`) and `Q` (`TauCeti.dualEigenmatrix`), with entries
`P_ij = tr (A_j E_i) / tr E_i` and `Q_ij = (∑ x, ∑ y, (A_i)_xy (E_j)_xy) / v_i`.

## Main definitions

* `TauCeti.eigenmatrix`: the first eigenmatrix `P`.
* `TauCeti.dualEigenmatrix`: the second eigenmatrix `Q`.
* `TauCeti.intersectionMatrix`: the intersection matrix `L_i`, with entries `p^k_ij`.

## Main results

* `TauCeti.adjMat_eq_sum_and_eq_sum_adjMat`: the two expansions
  `A_j = ∑_i P_ij E_i` and `E_j = |X|⁻¹ ∑_i Q_ij A_i`.
* `TauCeti.eigenmatrix_mul_dualEigenmatrix`: `P Q = Q P = |X| I` and the weighted orthogonality
  relations `∑_i m_i P_ij P_ik = |X| v_j δ_jk`, with the multiplicities `m_i = tr E_i`.
* `TauCeti.charpoly_intersectionMatrix`: the characteristic polynomial of `L_j` is
  `∏_i (X - P_ij)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.2–§11.3.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.1–§3.1.
-/

public section


noncomputable section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The first eigenmatrix of an association scheme, relative to a family of primitive
idempotents. -/
def eigenmatrix (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => (adjMat rel j * E i).trace / (E i).trace

/-- The second eigenmatrix of an association scheme, relative to a family of primitive
idempotents. -/
def dualEigenmatrix (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => (∑ x, ∑ y, adjMat rel i x y * E j x y) / valency rel i

/-- The intersection matrix `L_i`, with `(L_i)_(k,j) = p^k_(i,j)`. -/
def intersectionMatrix (rel : X → X → Fin (d + 1)) (i : Fin (d + 1)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun k j => intersectionNumber rel i j k

private theorem trace_ne_zero_of_isPrimitiveIdempotents {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (i : Fin (d + 1)) : (E i).trace ≠ 0 := by
  intro htr
  apply hE.ne_zero i
  have hc : (E i)ᴴ * E i = E i := by
    rw [conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h,
      (hE.complete.idem i).eq]
  rw [← hc] at htr
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 htr

omit [DecidableEq X] in
private theorem valency_ne_zero_of_isAssocScheme {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) (i : Fin (d + 1)) : valency rel i ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := h.exists_rel_eq i
  rw [h.valency_eq_card i x, Nat.cast_ne_zero]
  exact Finset.card_ne_zero.2 ⟨y, by simp [hxy]⟩

omit [DecidableEq X] in
private theorem card_cast_ne_zero_of_isAssocScheme {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) : (Fintype.card X : ℝ) ≠ 0 := by
  exact_mod_cast h.card_ne_zero

private theorem coefficients_eq_of_isPrimitiveIdempotents {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    {c b : Fin (d + 1) → ℝ}
    (hcb : (∑ i, c i • E i) = ∑ i, b i • E i) : c = b := by
  have hi := hE.linearIndependent
  rw [Fintype.linearIndependent_iff] at hi
  have hz : (∑ i, (c i - b i) • E i) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hcb
  funext i
  exact sub_eq_zero.mp (hi (fun i => c i - b i) hz i)

/-- The two basis expansions defining the eigenmatrices. -/
theorem adjMat_eq_sum_and_eq_sum_adjMat {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    adjMat rel j = ∑ i, eigenmatrix rel E i j • E i ∧
      E j = (Fintype.card X : ℝ)⁻¹ • ∑ i, dualEigenmatrix rel E i j • adjMat rel i := by
  classical
  constructor
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hE.span_eq_bmAlgebra.symm ▸ adjMat_mem_bmAlgebra rel j)
    have hcoeff (i : Fin (d + 1)) : c i = eigenmatrix rel E i j := by
      have hmul : adjMat rel j * E i = c i • E i := by
        rw [← hc, Finset.sum_mul]
        simp [hE.complete.toOrthogonalIdempotents.mul_eq]
      have htr := congrArg Matrix.trace hmul
      change c i = (adjMat rel j * E i).trace / (E i).trace
      apply (eq_div_iff (trace_ne_zero_of_isPrimitiveIdempotents h hE i)).2
      simpa [Matrix.trace_smul, smul_eq_mul] using htr.symm
    rw [← hc]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
  · obtain ⟨b, hb⟩ := (mem_bmAlgebra_iff_exists_sum rel).1 (hE.mem_bmAlgebra j)
    have hbentry (x y : X) : E j x y = b (rel x y) := by
      have he := congrFun (congrFun hb x) y
      simpa [sum_smul_adjMat] using he.symm
    have hsum (i : Fin (d + 1)) :
        (∑ x, ∑ y, adjMat rel i x y * E j x y) =
          ((Fintype.card X : ℝ) * valency rel i) * b i := by
      calc
        _ = ∑ x, ∑ y, adjMat rel i x y * b i := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          by_cases hxy : rel x y = i <;> simp [adjMat_apply, hbentry, hxy]
        _ = _ := by
          simp_rw [← Finset.sum_mul, h.sum_adjMat_apply_eq_valency]
          simp [mul_assoc]
    have hcoeff (i : Fin (d + 1)) : b i =
        (Fintype.card X : ℝ)⁻¹ * dualEigenmatrix rel E i j := by
      have hQ : dualEigenmatrix rel E i j = (Fintype.card X : ℝ) * b i := by
        change (∑ x, ∑ y, adjMat rel i x y * E j x y) / valency rel i = _
        rw [hsum i]
        apply (div_eq_iff (valency_ne_zero_of_isAssocScheme h i)).2
        ring
      rw [hQ]
      field_simp [card_cast_ne_zero_of_isAssocScheme h]
    rw [← hb, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, hcoeff i]

private theorem adjMat_mul_idempotent {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (j i : Fin (d + 1)) : adjMat rel j * E i = eigenmatrix rel E i j • E i := by
  rw [(adjMat_eq_sum_and_eq_sum_adjMat h hE j).1, Finset.sum_mul]
  simp [hE.complete.toOrthogonalIdempotents.mul_eq]

private theorem trace_adjMat_mul_idempotent {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j i : Fin (d + 1)) :
    (adjMat rel j * E i).trace = valency rel j * dualEigenmatrix rel E j i := by
  have hsymm (x y : X) : E i y x = E i x y := by
    have ht := congrArg (fun M : Matrix X X ℝ => M y x) (hE.transpose_eq_self h i)
    simpa using ht.symm
  change (adjMat rel j * E i).trace = valency rel j *
    ((∑ x, ∑ y, adjMat rel j x y * E i x y) / valency rel j)
  calc
    _ = ∑ x, ∑ y, adjMat rel j x y * E i x y := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [hsymm]
    _ = _ := by
      field_simp [valency_ne_zero_of_isAssocScheme h j]

private theorem trace_mul_eigenmatrix {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    (E i).trace * eigenmatrix rel E i j = valency rel j * dualEigenmatrix rel E j i := by
  change (E i).trace * ((adjMat rel j * E i).trace / (E i).trace) = _
  rw [trace_adjMat_mul_idempotent h hE j i]
  field_simp [trace_ne_zero_of_isPrimitiveIdempotents h hE i]

private theorem eigenmatrix_mul_dualEigenmatrix_left {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    eigenmatrix rel E * dualEigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  classical
  have hcard := card_cast_ne_zero_of_isAssocScheme h
  ext k j
  have hscale := congrArg (fun M : Matrix X X ℝ => (Fintype.card X : ℝ) • M)
    (adjMat_eq_sum_and_eq_sum_adjMat h hE j).2
  have hEj : (∑ i, dualEigenmatrix rel E i j • adjMat rel i) =
      (Fintype.card X : ℝ) • E j := by
    have hs := hscale.symm
    simpa [smul_smul, hcard] using hs
  have hsum : (∑ l, (∑ i, eigenmatrix rel E l i * dualEigenmatrix rel E i j) • E l) =
      (Fintype.card X : ℝ) • E j := by
    calc
      _ = ∑ i, dualEigenmatrix rel E i j •
          (∑ l, eigenmatrix rel E l i • E l) := by
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_comm]
      _ = ∑ i, dualEigenmatrix rel E i j • adjMat rel i := by
        simp_rw [← (adjMat_eq_sum_and_eq_sum_adjMat h hE _).1]
      _ = _ := hEj
  have hc := coefficients_eq_of_isPrimitiveIdempotents hE
    (c := fun l => ∑ i, eigenmatrix rel E l i * dualEigenmatrix rel E i j)
    (b := fun l => if l = j then (Fintype.card X : ℝ) else 0) (by simpa using hsum)
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
    congrFun hc k

omit [DecidableEq X] in
private theorem dualEigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hPQ : eigenmatrix rel E * dualEigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) :
    dualEigenmatrix rel E * eigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  have hcard := card_cast_ne_zero_of_isAssocScheme h
  have hleft : ((Fintype.card X : ℝ)⁻¹ • eigenmatrix rel E) * dualEigenmatrix rel E = 1 := by
    rw [smul_mul_assoc, hPQ, smul_smul]
    simp [hcard]
  have hright := (mul_eq_one_comm).mp hleft
  calc
    dualEigenmatrix rel E * eigenmatrix rel E = (Fintype.card X : ℝ) •
        ((Fintype.card X : ℝ)⁻¹ • (dualEigenmatrix rel E * eigenmatrix rel E)) := by
      simp [smul_smul, hcard]
    _ = (Fintype.card X : ℝ) •
        (dualEigenmatrix rel E * ((Fintype.card X : ℝ)⁻¹ • eigenmatrix rel E)) := by
      rw [mul_smul_comm]
    _ = _ := by rw [hright]

private theorem sum_trace_mul_eigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E)
    (hQP : dualEigenmatrix rel E * eigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (j k : Fin (d + 1)) :
    ∑ i, (E i).trace * eigenmatrix rel E i j * eigenmatrix rel E i k =
      if j = k then (Fintype.card X : ℝ) * valency rel j else 0 := by
  classical
  have hjk := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M j k) hQP
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hjk
  calc
    (∑ i, (E i).trace * eigenmatrix rel E i j * eigenmatrix rel E i k) =
        ∑ i, valency rel j * (dualEigenmatrix rel E j i * eigenmatrix rel E i k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [trace_mul_eigenmatrix h hE i j, mul_assoc]
    _ = valency rel j * ∑ i, dualEigenmatrix rel E j i * eigenmatrix rel E i k := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [hjk]
      by_cases hjk' : j = k <;> simp [hjk', mul_comm]

/-- The two eigenmatrices are inverse up to `|X|`, and satisfy the first orthogonality
relation. -/
theorem eigenmatrix_mul_dualEigenmatrix {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) :
    eigenmatrix rel E * dualEigenmatrix rel E = (Fintype.card X : ℝ) • 1 ∧
      dualEigenmatrix rel E * eigenmatrix rel E = (Fintype.card X : ℝ) • 1 ∧
      ∀ j k, ∑ i, (E i).trace * eigenmatrix rel E i j * eigenmatrix rel E i k =
        if j = k then (Fintype.card X : ℝ) * valency rel j else 0 := by
  have hPQ := eigenmatrix_mul_dualEigenmatrix_left h hE
  have hQP := dualEigenmatrix_mul_eigenmatrix h hPQ
  exact ⟨hPQ, hQP, sum_trace_mul_eigenmatrix_mul_eigenmatrix h hE hQP⟩

private theorem eigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    eigenmatrix rel E i j * eigenmatrix rel E i k =
      ∑ l, intersectionNumber rel j k l * eigenmatrix rel E i l := by
  have h₁ : adjMat rel j * adjMat rel k * E i =
      (eigenmatrix rel E i j * eigenmatrix rel E i k) • E i := by
    rw [Matrix.mul_assoc, adjMat_mul_idempotent h hE k i, mul_smul_comm,
      adjMat_mul_idempotent h hE j i, smul_smul, mul_comm]
  have h₂ : adjMat rel j * adjMat rel k * E i =
      (∑ l, intersectionNumber rel j k l * eigenmatrix rel E i l) • E i := by
    rw [h.adjMat_mul_adjMat, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_mul_assoc, adjMat_mul_idempotent h hE l i, smul_smul]
  exact smul_left_injective ℝ (hE.ne_zero i) (h₁.symm.trans h₂)

private theorem eigenmatrix_mul_intersectionMatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    eigenmatrix rel E * intersectionMatrix rel j =
      Matrix.diagonal (fun i => eigenmatrix rel E i j) * eigenmatrix rel E := by
  ext i k
  simp only [Matrix.mul_apply, intersectionMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  simpa [mul_comm] using (eigenmatrix_mul_eigenmatrix h hE i j k).symm

/-- The characteristic polynomial of an intersection matrix is the product of the linear factors
given by the corresponding column of the first eigenmatrix. -/
theorem charpoly_intersectionMatrix {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    (intersectionMatrix rel j).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (eigenmatrix rel E i j)) := by
  classical
  let P := eigenmatrix rel E
  let Q := dualEigenmatrix rel E
  let L := intersectionMatrix rel j
  let D := Matrix.diagonal (fun i => eigenmatrix rel E i j)
  have hcard := card_cast_ne_zero_of_isAssocScheme h
  have hPQ := (eigenmatrix_mul_dualEigenmatrix h hE).1
  have hQP := (eigenmatrix_mul_dualEigenmatrix h hE).2.1
  have hPright : P * ((Fintype.card X : ℝ)⁻¹ • Q) = 1 := by
    dsimp [P, Q]
    rw [mul_smul_comm, hPQ, smul_smul]
    simp [hcard]
  have hQleft : (Fintype.card X : ℝ)⁻¹ • Q * P = 1 := by
    dsimp [P, Q]
    rw [smul_mul_assoc, hQP, smul_smul]
    simp [hcard]
  let U : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)ˣ :=
    { val := P
      inv := (Fintype.card X : ℝ)⁻¹ • Q
      val_inv := hPright
      inv_val := hQleft }
  have hPinv : P⁻¹ = (Fintype.card X : ℝ)⁻¹ • Q := Matrix.inv_eq_right_inv hPright
  have hPL : P * L = D * P := eigenmatrix_mul_intersectionMatrix h hE j
  have hsim : P * L * P⁻¹ = D := by
    rw [hPL, hPinv, Matrix.mul_assoc, hPright, Matrix.mul_one]
  have hcon := Matrix.charpoly_units_conj U L
  change (P * L * P⁻¹).charpoly = L.charpoly at hcon
  rw [hsim] at hcon
  change L.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenmatrix rel E i j))
  rw [← hcon]
  exact Matrix.charpoly_diagonal _

end TauCeti
