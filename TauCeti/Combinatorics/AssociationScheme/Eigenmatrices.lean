/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

The intersection matrix `L_i`, with entries `p^k_(i,j)`, is defined in
`TauCeti/Combinatorics/AssociationScheme/Basic.lean` next to the intersection numbers.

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
idempotents: `P_ij = tr (A_j E_i) / tr E_i`, the eigenvalue of `A_j` on the column space of
`E_i`. -/
def eigenmatrix (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => (adjMat rel j * E i).trace / (E i).trace

omit [DecidableEq X] in
/-- The entries of the first eigenmatrix are `P_ij = tr (A_j E_i) / tr E_i`. -/
@[simp]
theorem eigenmatrix_apply (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j : Fin (d + 1)) :
    eigenmatrix rel E i j = (adjMat rel j * E i).trace / (E i).trace :=
  (rfl)

/-- The second eigenmatrix of an association scheme, relative to a family of primitive
idempotents: `Q_ij = (∑ x, ∑ y, (A_i)_xy (E_j)_xy) / v_i`, which is `|X|` times the common
value of `E_j` on the pairs of class `i`. -/
def dualEigenmatrix (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => (∑ x, ∑ y, adjMat rel i x y * E j x y) / valency rel i

omit [DecidableEq X] in
/-- The entries of the second eigenmatrix are
`Q_ij = (∑ x, ∑ y, (A_i)_xy (E_j)_xy) / v_i`. -/
@[simp]
theorem dualEigenmatrix_apply (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j : Fin (d + 1)) :
    dualEigenmatrix rel E i j = (∑ x, ∑ y, adjMat rel i x y * E j x y) / valency rel i :=
  (rfl)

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
      rw [eigenmatrix_apply]
      apply (eq_div_iff (hE.trace_ne_zero h i)).2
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
        rw [dualEigenmatrix_apply, hsum i]
        apply (div_eq_iff (h.valency_ne_zero i)).2
        ring
      rw [hQ]
      have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
      field_simp [hcard]
    rw [← hb, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, hcoeff i]

/-- The adjacency matrix `A_j` acts on the primitive idempotent `E_i` by the eigenvalue
`P_ij`: `A_j E_i = P_ij E_i`. -/
theorem adjMat_mul_eq_eigenmatrix_smul {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (j i : Fin (d + 1)) : adjMat rel j * E i = eigenmatrix rel E i j • E i := by
  rw [(adjMat_eq_sum_and_eq_sum_adjMat h hE j).1, Finset.sum_mul]
  simp [hE.complete.toOrthogonalIdempotents.mul_eq]

/-- The trace identity `tr (A_j E_i) = v_j Q_ji`. -/
theorem trace_adjMat_mul_idempotent {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j i : Fin (d + 1)) :
    (adjMat rel j * E i).trace = valency rel j * dualEigenmatrix rel E j i := by
  rw [dualEigenmatrix_apply, mul_div_cancel₀ _ (h.valency_ne_zero j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hE.apply_symm h i]

/-- The relation `m_i P_ij = v_j Q_ji` between the two eigenmatrices and the multiplicities
`m_i = tr E_i`. -/
theorem trace_mul_eigenmatrix {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    (E i).trace * eigenmatrix rel E i j = valency rel j * dualEigenmatrix rel E j i := by
  rw [eigenmatrix_apply, trace_adjMat_mul_idempotent h hE j i]
  field_simp [hE.trace_ne_zero h i]

/-- The boundary values of the second eigenmatrix: `Q_i0 = 1`. -/
theorem dualEigenmatrix_apply_zero_right {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : dualEigenmatrix rel E i 0 = 1 := by
  rw [dualEigenmatrix_apply, div_eq_iff (h.valency_ne_zero i), one_mul, hE.apply_zero]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  calc
    ∑ x, ∑ y, adjMat rel i x y * (Fintype.card X : ℝ)⁻¹ =
        (Fintype.card X : ℝ)⁻¹ * ∑ x, ∑ y, adjMat rel i x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ _x, valency rel i := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact h.sum_adjMat_apply_eq_valency i x
    _ = (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) * valency rel i) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = valency rel i := by field_simp

omit [DecidableEq X] in
/-- The boundary values of the second eigenmatrix: `Q_0j = m_j = tr E_j`. -/
theorem dualEigenmatrix_apply_zero_left {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (j : Fin (d + 1)) :
    dualEigenmatrix rel E 0 j = (E j).trace := by
  rw [dualEigenmatrix_apply, h.valency_zero, div_one]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · simp [adjMat_apply, h.rel_self]
  · intro y _ hyx
    have hxy : rel x y ≠ 0 := fun h0 => hyx ((h.rel_eq_zero_iff x y).mp h0).symm
    simp [adjMat_apply, hxy]
  · simp

/-- The boundary values of the first eigenmatrix: `P_i0 = 1`. -/
theorem eigenmatrix_apply_zero_right {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : eigenmatrix rel E i 0 = 1 := by
  rw [eigenmatrix_apply, h.adjMat_zero, one_mul, div_self (hE.trace_ne_zero h i)]

/-- The boundary values of the first eigenmatrix: `P_0j = v_j`. -/
theorem eigenmatrix_apply_zero_left {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (j : Fin (d + 1)) : eigenmatrix rel E 0 j = valency rel j := by
  have h0 := trace_mul_eigenmatrix (rel := rel) h hE 0 j
  rw [hE.trace_apply_zero, one_mul, dualEigenmatrix_apply_zero_right h hE j, mul_one] at h0
  exact h0

/-- The first orthogonality relation in matrix form: `P Q = |X| • 1`. -/
theorem eigenmatrix_mul_dualEigenmatrix_left {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    eigenmatrix rel E * dualEigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  classical
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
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
  have hc := funext fun l => hE.linearIndependent.eq_coords_of_eq
    (f := fun l => ∑ i, eigenmatrix rel E l i * dualEigenmatrix rel E i j)
    (g := fun l => if l = j then (Fintype.card X : ℝ) else 0)
    (by simpa [Finset.sum_smul] using hsum) l
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
    congrFun hc k

/-- The scaled inverse identity `P (|X|⁻¹ • Q) = 1`. -/
theorem eigenmatrix_mul_inv_card_smul_dualEigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    eigenmatrix rel E * ((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E) = 1 := by
  rw [mul_smul_comm, eigenmatrix_mul_dualEigenmatrix_left h hE, smul_smul]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  simp [hcard]

/-- The scaled inverse identity `(|X|⁻¹ • Q) P = 1`. -/
theorem inv_card_smul_dualEigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    ((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E) * eigenmatrix rel E = 1 :=
  (mul_eq_one_comm).mp (eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE)

/-- The second orthogonality relation in matrix form: `Q P = |X| • 1`. -/
theorem dualEigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    dualEigenmatrix rel E * eigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  have hleft := inv_card_smul_dualEigenmatrix_mul_eigenmatrix h hE
  calc
    dualEigenmatrix rel E * eigenmatrix rel E = (Fintype.card X : ℝ) •
        ((Fintype.card X : ℝ)⁻¹ • (dualEigenmatrix rel E * eigenmatrix rel E)) := by
      simp [smul_smul, hcard]
    _ = (Fintype.card X : ℝ) •
        (((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E) * eigenmatrix rel E) := by
      rw [smul_mul_assoc]
    _ = _ := by rw [hleft]

/-- The weighted orthogonality relations `∑_i m_i P_ij P_ik = |X| v_j δ_jk`. -/
theorem sum_trace_mul_eigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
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
  have hQP := dualEigenmatrix_mul_eigenmatrix h hE
  exact ⟨hPQ, hQP, sum_trace_mul_eigenmatrix_mul_eigenmatrix h hE hQP⟩

/-- The spectral identity `P_ij P_ik = ∑_l p^l_(j,k) P_il`. -/
theorem eigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    eigenmatrix rel E i j * eigenmatrix rel E i k =
      ∑ l, intersectionNumber rel j k l * eigenmatrix rel E i l := by
  have h₁ : adjMat rel j * adjMat rel k * E i =
      (eigenmatrix rel E i j * eigenmatrix rel E i k) • E i := by
    rw [Matrix.mul_assoc, adjMat_mul_eq_eigenmatrix_smul h hE k i, mul_smul_comm,
      adjMat_mul_eq_eigenmatrix_smul h hE j i, smul_smul, mul_comm]
  have h₂ : adjMat rel j * adjMat rel k * E i =
      (∑ l, intersectionNumber rel j k l * eigenmatrix rel E i l) • E i := by
    rw [h.adjMat_mul_adjMat, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_mul_assoc, adjMat_mul_eq_eigenmatrix_smul h hE l i, smul_smul]
  exact smul_left_injective ℝ (hE.ne_zero i) (h₁.symm.trans h₂)

/-- The matrix form of the spectral identity: `P L_j = diag(P_·j) P`. -/
theorem eigenmatrix_mul_intersectionMatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    eigenmatrix rel E * intersectionMatrix rel j =
      Matrix.diagonal (fun i => eigenmatrix rel E i j) * eigenmatrix rel E := by
  ext i k
  simp only [Matrix.mul_apply, intersectionMatrix_apply, Matrix.diagonal_apply]
  simpa [mul_comm] using (eigenmatrix_mul_eigenmatrix h hE i j k).symm

/-- The characteristic polynomial of an intersection matrix is the product of the linear factors
given by the corresponding column of the first eigenmatrix. -/
theorem charpoly_intersectionMatrix {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    (intersectionMatrix rel j).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (eigenmatrix rel E i j)) := by
  classical
  let U : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)ˣ :=
    Units.mkOfMulEqOne (eigenmatrix rel E)
      ((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E)
      (eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE)
  have hUval : (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = eigenmatrix rel E :=
    Units.val_mkOfMulEqOne _
  have hPinv : (eigenmatrix rel E)⁻¹ = (Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E :=
    Matrix.inv_eq_right_inv (eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE)
  have hsim : eigenmatrix rel E * intersectionMatrix rel j * (eigenmatrix rel E)⁻¹ =
      Matrix.diagonal (fun i => eigenmatrix rel E i j) := by
    rw [eigenmatrix_mul_intersectionMatrix h hE j, Matrix.mul_assoc, hPinv,
      eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE, Matrix.mul_one]
  have hcon := Matrix.charpoly_units_conj U (intersectionMatrix rel j)
  rw [← hcon, hUval, hsim, Matrix.charpoly_diagonal]

end TauCeti
