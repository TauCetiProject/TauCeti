/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.AssociationScheme.Delsarte
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Schrijver's semidefinite form of Delsarte's linear-programming bound

For a symmetric association scheme, a family of primitive idempotents and a set `R` of classes,
this file proves that Schrijver's variant `ϑ′` of the theta function of the class graph
`classGraph rel R` is the maximum of Delsarte's linear program and that both the semidefinite
program and the linear program attain their optima.

## Main definitions

* `TauCeti.thetaPrime`: Schrijver's variant `ϑ′`, the supremum of the entry sum of positive
  semidefinite matrices of trace one, vanishing on the edges, with nonnegative entries.
* `TauCeti.IsDelsarteFeasible`: feasibility for Delsarte's linear program in the scheme.

## Main results

* `TauCeti.isGreatest_thetaPrime_classGraph`: `ϑ′` of the class graph is the greatest value of
  Delsarte's linear program, and both programs attain it.

## References

* C. Bachoc, D. C. Gijswijt, A. Schrijver and F. Vallentin, *Invariant semidefinite programs*,
  arXiv:1007.2905, §4.1.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, Theorem 3.2.1.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  Theorem 7.1.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

/-- Schrijver's variant `ϑ′` of the theta function: the supremum of the sum of the entries of
entrywise nonnegative positive semidefinite real matrices `B` with trace `1` and `B i j = 0`
whenever `i` and `j` are adjacent. -/
def thetaPrime {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
    (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s}

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The feasible points of Delsarte's linear program for a set `R` of classes: `a 0 = 1`, all
entries `a i ≥ 0`, `a i = 0` for the nonzero classes of `R`, and `(aQ)_j ≥ 0` for every `j`, where
`Q` is the second eigenmatrix. -/
def IsDelsarteFeasible (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) (R : Finset (Fin (d + 1)))
    (a : Fin (d + 1) → ℝ) : Prop :=
  a 0 = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i ∈ R, i ≠ 0 → a i = 0) ∧
    ∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j

/-- The matrix attached to a vector `a` in the proof of Schrijver's theorem:
`B = |X|⁻¹ ∑_i (a_i / v_i) A_i`. -/
private def delsarteMatrix (rel : X → X → Fin (d + 1)) (a : Fin (d + 1) → ℝ) :
    Matrix X X ℝ :=
  (Fintype.card X : ℝ)⁻¹ • ∑ i, (a i / valency rel i) • adjMat rel i

omit [DecidableEq X] in
/-- A constant factor can be pulled out of a double sum. -/
private theorem sum_sum_const_mul (c : ℝ) (F : X → X → ℝ) :
    ∑ x, ∑ y, c * F x y = c * ∑ x, ∑ y, F x y := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

omit [DecidableEq X] in
/-- A sum over classes can be moved inside a double sum over pairs. -/
private theorem sum_sum_smul_eq (c : Fin (d + 1) → ℝ) (M : Fin (d + 1) → X → X → ℝ) :
    ∑ x, ∑ y, ∑ i, c i * M i x y = ∑ i, c i * ∑ x, ∑ y, M i x y := by
  calc
    ∑ x, ∑ y, ∑ i, c i * M i x y
        = ∑ x, ∑ i, ∑ y, c i * M i x y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ x, ∑ y, c i * M i x y := by rw [Finset.sum_comm]
    _ = ∑ i, c i * ∑ x, ∑ y, M i x y := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]

/-- The row sums of the second eigenmatrix are `|X|` in row zero and zero in every other row. -/
private theorem sum_dualEigenmatrix_row {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (i : Fin (d + 1)) :
    ∑ j, dualEigenmatrix rel E i j =
      if i = 0 then (Fintype.card X : ℝ) else 0 := by
  have hQP := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M i 0)
    (dualEigenmatrix_mul_eigenmatrix_eq_card_smul_one h hE)
  simpa [Matrix.mul_apply, eigenmatrix_apply_zero_right h hE, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, eq_comm] using hQP

omit [DecidableEq X] in
/-- If `M` is a symmetric idempotent and `B` is positive semidefinite, then the entrywise
pairing `∑ x, ∑ y, M x y * B x y` is nonnegative: it is the trace of the positive semidefinite
matrix `M B M`. -/
private theorem nonneg_sum_mul_of_posSemidef {M B : Matrix X X ℝ}
    (hM_symm : Mᵀ = M) (hM_idem : M * M = M) (hB : B.PosSemidef) :
    0 ≤ ∑ x, ∑ y, M x y * B x y := by
  have hBpsd : (M * B * M).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hM_symm] using h
  refine hBpsd.trace_nonneg.trans_eq ?_
  have hBsymm : Bᵀ = B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  calc
    (M * B * M).trace = (M * (M * B)).trace := by
      rw [Matrix.trace_mul_comm (M * B) M]
    _ = (M * B).trace := by rw [← Matrix.mul_assoc, hM_idem]
    _ = ∑ x, ∑ y, M x y * B x y := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hxy : B y x = B x y := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hBsymm x) y
      rw [hxy]

/-- The coefficient identity in the expansion of `B = |X|⁻¹ ∑_i (a_i / v_i) A_i` in the
primitive idempotents. -/
private theorem delsarteMatrix_coeff {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    (Fintype.card X : ℝ)⁻¹ * ∑ i,
        (a i / valency rel i) * eigenmatrix rel E j i =
      (∑ i, a i * dualEigenmatrix rel E i j) /
        ((Fintype.card X : ℝ) * (E j).trace) := by
  have hcard := h.natCast_card_ne_zero
  have hterm (i : Fin (d + 1)) :
      (a i / valency rel i) * eigenmatrix rel E j i =
        a i * dualEigenmatrix rel E i j / (E j).trace := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (h.valency_ne_zero i) (hE.trace_ne_zero j)]
    calc
      a i * eigenmatrix rel E j i * (E j).trace
          = a i * ((E j).trace * eigenmatrix rel E j i) := by ring
      _ = a i * (valency rel i * dualEigenmatrix rel E i j) := by
            rw [trace_mul_eigenmatrix_apply h hE j i]
      _ = a i * dualEigenmatrix rel E i j * valency rel i := by ring
  simp_rw [hterm]
  rw [← Finset.sum_div]
  field_simp [hcard]

/-- Expansion of `delsarteMatrix rel a` in the primitive idempotents, with coefficients
`(aQ)_j / (|X| m_j)`. -/
private theorem delsarteMatrix_eq_sum_E {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (a : Fin (d + 1) → ℝ) :
    delsarteMatrix rel a =
      ∑ j, ((∑ i, a i * dualEigenmatrix rel E i j) /
          ((Fintype.card X : ℝ) * (E j).trace)) • E j := by
  classical
  have hadj (i : Fin (d + 1)) : adjMat rel i =
      ∑ j, eigenmatrix rel E j i • E j :=
    (adjMat_eq_sum_and_eq_sum_adjMat h hE i).1
  rw [delsarteMatrix, Finset.smul_sum]
  simp_rw [hadj]
  calc
    ∑ i, (Fintype.card X : ℝ)⁻¹ •
        ((a i / valency rel i) • ∑ j, eigenmatrix rel E j i • E j)
      = ∑ i, ∑ j, ((Fintype.card X : ℝ)⁻¹ *
          ((a i / valency rel i) * eigenmatrix rel E j i)) • E j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_assoc]
    _ = ∑ j, ∑ i, ((Fintype.card X : ℝ)⁻¹ *
          ((a i / valency rel i) * eigenmatrix rel E j i)) • E j := by
        rw [Finset.sum_comm]
    _ = ∑ j, ((∑ i, a i * dualEigenmatrix rel E i j) /
          ((Fintype.card X : ℝ) * (E j).trace)) • E j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        calc
          ∑ i, (Fintype.card X : ℝ)⁻¹ *
              ((a i / valency rel i) * eigenmatrix rel E j i)
              = (Fintype.card X : ℝ)⁻¹ * ∑ i,
                  (a i / valency rel i) * eigenmatrix rel E j i := by
                rw [Finset.mul_sum]
          _ = _ := delsarteMatrix_coeff h hE a j

/-- The trace of `delsarteMatrix rel a` is `a 0` for every Delsarte-feasible vector `a`. -/
private theorem delsarteMatrix_trace {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    (delsarteMatrix rel a).trace = 1 := by
  classical
  have hcard := h.natCast_card_ne_zero
  rw [delsarteMatrix_eq_sum_E h hE a]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  calc
    ∑ j, ((∑ i, a i * dualEigenmatrix rel E i j) /
          ((Fintype.card X : ℝ) * (E j).trace)) * (E j).trace
        = ∑ j, (∑ i, a i * dualEigenmatrix rel E i j) / (Fintype.card X : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hcard, hE.trace_ne_zero j]
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ j, ∑ i,
          a i * dualEigenmatrix rel E i j := by
          rw [← Finset.sum_div, div_eq_inv_mul]
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ i, ∑ j,
          a i * dualEigenmatrix rel E i j := by rw [Finset.sum_comm]
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ i,
          a i * (∑ j, dualEigenmatrix rel E i j) := by
          simp_rw [Finset.mul_sum]
    _ = 1 := by
          simp_rw [sum_dualEigenmatrix_row h hE]
          have hsum : ∑ i, a i * (if i = 0 then (Fintype.card X : ℝ) else 0) =
              a 0 * (Fintype.card X : ℝ) := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hne
              simp [hne]
            · intro h0
              exact (h0 (Finset.mem_univ 0)).elim
          rw [hsum, ha.1, one_mul, inv_mul_cancel₀ hcard]

omit [DecidableEq X] in
/-- Every entry of `delsarteMatrix rel a` is nonnegative when `a` is Delsarte-feasible. -/
private theorem delsarteMatrix_entry_nonneg {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ}
    {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) (x y : X) :
    0 ≤ delsarteMatrix rel a x y := by
  rw [delsarteMatrix]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjMat_apply]
  have hv (i : Fin (d + 1)) : 0 ≤ valency rel i := by
    rw [valency_def]
    positivity
  have hsum : 0 ≤ ∑ i, (a i / valency rel i) * (if rel x y = i then (1 : ℝ) else 0) := by
    refine Finset.sum_nonneg fun i _ => ?_
    refine mul_nonneg (div_nonneg (ha.2.1 i) (hv i)) ?_
    split_ifs <;> norm_num
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum

omit [DecidableEq X] in
/-- A Delsarte-feasible vector produces a matrix vanishing on the edges of the class graph. -/
private theorem delsarteMatrix_entry_eq_zero_of_adj {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) {x y : X}
    (hxy : (classGraph rel (R : Set (Fin (d + 1)))).Adj x y) :
    delsarteMatrix rel a x y = 0 := by
  classical
  obtain ⟨hne, hmem⟩ := (h.classGraph_adj (R : Set (Fin (d + 1))) x y).1 hxy
  have hmemR : rel x y ∈ R := by simpa using hmem
  have hk0 : rel x y ≠ 0 := fun h0 => hne ((h.rel_eq_zero_iff x y).1 h0)
  have haz : a (rel x y) = 0 := ha.2.2.1 (rel x y) hmemR hk0
  rw [delsarteMatrix]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjMat_apply]
  rw [Finset.sum_eq_single (rel x y)]
  · simp [haz]
  · intro i _ hnei
    have hri : rel x y ≠ i := fun h => hnei h.symm
    simp [hri]
  · intro h
    exact (h (Finset.mem_univ _)).elim

omit [DecidableEq X] in
/-- The entry sum of `delsarteMatrix rel a` is `∑ i, a i`. -/
private theorem delsarteMatrix_sum_entries {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) (a : Fin (d + 1) → ℝ) :
    ∑ x, ∑ y, delsarteMatrix rel a x y = ∑ i, a i := by
  classical
  have hcard := h.natCast_card_ne_zero
  have hv (i : Fin (d + 1)) : valency rel i ≠ 0 := h.valency_ne_zero i
  have hA (i : Fin (d + 1)) :
      ∑ x, ∑ y, adjMat rel i x y = (Fintype.card X : ℝ) * valency rel i := by
    simp_rw [h.sum_adjMat_apply_eq_valency i]
    simp [Finset.sum_const]
  rw [delsarteMatrix]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_sum_const_mul]
  rw [sum_sum_smul_eq (fun i => a i / valency rel i) (fun i x y => adjMat rel i x y)]
  calc
    (Fintype.card X : ℝ)⁻¹ * ∑ i,
        (a i / valency rel i) * ∑ x, ∑ y, adjMat rel i x y
        = (Fintype.card X : ℝ)⁻¹ * ∑ i,
            (a i / valency rel i) * ((Fintype.card X : ℝ) * valency rel i) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [hA i]
    _ = ∑ i, a i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hcard, hv i]

/-- The matrix `delsarteMatrix rel a` is positive semidefinite for Delsarte-feasible `a`. -/
private theorem delsarteMatrix_posSemidef {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    (delsarteMatrix rel a).PosSemidef := by
  classical
  have hcard : 0 ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
  rw [delsarteMatrix_eq_sum_E h hE a]
  refine posSemidef_sum Finset.univ fun j _ => ?_
  refine (hE.posSemidef h j).smul ?_
  have hm : 0 ≤ (E j).trace := (hE.posSemidef h j).trace_nonneg
  exact div_nonneg (ha.2.2.2 j) (mul_nonneg hcard hm)

/-- Any Delsarte-feasible `a` yields a feasible point of the `thetaPrime` program with the same
objective value. -/
private theorem delsarteMatrix_feasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    (delsarteMatrix rel a).PosSemidef ∧ (delsarteMatrix rel a).trace = 1 ∧
      (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y →
        delsarteMatrix rel a x y = 0) ∧
      (∀ x y, 0 ≤ delsarteMatrix rel a x y) ∧
      ∑ x, ∑ y, delsarteMatrix rel a x y = ∑ i, a i :=
  ⟨delsarteMatrix_posSemidef h hE ha, delsarteMatrix_trace h hE ha,
    fun _ _ hxy => delsarteMatrix_entry_eq_zero_of_adj h ha hxy,
    fun x y => delsarteMatrix_entry_nonneg ha x y,
    delsarteMatrix_sum_entries h a⟩

/-- Pairing `E j` with `B` expands in the second eigenmatrix as
`∑ x, ∑ y, E j x y * B x y = |X|⁻¹ ∑ i, Q_i j * ∑ x, ∑ y, A_i x y * B x y`. -/
private theorem sum_E_mul_eq {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) (B : Matrix X X ℝ) :
    ∑ x, ∑ y, E j x y * B x y =
      (Fintype.card X : ℝ)⁻¹ * ∑ i, dualEigenmatrix rel E i j *
        (∑ x, ∑ y, adjMat rel i x y * B x y) := by
  classical
  have hpoint (x y : X) :
      ∑ i, dualEigenmatrix rel E i j * (adjMat rel i x y * B x y) =
        dualEigenmatrix rel E (rel x y) j * B x y := by
    rw [Finset.sum_eq_single (rel x y)]
    · simp [adjMat_apply]
    · intro i _ hne
      have hri : rel x y ≠ i := fun h => hne h.symm
      simp [adjMat_apply, hri]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  calc
    ∑ x, ∑ y, E j x y * B x y
        = ∑ x, ∑ y, (Fintype.card X : ℝ)⁻¹ *
            (dualEigenmatrix rel E (rel x y) j * B x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hE.apply_eq_dualEigenmatrix h j x y]
          ring
    _ = (Fintype.card X : ℝ)⁻¹ *
          ∑ x, ∑ y, dualEigenmatrix rel E (rel x y) j * B x y :=
          sum_sum_const_mul _ _
    _ = (Fintype.card X : ℝ)⁻¹ *
          ∑ x, ∑ y, ∑ i, dualEigenmatrix rel E i j *
            (adjMat rel i x y * B x y) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          exact (hpoint x y).symm
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ i, dualEigenmatrix rel E i j *
          (∑ x, ∑ y, adjMat rel i x y * B x y) := by
          congr 1
          exact sum_sum_smul_eq (fun i => dualEigenmatrix rel E i j)
            (fun i x y => adjMat rel i x y * B x y)

/-- The transform of `a i = ∑ x, ∑ y, A_i x y * B x y` is nonnegative when `B` is positive
semidefinite. -/
private theorem sum_dualEigenmatrix_nonneg_of_posSemidef {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {B : Matrix X X ℝ} (hBpsd : B.PosSemidef)
    (j : Fin (d + 1)) :
    0 ≤ ∑ i, (∑ x, ∑ y, adjMat rel i x y * B x y) * dualEigenmatrix rel E i j := by
  have hp := nonneg_sum_mul_of_posSemidef (hE.transpose_eq_self h j)
    (hE.complete.idem j).eq hBpsd
  rw [sum_E_mul_eq h hE j B] at hp
  have hsum : ∑ i, (∑ x, ∑ y, adjMat rel i x y * B x y) * dualEigenmatrix rel E i j =
      ∑ i, dualEigenmatrix rel E i j *
        (∑ x, ∑ y, adjMat rel i x y * B x y) := by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  have hcardpos : 0 < (Fintype.card X : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h.natCast_card_ne_zero)
  exact nonneg_of_mul_nonneg_right hp (inv_pos.mpr hcardpos)

/-- The zero entry of the vector `a i = ∑ x, ∑ y, A_i x y * B x y` is the trace of `B`. -/
private theorem zero_eq_trace_of_matrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) (B : Matrix X X ℝ) :
    (∑ x, ∑ y, adjMat rel 0 x y * B x y) = B.trace := by
  simp only [h.adjMat_zero, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Matrix.one_apply]

omit [DecidableEq X] in
/-- The entry sum of a matrix is the sum over classes of its entries weighted by the class
adjacency matrices. -/
private theorem sum_entries_eq_sum_classes (rel : X → X → Fin (d + 1))
    (B : Matrix X X ℝ) :
    (∑ x, ∑ y, B x y) = ∑ i, ∑ x, ∑ y, adjMat rel i x y * B x y := by
  calc
    ∑ x, ∑ y, B x y = ∑ x, ∑ y, ∑ i, adjMat rel i x y * B x y := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have h1 : ∑ i, adjMat rel i x y = 1 := by
        simp
      rw [← Finset.sum_mul, h1, one_mul]
    _ = ∑ i, ∑ x, ∑ y, adjMat rel i x y * B x y := by
      simpa using (sum_sum_smul_eq (fun _ : Fin (d + 1) => (1 : ℝ))
        (fun i x y => adjMat rel i x y * B x y))

/-- For a matrix `B` that is positive semidefinite, has trace one, vanishes on the edges of the
class graph and has nonnegative entries, the vector `a i = ∑ x, ∑ y, A_i x y * B x y` is
Delsarte-feasible and has the same objective value as `B`. -/
private theorem feasible_of_matrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {B : Matrix X X ℝ} (hBpsd : B.PosSemidef) (hBtr : B.trace = 1)
    (hBedge : ∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y → B x y = 0)
    (hBnonneg : ∀ x y, 0 ≤ B x y) :
    let a : Fin (d + 1) → ℝ := fun i => ∑ x, ∑ y, adjMat rel i x y * B x y
    IsDelsarteFeasible rel E R a ∧ ∑ i, a i = ∑ x, ∑ y, B x y := by
  classical
  intro a
  refine ⟨⟨?_, ?_, ?_, sum_dualEigenmatrix_nonneg_of_posSemidef h hE hBpsd⟩, ?_⟩
  · exact (zero_eq_trace_of_matrix h B).trans hBtr
  · intro i
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    have hA : 0 ≤ adjMat rel i x y := by
      rw [adjMat_apply]
      split_ifs <;> norm_num
    exact mul_nonneg hA (hBnonneg x y)
  · intro i hi hi0
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : rel x y = i
    · have hne : x ≠ y := by
        intro hEq
        exact hi0 (by rw [← hxy, hEq, h.rel_self])
      have hadj : (classGraph rel (R : Set (Fin (d + 1)))).Adj x y :=
        (h.classGraph_adj (R : Set (Fin (d + 1))) x y).2 ⟨hne, by rw [hxy]; exact hi⟩
      simp [adjMat_apply, hxy, hBedge x y hadj]
    · simp [adjMat_apply, hxy]
  · exact (sum_entries_eq_sum_classes rel B).symm

/-- The total mass of a Delsarte-feasible vector is at most `|X|`. -/
private theorem sum_le_card_of_isDelsarteFeasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    ∑ i, a i ≤ (Fintype.card X : ℝ) := by
  classical
  have h0 : ∑ i, a i = ∑ i, a i * dualEigenmatrix rel E i 0 := by
    simp [dualEigenmatrix_apply_zero_right h hE]
  have hsumQ : ∑ j, ∑ i, a i * dualEigenmatrix rel E i j =
      (Fintype.card X : ℝ) := by
    calc
      ∑ j, ∑ i, a i * dualEigenmatrix rel E i j
          = ∑ i, a i * ∑ j, dualEigenmatrix rel E i j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i, a i * (if i = 0 then (Fintype.card X : ℝ) else 0) := by
            simp_rw [sum_dualEigenmatrix_row h hE]
      _ = a 0 * (Fintype.card X : ℝ) := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi
              simp [hi]
            · intro h0
              exact (h0 (Finset.mem_univ 0)).elim
      _ = (Fintype.card X : ℝ) := by rw [ha.1, one_mul]
  have hle := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => ha.2.2.2 j) (Finset.mem_univ 0)
  rwa [← h0, hsumQ] at hle

omit [DecidableEq X] in
omit [Fintype X] [DecidableEq X] in
/-- The constraint that selected nonzero classes have zero coefficient is closed. -/
private theorem isClosed_setOf_forall_eq_zero (R : Finset (Fin (d + 1))) :
    IsClosed {a : Fin (d + 1) → ℝ | ∀ i ∈ R, i ≠ 0 → a i = 0} := by
  have hper : ∀ i : Fin (d + 1),
      IsClosed {a : Fin (d + 1) → ℝ | i ∈ R → i ≠ 0 → a i = 0} := by
    intro i
    by_cases hiR : i ∈ R <;> by_cases hi0 : i = 0
    · have : {a : Fin (d + 1) → ℝ | i ∈ R → i ≠ 0 → a i = 0} = Set.univ := by
        ext a
        simp [hi0]
      rw [this]
      exact isClosed_univ
    · have : {a : Fin (d + 1) → ℝ | i ∈ R → i ≠ 0 → a i = 0} = {a | a i = 0} := by
        ext a
        simp [hiR, hi0]
      rw [this]
      exact isClosed_eq (continuous_apply i) continuous_const
    · have : {a : Fin (d + 1) → ℝ | i ∈ R → i ≠ 0 → a i = 0} = Set.univ := by
        ext a
        simp [hiR]
      rw [this]
      exact isClosed_univ
    · have : {a : Fin (d + 1) → ℝ | i ∈ R → i ≠ 0 → a i = 0} = Set.univ := by
        ext a
        simp [hiR]
      rw [this]
      exact isClosed_univ
  convert isClosed_iInter hper using 1
  ext a
  simp

omit [DecidableEq X] in
/-- The constraint that all coordinates of the transform `aQ` are nonnegative is closed. -/
private theorem isClosed_setOf_dual_nonneg (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) :
    IsClosed {a : Fin (d + 1) → ℝ |
      ∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j} := by
  have hcont (j : Fin (d + 1)) : Continuous (fun a : Fin (d + 1) → ℝ =>
      ∑ i, a i * dualEigenmatrix rel E i j) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  convert isClosed_iInter (fun j : Fin (d + 1) =>
    isClosed_le (continuous_const : Continuous fun _ : Fin (d + 1) → ℝ => (0 : ℝ))
      (hcont j)) using 1
  ext a
  simp

omit [DecidableEq X] in
/-- The Delsarte feasible set is closed. -/
private theorem isClosed_delsarteFeasible {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (R : Finset (Fin (d + 1))) :
    IsClosed {a : Fin (d + 1) → ℝ | IsDelsarteFeasible rel E R a} := by
  classical
  have h1 : IsClosed {a : Fin (d + 1) → ℝ | a 0 = 1} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have h2 : IsClosed {a : Fin (d + 1) → ℝ | ∀ i, 0 ≤ a i} := by
    convert isClosed_iInter (fun i : Fin (d + 1) =>
      isClosed_le (continuous_const : Continuous fun _ : Fin (d + 1) → ℝ => (0 : ℝ))
        (continuous_apply i)) using 1
    ext a
    simp
  have h3 := isClosed_setOf_forall_eq_zero (d := d) R
  have h4 := isClosed_setOf_dual_nonneg rel E
  have h := h1.inter (h2.inter (h3.inter h4))
  convert h using 1
  ext a
  simp [IsDelsarteFeasible]

/-- The Delsarte feasible set is compact. -/
private theorem isCompact_delsarteFeasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (R : Finset (Fin (d + 1))) :
    IsCompact {a : Fin (d + 1) → ℝ | IsDelsarteFeasible rel E R a} := by
  classical
  let S : Set (Fin (d + 1) → ℝ) := {a | IsDelsarteFeasible rel E R a}
  have hclosed : IsClosed S := by
    simpa [S] using isClosed_delsarteFeasible (rel := rel) (E := E) R
  have hsub : S ⊆ Set.Icc (fun _ : Fin (d + 1) => (0 : ℝ))
      (fun _ : Fin (d + 1) => (Fintype.card X : ℝ)) := by
    intro a ha
    refine ⟨fun i => ha.2.1 i, fun i => ?_⟩
    exact (Finset.single_le_sum (s := Finset.univ) (fun k _ => ha.2.1 k)
      (Finset.mem_univ i)).trans (sum_le_card_of_isDelsarteFeasible h hE ha)
  exact (isCompact_Icc (a := fun _ : Fin (d + 1) => (0 : ℝ))
    (b := fun _ : Fin (d + 1) => (Fintype.card X : ℝ))).of_isClosed_subset hclosed hsub

/-- The Delsarte linear program attains its maximum. -/
private theorem exists_isGreatest_delsarteFeasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (R : Finset (Fin (d + 1))) :
    ∃ v : ℝ, IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ,
      IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s} v := by
  classical
  let S : Set (Fin (d + 1) → ℝ) := {a | IsDelsarteFeasible rel E R a}
  have hScompact : IsCompact S := isCompact_delsarteFeasible h hE R
  have hSnonempty : S.Nonempty := by
    refine ⟨fun i : Fin (d + 1) => if i = 0 then (1 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
    · simp
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · intro i _ hi0
      simp [hi0]
    · intro j
      have hsum : ∑ i : Fin (d + 1),
          (if i = 0 then (1 : ℝ) else 0) * dualEigenmatrix rel E i j =
            dualEigenmatrix rel E 0 j := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hne
          simp [hne]
        · intro h0
          exact (h0 (Finset.mem_univ 0)).elim
      rw [hsum, dualEigenmatrix_apply_zero_left (E := E) h j]
      exact (hE.posSemidef h j).trace_nonneg
  have hobj : Continuous (fun a : Fin (d + 1) → ℝ => ∑ i, a i) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_apply i
  obtain ⟨a₀, ha₀, hmax⟩ := hScompact.exists_isMaxOn hSnonempty hobj.continuousOn
  exact ⟨∑ i, a₀ i, ⟨a₀, ha₀, rfl⟩, fun _ ⟨a, ha, hs⟩ => hs ▸ hmax ha⟩

/-- **Schrijver's theorem.** For a symmetric association scheme, a family of primitive
idempotents and any set `R` of classes, the semidefinite program defining `ϑ′` of the graph of
`R` attains its supremum, and `ϑ′` is the maximum of Delsarte's linear program for `R`, which is
attained as well. -/
theorem isGreatest_thetaPrime_classGraph {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (R : Finset (Fin (d + 1))) :
    IsGreatest {s : ℝ | ∃ B : Matrix X X ℝ, B.PosSemidef ∧ B.trace = 1 ∧
        (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y → B x y = 0) ∧
          (∀ x y, 0 ≤ B x y) ∧ ∑ x, ∑ y, B x y = s}
        (thetaPrime (classGraph rel (R : Set (Fin (d + 1))))) ∧
      IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ,
          IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s}
        (thetaPrime (classGraph rel (R : Set (Fin (d + 1))))) := by
  classical
  let G : SimpleGraph X := classGraph rel (R : Set (Fin (d + 1)))
  let T : Set ℝ := {s : ℝ | ∃ B : Matrix X X ℝ, B.PosSemidef ∧ B.trace = 1 ∧
    (∀ x y, G.Adj x y → B x y = 0) ∧ (∀ x y, 0 ≤ B x y) ∧
      ∑ x, ∑ y, B x y = s}
  let P : Set ℝ := {s : ℝ | ∃ a : Fin (d + 1) → ℝ,
    IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s}
  obtain ⟨v, hLP⟩ := exists_isGreatest_delsarteFeasible h hE R
  obtain ⟨a₀, ha₀, hv⟩ := hLP.1
  subst v
  let B₀ : Matrix X X ℝ := delsarteMatrix rel a₀
  have hf := delsarteMatrix_feasible h hE ha₀
  have hB₀ : B₀.PosSemidef ∧ B₀.trace = 1 ∧
      (∀ x y, G.Adj x y → B₀ x y = 0) ∧ (∀ x y, 0 ≤ B₀ x y) ∧
      ∑ x, ∑ y, B₀ x y = ∑ i, a₀ i := by
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
    simpa [B₀] using hf.2.2.2.2
  have hT : IsGreatest T (∑ i, a₀ i) := by
    refine ⟨⟨B₀, hB₀.1, hB₀.2.1, hB₀.2.2.1, hB₀.2.2.2.1, hB₀.2.2.2.2⟩, ?_⟩
    rintro s ⟨B, hBpsd, hBtr, hBedge, hBnonneg, rfl⟩
    obtain ⟨haB, hsumB⟩ :=
      feasible_of_matrix h hE hBpsd hBtr (fun x y => hBedge x y) hBnonneg
    rw [← hsumB]
    exact hLP.2 ⟨fun i => ∑ x, ∑ y, adjMat rel i x y * B x y, haB, rfl⟩
  have htheta : thetaPrime (classGraph rel (R : Set (Fin (d + 1)))) = ∑ i, a₀ i := by
    simpa [thetaPrime, T, G] using hT.csSup_eq
  rw [htheta]
  exact ⟨hT, hLP⟩

end TauCeti

end

end
