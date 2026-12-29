/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.AssociationScheme.Delsarte
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.Analysis.Matrix.Eigenvalues.Idempotents
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.CollatzWielandt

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

* `TauCeti.adjMat_eq_sum_eigenmatrix_smul` and
  `TauCeti.eq_inv_card_smul_sum_dualEigenmatrix_smul_adjMat`: the expansions
  `A_j = ∑_i P_ij E_i` and `E_j = |X|⁻¹ ∑_i Q_ij A_i`.
* `TauCeti.eigenmatrix_mul_dualEigenmatrix`: `P Q = Q P = |X| I` and the weighted orthogonality
  relations `∑_i m_i P_ij P_ik = |X| v_j δ_jk`, with the multiplicities `m_i = tr E_i`.
* `TauCeti.charpoly_intersectionMatrix`: the characteristic polynomial of `L_j` is
  `∏_i (X - P_ij)`.
* `TauCeti.mul_adjMat_eq_eigenmatrix_smul`: `E_i A_j = P_ij E_i`, without assuming the scheme
  axioms that make the algebra commutative.
* `TauCeti.eigenmatrix_injective`: distinct primitive idempotents have distinct rows in `P`.
* `TauCeti.IsPrimitiveIdempotents.range_mulVecLin_eq_iInf_eigenspace`: the column space of `E_i`
  is the common eigenspace of the `A_j` for the eigenvalues `P_ij`.
* `TauCeti.charpoly_adjMat`, `TauCeti.spectrum_adjMat`: the characteristic polynomial of `A_j` is
  `∏_i (X - P_ij) ^ m_i`, so the eigenvalues of `A_j` are the `P_ij`, with multiplicities given by
  the ranks `m_i` of the `E_i`.
* `TauCeti.inner_adjMat_eq_vecMul_eigenmatrix` and
  `TauCeti.exists_posSemidef_inner_adjMat_eq_vecMul`: spectral coordinates for class sums
  and positive semidefinite realizations of nonnegative spectral weights.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.2–§11.3.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.1–§3.1.
-/

public section

noncomputable section

open Finset Matrix

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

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
theorem dualEigenmatrix_apply (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j : Fin (d + 1)) :
    dualEigenmatrix rel E i j = (∑ x, ∑ y, adjMat rel i x y * E j x y) / valency rel i :=
  (rfl)

/-- The eigenvalue property characterises the entries of the first eigenmatrix: a scalar `c` with
`A_j E_i = c • E_i` is `P_ij`. -/
theorem eigenmatrix_eq_of_adjMat_mul_eq_smul {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    {i j : Fin (d + 1)} {c : ℝ} (hc : adjMat rel j * E i = c • E i) :
    eigenmatrix rel E i j = c := by
  rw [eigenmatrix_apply, hc, Matrix.trace_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (hE.trace_ne_zero i)]

/-- The adjacency matrix `A_j` acts on the primitive idempotent `E_i` by the eigenvalue
`P_ij`: `A_j E_i = P_ij E_i`. -/
theorem adjMat_mul_eq_eigenmatrix_smul {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (j i : Fin (d + 1)) : adjMat rel j * E i = eigenmatrix rel E i j • E i := by
  obtain ⟨c, hc⟩ := hE.exists_mul_eq_smul (adjMat_mem_bmAlgebra rel j) i
  rw [eigenmatrix_eq_of_adjMat_mul_eq_smul hE hc, hc]

/-- The expansion of `A_j` in the primitive idempotent basis has coefficients `P_ij`. -/
theorem adjMat_eq_sum_eigenmatrix_smul {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    adjMat rel j = ∑ i, eigenmatrix rel E i j • E i := by
  simp_rw [← adjMat_mul_eq_eigenmatrix_smul hE, ← Finset.mul_sum, hE.complete.complete,
    Matrix.mul_one]

/-- The primitive idempotent `E_i` absorbs the adjacency matrix `A_j` from the right as well:
`E_i A_j = P_ij E_i`. -/
theorem mul_adjMat_eq_eigenmatrix_smul {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (i j : Fin (d + 1)) :
    E i * adjMat rel j = eigenmatrix rel E i j • E i := by
  simp [adjMat_eq_sum_eigenmatrix_smul hE j, Finset.mul_sum,
    hE.complete.toOrthogonalIdempotents.mul_eq]

omit [DecidableEq X] in
/-- A matrix in the adjacency span equals its expansion in the corresponding column of `Q`:
`E_j = |X|⁻¹ ∑_i Q_ij A_i`. -/
theorem eq_inv_card_smul_sum_dualEigenmatrix_smul_adjMat {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} {j : Fin (d + 1)} (hEj : E j ∈ bmAlgebra rel) :
    E j = (Fintype.card X : ℝ)⁻¹ • ∑ i, dualEigenmatrix rel E i j • adjMat rel i := by
  -- `E j` equals its Frobenius projection onto the Bose–Mesner algebra, and the projection
  -- formula `starProjection_bmAlgebra_eq_sum` gives the expansion.
  rw [← Submodule.starProjection_eq_self_iff.2 hEj, starProjection_bmAlgebra_eq_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualEigenmatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul, smul_smul,
    div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- The absolute value of each eigenvalue `P_ij` is at most the valency of `A_j`. -/
theorem abs_eigenmatrix_apply_le_valency {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) : |eigenmatrix rel E i j| ≤ valency rel j := by
  obtain ⟨y, _, hyy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hE.trace_ne_zero i)
  have hz : (fun x ↦ E i x y) ≠ 0 := by
    intro hz
    exact hyy (congrFun hz y)
  have hAz : adjMat rel j *ᵥ (fun x ↦ E i x y) =
      eigenmatrix rel E i j • (fun x ↦ E i x y) := by
    funext x
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply]
      using congrArg (fun M : Matrix X X ℝ ↦ M x y)
        (adjMat_mul_eq_eigenmatrix_smul hE j i)
  rw [← Real.norm_eq_abs]
  refine Matrix.norm_le_of_norm_le_of_mulVec_le_smul (adjMat rel j)
    (B := adjMat rel j) (v := 1) ?_ (fun _ ↦ zero_lt_one) ?_ hz hAz
  · intro x y
    rw [Real.norm_of_nonneg]
    rw [adjMat_apply]
    exact ite_nonneg zero_le_one le_rfl
  · intro x
    rw [Matrix.mulVec, dotProduct_one, h.sum_adjMat_apply_eq_valency]
    simp

/-- The eigenvalue property characterises the entries of the first eigenmatrix:
`A_j E_i = c • E_i` if and only if `c = P_ij`. -/
theorem adjMat_mul_eq_smul_iff {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) (c : ℝ) :
    adjMat rel j * E i = c • E i ↔ eigenmatrix rel E i j = c :=
  ⟨eigenmatrix_eq_of_adjMat_mul_eq_smul hE, fun hc => by
    rw [← hc]; exact adjMat_mul_eq_eigenmatrix_smul hE j i⟩

omit [DecidableEq X] in
/-- For any family of matrices `E`, the trace identity is `tr (A_j E_i) = v_j Q_ji`. -/
theorem trace_adjMat_mul_eq_valency_mul_dualEigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (j i : Fin (d + 1)) :
    (adjMat rel j * E i).trace = valency rel j * dualEigenmatrix rel E j i := by
  rw [dualEigenmatrix_apply, mul_div_cancel₀ _ (h.valency_ne_zero j),
    ← Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, (h.isSymm_adjMat j).eq]

/-- The relation `m_i P_ij = v_j Q_ji` between the two eigenmatrices and the multiplicities
`m_i = tr E_i`. -/
theorem trace_mul_eigenmatrix_apply {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    (E i).trace * eigenmatrix rel E i j = valency rel j * dualEigenmatrix rel E j i := by
  rw [eigenmatrix_apply, trace_adjMat_mul_eq_valency_mul_dualEigenmatrix h j i]
  field_simp [hE.trace_ne_zero i]

/-- The boundary values of the second eigenmatrix: `Q_i0 = 1`. -/
@[simp]
theorem dualEigenmatrix_apply_zero_right {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : dualEigenmatrix rel E i 0 = 1 := by
  rw [dualEigenmatrix_apply, div_eq_iff (h.valency_ne_zero i), one_mul, hE.apply_zero]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hcard := h.natCast_card_ne_zero
  simp_rw [← Finset.sum_mul, h.sum_adjMat_apply_eq_valency]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq X] in
/-- The boundary values of the second eigenmatrix: `Q_0j = m_j = tr E_j`. Not a `@[simp]`
lemma: its left-hand side also matches `dualEigenmatrix_apply_zero_right` at the origin, and
the reconciling `IsPrimitiveIdempotents.trace_apply_zero` cannot be `@[simp]` because `simp`
cannot infer `rel` from `(E 0).trace`. -/
theorem dualEigenmatrix_apply_zero_left {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (j : Fin (d + 1)) :
    dualEigenmatrix rel E 0 j = (E j).trace := by
  classical
  rw [dualEigenmatrix_apply, h.valency_zero, div_one, h.adjMat_zero]
  simp [Matrix.trace, Matrix.one_apply]

/-- The boundary values of the first eigenmatrix: `P_i0 = 1`. -/
@[simp]
theorem eigenmatrix_apply_zero_right {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : eigenmatrix rel E i 0 = 1 := by
  rw [eigenmatrix_apply, h.adjMat_zero, one_mul, div_self (hE.trace_ne_zero i)]

/-- The boundary values of the first eigenmatrix: `P_0j = v_j`. -/
@[simp]
theorem eigenmatrix_apply_zero_left {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (j : Fin (d + 1)) : eigenmatrix rel E 0 j = valency rel j := by
  have h0 := trace_mul_eigenmatrix_apply (rel := rel) h hE 0 j
  rw [hE.trace_apply_zero, one_mul, dualEigenmatrix_apply_zero_right h hE j, mul_one] at h0
  exact h0

/-- The inverse identity up to `|X|` is `P Q = |X| • 1`. -/
theorem eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    eigenmatrix rel E * dualEigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  classical
  have hcard := h.natCast_card_ne_zero
  ext k j
  have hscale := congrArg (fun M : Matrix X X ℝ => (Fintype.card X : ℝ) • M)
    (eq_inv_card_smul_sum_dualEigenmatrix_smul_adjMat (hE.mem_bmAlgebra j))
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
        simp_rw [← adjMat_eq_sum_eigenmatrix_smul hE]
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
  rw [mul_smul_comm, eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one h hE, smul_smul]
  have hcard := h.natCast_card_ne_zero
  simp [hcard]

/-- The scaled inverse identity `(|X|⁻¹ • Q) P = 1`. -/
theorem inv_card_smul_dualEigenmatrix_mul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    ((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E) * eigenmatrix rel E = 1 :=
  (mul_eq_one_comm).mp (eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE)

/-- The inverse identity up to `|X|` is `Q P = |X| • 1`. -/
theorem dualEigenmatrix_mul_eigenmatrix_eq_card_smul_one {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) :
    dualEigenmatrix rel E * eigenmatrix rel E =
      (Fintype.card X : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  have hcard := h.natCast_card_ne_zero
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
theorem sum_trace_mul_eigenmatrix_apply_mul_eigenmatrix_apply {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j k : Fin (d + 1)) :
    ∑ i, (E i).trace * eigenmatrix rel E i j * eigenmatrix rel E i k =
      if j = k then (Fintype.card X : ℝ) * valency rel j else 0 := by
  classical
  have hQP := dualEigenmatrix_mul_eigenmatrix_eq_card_smul_one h hE
  have hjk := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M j k) hQP
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hjk
  calc
    (∑ i, (E i).trace * eigenmatrix rel E i j * eigenmatrix rel E i k) =
        ∑ i, valency rel j * (dualEigenmatrix rel E j i * eigenmatrix rel E i k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [trace_mul_eigenmatrix_apply h hE i j, mul_assoc]
    _ = valency rel j * ∑ i, dualEigenmatrix rel E j i * eigenmatrix rel E i k := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [hjk]
      by_cases hjk' : j = k <;> simp [hjk', mul_comm]

/-- The dual orthogonality relations `∑_l v_l Q_li Q_lj = |X| m_i δ_ij`, where `m_i = tr E_i`. -/
theorem sum_valency_mul_dualEigenmatrix_apply_mul_dualEigenmatrix_apply
    {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (i j : Fin (d + 1)) :
    ∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j =
      if i = j then (Fintype.card X : ℝ) * (E i).trace else 0 := by
  have hPQ := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M i j)
    (eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one h hE)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hPQ
  simp_rw [← trace_mul_eigenmatrix_apply h hE i, mul_assoc, ← Finset.mul_sum, hPQ]
  split_ifs <;> ring

/-- The row sums of the second eigenmatrix: `∑_j Q_lj = |X| δ_l0`, the entrywise form of
`∑_j E_j = I`. -/
theorem sum_dualEigenmatrix_apply {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (l : Fin (d + 1)) :
    ∑ j, dualEigenmatrix rel E l j = if l = 0 then (Fintype.card X : ℝ) else 0 := by
  have hQP := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M l 0)
    (dualEigenmatrix_mul_eigenmatrix_eq_card_smul_one h hE)
  simpa [Matrix.mul_apply, Matrix.one_apply, eigenmatrix_apply_zero_right h hE] using hQP

/-- The eigenmatrices satisfy the inverse identities `P Q = Q P = |X| I` and the weighted
orthogonality formula `∑_i m_i P_ij P_ik = |X| v_j δ_jk`, where `m_i = tr E_i`. -/
theorem eigenmatrix_mul_dualEigenmatrix {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) :
    eigenmatrix rel E * dualEigenmatrix rel E = (Fintype.card X : ℝ) • 1 ∧
      dualEigenmatrix rel E * eigenmatrix rel E = (Fintype.card X : ℝ) • 1 ∧
      ∀ j k, ∑ i, (E i).trace * eigenmatrix rel E i j * eigenmatrix rel E i k =
        if j = k then (Fintype.card X : ℝ) * valency rel j else 0 := by
  have hPQ := eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one h hE
  have hQP := dualEigenmatrix_mul_eigenmatrix_eq_card_smul_one h hE
  exact ⟨hPQ, hQP, sum_trace_mul_eigenmatrix_apply_mul_eigenmatrix_apply h hE⟩

/-- The spectral identity `P_ij P_ik = ∑_l p^l_(j,k) P_il`. -/
theorem eigenmatrix_apply_mul_eigenmatrix_apply {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    eigenmatrix rel E i j * eigenmatrix rel E i k =
      ∑ l, intersectionNumber rel j k l * eigenmatrix rel E i l := by
  have h₁ : adjMat rel j * adjMat rel k * E i =
      (eigenmatrix rel E i j * eigenmatrix rel E i k) • E i := by
    rw [Matrix.mul_assoc, adjMat_mul_eq_eigenmatrix_smul hE k i, mul_smul_comm,
      adjMat_mul_eq_eigenmatrix_smul hE j i, smul_smul, mul_comm]
  have h₂ : adjMat rel j * adjMat rel k * E i =
      (∑ l, intersectionNumber rel j k l * eigenmatrix rel E i l) • E i := by
    rw [h.adjMat_mul_adjMat, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_mul_assoc, adjMat_mul_eq_eigenmatrix_smul hE l i, smul_smul]
  exact smul_left_injective ℝ (hE.ne_zero i) (h₁.symm.trans h₂)

/-- The matrix form of the spectral identity: `P L_j = diag(P_·j) P`. -/
theorem eigenmatrix_mul_intersectionMatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    eigenmatrix rel E * intersectionMatrix rel j =
      Matrix.diagonal (fun i => eigenmatrix rel E i j) * eigenmatrix rel E := by
  ext i k
  simp only [Matrix.mul_apply, intersectionMatrix_apply, Matrix.diagonal_apply]
  simpa [mul_comm] using (eigenmatrix_apply_mul_eigenmatrix_apply h hE i j k).symm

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

/-- Distinct primitive idempotents have distinct rows in the first eigenmatrix: for `i ≠ l` some
`A_j` has different eigenvalues `P_ij ≠ P_lj` on the column spaces of `E_i` and `E_l`. -/
theorem eigenmatrix_injective {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) : Function.Injective (eigenmatrix rel E) := by
  intro i l hil
  by_contra hne
  -- `E_i = ∑_j c_j A_j` acts on each `E_m` by the scalar `∑_j c_j P_mj`, which would then be the
  -- same for `m = i`, where it is `1`, and for `m = l`, where it is `0`.
  obtain ⟨c, hc⟩ := (mem_bmAlgebra_iff_exists_sum rel).1 (hE.mem_bmAlgebra i)
  have hmul (m : Fin (d + 1)) : E i * E m = (∑ j, c j * eigenmatrix rel E m j) • E m := by
    simp_rw [← hc, Finset.sum_mul, smul_mul_assoc, adjMat_mul_eq_eigenmatrix_smul hE, smul_smul,
      Finset.sum_smul]
  have hi := hmul i
  have hl := hmul l
  rw [(hE.complete.idem i).eq] at hi
  rw [hE.complete.ortho hne, ← hil, eq_comm, smul_eq_zero] at hl
  rw [hl.resolve_right (hE.ne_zero l), zero_smul] at hi
  exact hE.ne_zero i hi

/-- **The column space of a primitive idempotent is a common eigenspace.** The range of `E_i` is
the space of vectors `v` with `A_j v = P_ij v` for every class `j`. -/
theorem IsPrimitiveIdempotents.range_mulVecLin_eq_iInf_eigenspace {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (i : Fin (d + 1)) :
    LinearMap.range (E i).mulVecLin =
      ⨅ j, Module.End.eigenspace (adjMat rel j).mulVecLin (eigenmatrix rel E i j) := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iInf _ |>.2 fun j ↦ ?_
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      adjMat_mul_eq_eigenmatrix_smul hE, smul_mulVec]
  have hv' (j : Fin (d + 1)) : adjMat rel j *ᵥ v = eigenmatrix rel E i j • v :=
    Module.End.mem_eigenspace_iff.1 (Submodule.mem_iInf _ |>.1 hv j)
  -- `E_l v = 0` for `l ≠ i`, as some `A_j` has different eigenvalues on `E_i` and `E_l`.
  have h0 (l : Fin (d + 1)) (hl : l ≠ i) : E l *ᵥ v = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((eigenmatrix_injective hE).ne hl)
    have h := congrArg (E l *ᵥ ·) (hv' j)
    simp only [mulVec_mulVec, mul_adjMat_eq_eigenmatrix_smul hE, smul_mulVec, mulVec_smul] at h
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact h.resolve_left (sub_ne_zero.2 hj)
  refine ⟨v, ?_⟩
  rw [mulVecLin_apply]
  conv_rhs => rw [← one_mulVec v, ← hE.complete.complete, sum_mulVec]
  exact (Finset.sum_eq_single i (fun l _ hl ↦ h0 l hl) (by simp)).symm

/-- **The eigenvalues of an adjacency matrix and their multiplicities.** The characteristic
polynomial of `A_j` is `∏_i (X - P_ij) ^ m_i`, where `m_i` is the rank of `E_i`, which is also its
trace (`Matrix.IsIdempotentElem.trace_eq_rank`): the eigenvalue `P_ij` of `A_j` occurs with
multiplicity `∑ {m_l | P_lj = P_ij}`. -/
theorem charpoly_adjMat {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    (adjMat rel j).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (eigenmatrix rel E i j)) ^ (E i).rank := by
  rw [adjMat_eq_sum_eigenmatrix_smul hE j, Matrix.charpoly_sum_smul hE.complete]

/-- The eigenvalues of `A_j` are the entries `P_ij` of the `j`-th column of the first
eigenmatrix. -/
theorem spectrum_adjMat {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) :
    spectrum ℝ (adjMat rel j) = Set.range fun i ↦ eigenmatrix rel E i j := by
  rw [adjMat_eq_sum_eigenmatrix_smul hE j,
    hE.complete.spectrum_sum_smul_of_ne_zero hE.ne_zero]

/-- The entrywise meaning of the second eigenmatrix: `E j` takes the value
`|X|⁻¹ Q_(rel x y, j)` on the pairs `(x, y)` of class `rel x y`. -/
theorem IsPrimitiveIdempotents.apply_eq_dualEigenmatrix {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (j : Fin (d + 1)) (x y : X) :
    E j x y = (Fintype.card X : ℝ)⁻¹ * dualEigenmatrix rel E (rel x y) j := by
  have h2 := congrArg (fun M : Matrix X X ℝ => M x y)
    (eq_inv_card_smul_sum_dualEigenmatrix_smul_adjMat (hE.mem_bmAlgebra j))
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjMat_apply] at h2
  rw [h2, Finset.sum_eq_single (rel x y)]
  · simp
  · intro i _ hne
    simp [hne.symm]
  · simp

/-- Class sums in the adjacency basis are the spectral weights times the first
eigenmatrix. The weight of an eigenspace is the trace against its projector. -/
theorem inner_adjMat_eq_vecMul_eigenmatrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (B : Matrix X X ℝ) :
    (fun i ↦ ⟪adjMat rel i, B⟫) = (fun j ↦ (E j * B).trace) ᵥ* eigenmatrix rel E := by
  funext i
  rw [adjMat_eq_sum_eigenmatrix_smul hE i, sum_inner, vecMul_apply_eq_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h, mul_comm]

/-- Every nonnegative combination of rows of the first eigenmatrix is realized as
the class sums of a positive semidefinite matrix in the Bose–Mesner algebra. -/
theorem exists_posSemidef_inner_adjMat_eq_vecMul {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {b : Fin (d + 1) → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∃ B ∈ bmAlgebra rel, B.PosSemidef ∧
      (fun i ↦ ⟪adjMat rel i, B⟫) = b ᵥ* eigenmatrix rel E := by
  refine ⟨∑ j, (b j / (E j).trace) • E j, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hE.mem_bmAlgebra j)
  · exact posSemidef_sum _ fun j _ ↦
      (hE.posSemidef h j).smul (div_nonneg (hb j) (hE.posSemidef h j).trace_nonneg)
  · rw [inner_adjMat_eq_vecMul_eigenmatrix h hE]
    congr 1
    funext j
    simp [Finset.mul_sum, hE.complete.toOrthogonalIdempotents.mul_eq,
      trace_smul, hE.trace_ne_zero]

end TauCeti
