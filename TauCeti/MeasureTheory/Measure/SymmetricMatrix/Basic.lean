/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Sym2

/-!
# The carrier of symmetric-matrix distributions

The Wishart and related symmetric-matrix distributions live on Mathlib's
self-adjoint subspace `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`. Over `ℝ`, `star` is
transpose, so this is exactly the subspace of symmetric matrices, and
`Matrix.isHermitian_iff_isSelfAdjoint` connects membership to the spectral API.

`TauCeti.Analysis.Matrix.SelfAdjoint` equips
`selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)` with the ambient Frobenius norm and real
inner product while keeping the subtype topology and uniformity definitionally equal to the induced
product ones, and `TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic` adds the Borel measurable
structure, with `volume` from `measureSpaceOfInnerProductSpace`.

This file specializes the entry and trace-pairing API to `ℝ` and fixes the upper-triangular
coordinate system used to normalize Lebesgue measure on the subspace:
`TauCeti.symmetricCoordinates` reads off the entries on or above the diagonal.

## Main declarations

* `TauCeti.upperTriangle` — the index type of upper-triangular positions.
* `TauCeti.card_upperTriangle` — there are `p * (p + 1) / 2` such positions.
* `Matrix.upperEntries`, `Matrix.ofUpperEntries` — the entries of a square matrix (over any
  type) on or above the diagonal, and the symmetric matrix they determine.
* `TauCeti.symmetricCoordinates` — the continuous linear equivalence with `upperTriangle p → ℝ`.
* `TauCeti.symmetricCoordinatesMeasurableEquiv` — its measurable-equivalence form.
* `TauCeti.symmetricBasis` — the basis dual to the upper-triangular coordinates.
* `TauCeti.symmetricFinOneEquiv` — the identification of `1 × 1` symmetric matrices with `ℝ`.
* `TauCeti.symmetricTrace` — the trace as a continuous linear functional.
* `TauCeti.finrank_symmetricMatrix` — the dimension is `p * (p + 1) / 2`.
* `selfAdjoint.inner_eq_trace_mul`, `selfAdjoint.norm_sq_eq_trace_sq` — the Frobenius pairing is
  the trace pairing and the squared norm is `tr(A ^ 2)`, with continuity lemmas
  `selfAdjoint.continuous_trace_mul_coe` and `selfAdjoint.continuous_exp_trace_mul_coe`.
* `TauCeti.symmetricEntry` — the symmetric matrix representing evaluation at an entry under the
  trace pairing, with `TauCeti.trace_symmetricEntry_mul` and
  `TauCeti.trace_symmetricEntry_mul_mul_symmetricEntry_mul`.
-/

public section

noncomputable section

open MeasureTheory Module

open scoped RealInnerProductSpace

namespace TauCeti

/-- The index type for the on-or-above-diagonal positions of a `p × p` matrix. A symmetric
matrix is determined by these entries, and `TauCeti.symmetricCoordinates` reads them off. -/
abbrev upperTriangle (p : ℕ) := {ij : Fin p × Fin p // ij.1 ≤ ij.2}

/-- There are `p * (p + 1) / 2` on-or-above-diagonal positions in a `p × p` matrix. -/
theorem card_upperTriangle (p : ℕ) : Fintype.card (upperTriangle p) = p * (p + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin p)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

section instances
variable (p : ℕ)
instance symmetricMatrixNormedAddCommGroup :
    NormedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixNormedAddCommGroup (𝕜 := ℝ) (ι := Fin p)
instance symmetricMatrixInnerProductSpace :
    InnerProductSpace ℝ (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixInnerProductSpace p ℝ
instance symmetricMatrixIsUniformAddGroup :
    IsUniformAddGroup (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixIsUniformAddGroup p ℝ
instance symmetricMatrixSecondCountableTopology :
    SecondCountableTopology (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixSecondCountableTopology p ℝ
instance symmetricMatrixCompleteSpace :
    CompleteSpace (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixCompleteSpace p ℝ
instance symmetricMatrixContinuousENorm :
    ContinuousENorm (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixContinuousENorm p ℝ
instance symmetricMatrixBorelSpace :
    BorelSpace (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  selfAdjointMatrixBorelSpace p ℝ
end instances

end TauCeti

/-! ### Upper-triangular entries of a square matrix -/

namespace Matrix

open TauCeti

variable {R : Type*} {p : ℕ}

/-- The entries on and above the diagonal of a `p × p` matrix, indexed by
`TauCeti.upperTriangle p`. -/
def upperEntries (A : Matrix (Fin p) (Fin p) R) : upperTriangle p → R :=
  fun ij ↦ A ij.val.1 ij.val.2

/-- The symmetric `p × p` matrix with prescribed entries on and above the diagonal: the entry at
`(i, j)` is the coordinate at `(min i j, max i j)`. -/
def ofUpperEntries (u : upperTriangle p → R) : Matrix (Fin p) (Fin p) R :=
  of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (not_le.1 h).le⟩

@[simp]
theorem upperEntries_apply (A : Matrix (Fin p) (Fin p) R) (ij : upperTriangle p) :
    upperEntries A ij = A ij.val.1 ij.val.2 :=
  (rfl)

theorem ofUpperEntries_apply (u : upperTriangle p → R) (i j : Fin p) :
    ofUpperEntries u i j =
      if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (not_le.1 h).le⟩ :=
  (rfl)

/-- On and above the diagonal, `ofUpperEntries u` has the prescribed entries. -/
theorem ofUpperEntries_apply_of_le (u : upperTriangle p → R) {i j : Fin p} (h : i ≤ j) :
    ofUpperEntries u i j = u ⟨(i, j), h⟩ := by
  rw [ofUpperEntries_apply, dite_eq_left h]

/-- On and below the diagonal, `ofUpperEntries u` has the prescribed entries reflected across the
diagonal. -/
theorem ofUpperEntries_apply_of_ge (u : upperTriangle p → R) {i j : Fin p} (h : j ≤ i) :
    ofUpperEntries u i j = u ⟨(j, i), h⟩ := by
  rcases h.lt_or_eq with h | rfl
  · rw [ofUpperEntries_apply, dite_eq_right (not_le.2 h)]
  · exact ofUpperEntries_apply_of_le u le_rfl

/-- The matrix `ofUpperEntries u` is symmetric. -/
@[simp]
theorem transpose_ofUpperEntries (u : upperTriangle p → R) :
    (ofUpperEntries u)ᵀ = ofUpperEntries u := by
  ext i j
  rcases le_total i j with h | h
  · rw [transpose_apply, ofUpperEntries_apply_of_ge u h, ofUpperEntries_apply_of_le u h]
  · rw [transpose_apply, ofUpperEntries_apply_of_le u h, ofUpperEntries_apply_of_ge u h]

/-- Reading off the upper-triangular entries of `ofUpperEntries u` recovers `u`. -/
@[simp]
theorem upperEntries_ofUpperEntries (u : upperTriangle p → R) :
    upperEntries (ofUpperEntries u) = u := by
  ext ij
  rw [upperEntries_apply, ofUpperEntries_apply_of_le u ij.property]

/-- A symmetric matrix is recovered from its upper-triangular entries. -/
theorem ofUpperEntries_upperEntries {A : Matrix (Fin p) (Fin p) R} (hA : Aᵀ = A) :
    ofUpperEntries (upperEntries A) = A := by
  ext i j
  rcases le_total i j with h | h
  · rw [ofUpperEntries_apply_of_le _ h, upperEntries_apply]
  · rw [ofUpperEntries_apply_of_ge _ h, upperEntries_apply, ← transpose_apply A i j, hA]

theorem continuous_upperEntries [TopologicalSpace R] :
    Continuous (upperEntries (R := R) (p := p)) :=
  continuous_pi fun ij ↦ (continuous_apply ij.val.2).comp (continuous_apply ij.val.1)

theorem continuous_ofUpperEntries [TopologicalSpace R] :
    Continuous (ofUpperEntries (R := R) (p := p)) :=
  continuous_matrix fun i j ↦ by
    rw [funext fun u ↦ ofUpperEntries_apply u i j]
    split_ifs <;> exact continuous_apply _

end Matrix

/-! ### Symmetry of the entries -/

namespace selfAdjoint

/-- The entries of a symmetric matrix are unchanged by swapping the two indices. -/
theorem coe_apply_comm {p : ℕ} (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
    (i j : Fin p) :
    (A : Matrix (Fin p) (Fin p) ℝ) i j = (A : Matrix (Fin p) (Fin p) ℝ) j i := by
  simpa using (isHermitian_coe A).apply j i

open scoped Matrix in
/-- An element of the symmetric subspace is fixed by transposition. -/
@[simp]
theorem transpose_coe {p : ℕ} (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (A : Matrix (Fin p) (Fin p) ℝ)ᵀ = (A : Matrix (Fin p) (Fin p) ℝ) :=
  (Matrix.isHermitian_iff_isSymm.1 (isHermitian_coe A)).eq

end selfAdjoint

namespace TauCeti

/-! ### Upper-triangular coordinates -/

section coordinates

variable (p : ℕ)

/-- The continuous linear equivalence reading off the on-or-above-diagonal entries of a
symmetric matrix. Its inverse reconstructs the matrix by reflecting them across the diagonal.

This coordinate system fixes the normalization of `TauCeti.symmetricLebesgue`. -/
def symmetricCoordinates :
    (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ≃L[ℝ] (upperTriangle p → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun A := Matrix.upperEntries (A : Matrix (Fin p) (Fin p) ℝ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun x := ⟨Matrix.ofUpperEntries x,
        Matrix.isHermitian_iff_isSymm.2 (Matrix.transpose_ofUpperEntries x)⟩
      left_inv A := Subtype.ext (Matrix.ofUpperEntries_upperEntries (selfAdjoint.transpose_coe A))
      right_inv := Matrix.upperEntries_ofUpperEntries }

@[simp]
theorem symmetricCoordinates_apply (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
    (ij : upperTriangle p) :
    symmetricCoordinates p A ij = (A : Matrix (Fin p) (Fin p) ℝ) ij.val.1 ij.val.2 :=
  (rfl)

@[simp]
theorem coe_symmetricCoordinates_symm_apply_of_le (x : upperTriangle p → ℝ) {i j : Fin p}
    (h : i ≤ j) :
    ((symmetricCoordinates p).symm x : Matrix (Fin p) (Fin p) ℝ) i j = x ⟨(i, j), h⟩ :=
  Matrix.ofUpperEntries_apply_of_le x h

@[simp]
theorem coe_symmetricCoordinates_symm_apply_of_ge (x : upperTriangle p → ℝ) {i j : Fin p}
    (h : j ≤ i) :
    ((symmetricCoordinates p).symm x : Matrix (Fin p) (Fin p) ℝ) i j = x ⟨(j, i), h⟩ :=
  Matrix.ofUpperEntries_apply_of_ge x h

/-- The measurable equivalence induced by `TauCeti.symmetricCoordinates`. -/
def symmetricCoordinatesMeasurableEquiv :
    (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ≃ᵐ (upperTriangle p → ℝ) :=
  (symmetricCoordinates p).toHomeomorph.toMeasurableEquiv

@[simp]
theorem symmetricCoordinatesMeasurableEquiv_coe :
    (symmetricCoordinatesMeasurableEquiv p : _ → upperTriangle p → ℝ) =
      symmetricCoordinates p :=
  (rfl)

@[simp]
theorem symmetricCoordinatesMeasurableEquiv_symm_coe :
    ((symmetricCoordinatesMeasurableEquiv p).symm : (upperTriangle p → ℝ) → _) =
      (symmetricCoordinates p).symm :=
  (rfl)

/-- The symmetric subspace has dimension `p * (p + 1) / 2`. -/
theorem finrank_symmetricMatrix :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) =
      p * (p + 1) / 2 := by
  rw [(symmetricCoordinates p).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_upperTriangle]

/-- The basis of the symmetric subspace dual to the upper-triangular coordinates: its vector at
an on-or-above-diagonal position is the symmetric matrix carrying a one at that position and at
its mirror image, and nothing else. -/
def symmetricBasis :
    Basis (upperTriangle p) ℝ (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  (Pi.basisFun ℝ (upperTriangle p)).map (symmetricCoordinates p).symm.toLinearEquiv

theorem symmetricBasis_apply (ij : upperTriangle p) :
    symmetricBasis p ij = (symmetricCoordinates p).symm (Pi.single ij 1) := by
  simp [symmetricBasis]

/-- The coordinates of a symmetric matrix in `TauCeti.symmetricBasis` are its
on-or-above-diagonal entries. -/
@[simp]
theorem symmetricBasis_repr (x : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
    (ij : upperTriangle p) :
    (symmetricBasis p).repr x ij = (x : Matrix (Fin p) (Fin p) ℝ) ij.val.1 ij.val.2 := by
  simp [symmetricBasis]

theorem coe_symmetricBasis_apply_of_le (ij : upperTriangle p) {k l : Fin p} (h : k ≤ l) :
    ((symmetricBasis p ij : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) k l = if ij = ⟨(k, l), h⟩ then 1 else 0 := by
  rw [symmetricBasis_apply, coe_symmetricCoordinates_symm_apply_of_le p _ h, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

theorem coe_symmetricBasis_apply_of_ge (ij : upperTriangle p) {k l : Fin p} (h : l ≤ k) :
    ((symmetricBasis p ij : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) k l = if ij = ⟨(l, k), h⟩ then 1 else 0 := by
  rw [symmetricBasis_apply, coe_symmetricCoordinates_symm_apply_of_ge p _ h, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- On the diagonal, the coordinate basis vector is a single matrix unit. -/
theorem coe_symmetricBasis_diag (i : Fin p) :
    ((symmetricBasis p ⟨(i, i), le_rfl⟩ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
      Matrix (Fin p) (Fin p) ℝ) = Matrix.single i i 1 := by
  ext k l
  rw [Matrix.single_apply]
  rcases le_total k l with h | h
  · rw [coe_symmetricBasis_apply_of_le _ _ h]
    simp [Subtype.ext_iff, Prod.ext_iff]
  · rw [coe_symmetricBasis_apply_of_ge _ _ h]
    simp [Subtype.ext_iff, Prod.ext_iff, and_comm]

/-- Off the diagonal, the coordinate basis vector is a symmetrized pair of matrix units. -/
theorem coe_symmetricBasis_offDiag {i j : Fin p} (hij : i ≤ j) (hne : i ≠ j) :
    ((symmetricBasis p ⟨(i, j), hij⟩ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
      Matrix (Fin p) (Fin p) ℝ) = Matrix.single i j 1 + Matrix.single j i 1 := by
  ext k l
  rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
  rcases le_total k l with h | h
  · have h2 : ¬(j = k ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact hne (le_antisymm hij h)
    rw [coe_symmetricBasis_apply_of_le _ _ h, ite_eq_right h2, add_zero]
    simp [Subtype.ext_iff, Prod.ext_iff]
  · have h2 : ¬(i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact hne (le_antisymm hij h)
    rw [coe_symmetricBasis_apply_of_ge _ _ h, ite_eq_right h2, zero_add]
    simp [Subtype.ext_iff, Prod.ext_iff, and_comm]

end coordinates

/-! ### The one-dimensional carrier -/

/-- In dimension one there is a single on-or-above-diagonal position. -/
instance uniqueUpperTriangleOne : Unique (upperTriangle 1) where
  default := ⟨(0, 0), le_rfl⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- **A `1 × 1` symmetric matrix is its single entry.** This is the upper-triangular coordinate
system `TauCeti.symmetricCoordinates` in dimension one, with the single coordinate read as a real
number rather than as a function on a one-element index type. It is the identification under which
a one-dimensional symmetric-matrix law becomes a law on `ℝ`. -/
def symmetricFinOneEquiv : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ≃L[ℝ] ℝ :=
  (symmetricCoordinates 1).trans (ContinuousLinearEquiv.funUnique (upperTriangle 1) ℝ ℝ)

@[simp]
theorem symmetricFinOneEquiv_apply (A : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :
    symmetricFinOneEquiv A = (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have hdefault : (default : upperTriangle 1) = ⟨(0, 0), le_rfl⟩ := Subsingleton.elim _ _
  rw [symmetricFinOneEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_funUnique, Function.eval, hdefault, symmetricCoordinates_apply]

@[simp]
theorem coe_symmetricFinOneEquiv_symm_apply (x : ℝ) (i j : Fin 1) :
    ((symmetricFinOneEquiv.symm x : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :
        Matrix (Fin 1) (Fin 1) ℝ) i j = x := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [symmetricFinOneEquiv, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.coe_funUnique_symm, coe_symmetricCoordinates_symm_apply_of_le 1 _ le_rfl,
    Function.const_apply]

/-! ### The trace functional -/

/-- The trace, as a continuous linear functional on the symmetric `p × p` matrices. -/
def symmetricTrace (p : ℕ) : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap (Fin p) ℝ ℝ).comp (selfAdjoint.submodule ℝ _).subtype)

@[simp]
theorem symmetricTrace_apply {p : ℕ} (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    symmetricTrace p A = (A : Matrix (Fin p) (Fin p) ℝ).trace := by
  simp [symmetricTrace]

end TauCeti

/-! ### The trace pairing -/

namespace selfAdjoint

/-- On the symmetric subspace, the Frobenius inner product is the trace pairing. This makes
`MeasureTheory.charFun` on the subspace use the same pairing as the Wishart trace statistics. -/
theorem inner_eq_trace_mul {p : ℕ}
    (A Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ⟪A, Θ⟫ = ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace :=
  inner_eq_rclike_re_trace_mul A Θ

/-- The squared Frobenius norm of an element of the real symmetric subspace is `tr(A ^ 2)`. -/
theorem norm_sq_eq_trace_sq {p : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ‖A‖ ^ 2 = ((A : Matrix (Fin p) (Fin p) ℝ) ^ 2).trace :=
  norm_sq_eq_rclike_re_trace_sq A

/-- The trace pairing against a fixed symmetric matrix is continuous, being the Frobenius inner
product with that matrix. -/
theorem continuous_trace_mul_coe {p : ℕ}
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace := by
  simp only [← inner_eq_trace_mul]
  exact continuous_id.inner continuous_const

/-- Reading off an entry of a symmetric matrix is continuous. -/
theorem continuous_coe_apply {p : ℕ} (i j : Fin p) :
    Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
      (A : Matrix (Fin p) (Fin p) ℝ) i j :=
  continuous_subtypeVal.matrix_elem i j

/-- Reading off an entry of a symmetric matrix is measurable. -/
@[fun_prop]
theorem measurable_coe_apply {p : ℕ} (i j : Fin p) :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
      (A : Matrix (Fin p) (Fin p) ℝ) i j :=
  (continuous_coe_apply i j).measurable

/-- The exponential of a scalar multiple of the trace pairing is continuous. This is the
measurability side condition of the exponential-moment computations on the symmetric
subspace. -/
theorem continuous_exp_trace_mul_coe {p : ℕ}
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (t : ℝ) :
    Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
      Real.exp (t * ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace) :=
  (continuous_const.mul (continuous_trace_mul_coe Θ)).rexp

end selfAdjoint

namespace TauCeti

/-! ### Representers of the matrix entries -/

section symmetricEntry

variable {p : ℕ}

/-- The symmetric matrix `(Eᵢⱼ + Eⱼᵢ) / 2`, which represents evaluation at the `(i, j)` entry
under the trace pairing: `trace (symmetricEntry i j * A) = A i j` for every symmetric `A`. -/
def symmetricEntry (i j : Fin p) : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  ⟨(1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1),
    Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
      intro k l
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs <;> simp_all [eq_comm] ⟩

theorem coe_symmetricEntry (i j : Fin p) :
    ((symmetricEntry i j : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) =
      (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) :=
  (rfl)

/-- Pairing a Hermitian matrix with `TauCeti.symmetricEntry i j` under the trace reads off its
`(i, j)` entry. -/
theorem trace_symmetricEntry_mul (i j : Fin p) {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    (((symmetricEntry i j : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) * A).trace = A i j := by
  rw [coe_symmetricEntry, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp only [smul_eq_mul]
  have hsym : A j i = A i j := by simpa using hA.apply i j
  rw [hsym]
  ring

/-- The trace pairing of `TauCeti.symmetricEntry i j` with an element of the symmetric subspace is
its `(i, j)` entry. -/
@[simp]
theorem trace_symmetricEntry_mul_coe (i j : Fin p)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (((symmetricEntry i j : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace =
      (A : Matrix (Fin p) (Fin p) ℝ) i j :=
  trace_symmetricEntry_mul i j (selfAdjoint.isHermitian_coe A)

/-- The bilinear map `(M, N) ↦ trace (M * S * N * S)` at two entry representers, for a Hermitian
`S`. -/
theorem trace_symmetricEntry_mul_mul_symmetricEntry_mul (i j k l : Fin p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsHermitian) :
    (((symmetricEntry i j : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) * S *
      ((symmetricEntry k l : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ) * S).trace =
      (S i k * S j l + S i l * S j k) / 2 := by
  rw [coe_symmetricEntry, coe_symmetricEntry]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_add, Matrix.single_mul_mul_single, Matrix.trace_single_mul]
  have hsym (a b : Fin p) : S a b = S b a := by simpa using hS.apply b a
  rw [hsym j k, hsym l i, hsym j l, hsym k i, hsym i l, hsym k j]
  ring

end symmetricEntry

end TauCeti
