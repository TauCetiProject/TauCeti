/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.Completed
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.Unimodular.List.Acyclic

/-!
# Acyclicity of the frame complexes in the stable range

Let `R` be a ring, not necessarily commutative, of Bass stable range at most `r`
(`TauCeti.HasStableRangeLE R r`, van der Kallen's condition `SR_(r+1)`). This file proves van der
Kallen's acyclicity theorem for the complexes of unimodular frames. The complex of all frames of
`Rᵐ`, and that of the frames of `Rᵐ ⊕ R` with vectors in the affine hyperplane `Rᵐ + e_*`, are exact
in every degree `p` with `p + r ≤ card m`. The relative complexes, of the frames `v` which a fixed
frame `u` completes to a frame `(v, u)`, are exact in every degree `p` with
`p + q + r ≤ card m`, where `q` is the number of columns of `u`.

In van der Kallen's notation these are the complexes `F_n^0`, `F_n^1` and `F_n^δ(u)` with
`n = card m`, for a ring satisfying `SR_(s+2)`, that is `r = s + 1`. He indexes the frames of
length `p` by their dimension `p - 1`, so that the ranges become `≤ n - 2 - s` and
`≤ n - 2 - s - q`.

The relative complexes are those of `TauCeti.completedFrameSystem d u`, where the columns of `u` lie
in `Rᵐ ⊕ R^κ` and the vectors of `v` in the affine subspace `Rᵐ + d`, for a fixed `d` in `R^κ`.

The statements for row vectors are those for the opposite ring, which has the same stable range
(`TauCeti.hasStableRangeLE_mop_iff`): the frames over `Rᵐᵒᵖ` are the transposes of the matrices over
`R` with a right inverse (`TauCeti.mem_unimodularFrames_mulOpposite_iff`).

The bound for the frames of `Rᵐ` is sharp when `R` is a field with more than two elements, where
`r = 1`: for `card m = 1` the vertices of the complex are the nonzero scalars, with no edges between
them, so that the complex is not exact in degree `1`.

## Main results

* `TauCeti.HasStableRangeLE.frameSystem_chainComplex_exactAt`: exactness for the frames of `Rᵐ`.
* `TauCeti.HasStableRangeLE.affineFrameSystem_chainComplex_exactAt`: exactness for the frames in
  `Rᵐ + e_*`.
* `TauCeti.HasStableRangeLE.completedFrameSystem_chainComplex_exactAt`: exactness for the relative
  complexes.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 2.6.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
  [DecidableEq κ] {r p q : ℕ}

variable (k : Type*) [Ring k]

/-- **Van der Kallen's acyclicity theorem, relative form.** Let `R` be a ring of Bass stable range
at most `r`, and let `u` be a matrix with `q` columns in `Rᵐ ⊕ R^κ`. The augmented complex of the
frames `v` with vectors in the affine subspace `Rᵐ + d` for which `(v, u)` is a frame is exact in
every degree `p` with `p + q + r ≤ card m`. -/
theorem HasStableRangeLE.completedFrameSystem_chainComplex_exactAt (hR : HasStableRangeLE R r)
    (d : κ → R) (u : Matrix (m ⊕ κ) (Fin q) R) (hp : p + q + r ≤ Fintype.card m) :
    ((completedFrameSystem d u).chainComplex k).ExactAt p := by
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun {s} A ↦ ?_)
    (hR.isWordExactAt_unimodularListsIn_pi k (.refl _) d (List.ofFn u.col) (by simpa using hp))
  rw [mem_completedFrameSystem_carrier_iff, mem_unimodularListsIn, ← List.ofFn_fin_append]
  refine and_comm.trans (and_congr ?_ ?_)
  · -- the columns of `(A, u)`, indexed by `Fin (s + q)`
    have h₁ : Fin.append A.col u.col = ((fromCols A u).submatrix id finSumFinEquiv.symm).col := by
      ext j i
      cases j using Fin.addCases <;> simp
    rw [h₁, isUnimodularList_ofFn_col_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ submatrix_mem_unimodularFrames h (Equiv.injective _)⟩
    simpa using submatrix_mem_unimodularFrames h (finSumFinEquiv (m := s) (n := q)).injective
  · simpa using forall_comm

/-- **Van der Kallen's acyclicity theorem for the frames of `Rᵐ`.** Over a ring of Bass stable range
at most `r`, the augmented complex of unimodular frames of `Rᵐ` is exact in every degree `p` with
`p + r ≤ card m`. -/
theorem HasStableRangeLE.frameSystem_chainComplex_exactAt (hR : HasStableRangeLE R r)
    (hp : p + r ≤ Fintype.card m) : ((frameSystem R m).chainComplex k).ExactAt p := by
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun A ↦ ?_)
    (hR.isWordExactAt_unimodularListsIn_pi k (Equiv.sumEmpty m Empty) Empty.elim [] (by simpa))
  simp [isUnimodularList_ofFn_col_iff]

/-- **Van der Kallen's acyclicity theorem for the frames in an affine hyperplane.** Over a ring of
Bass stable range at most `r`, the augmented complex of the unimodular frames of `Rᵐ ⊕ R` with
vectors in `Rᵐ + e_*` is exact in every degree `p` with `p + r ≤ card m`. -/
theorem HasStableRangeLE.affineFrameSystem_chainComplex_exactAt (hR : HasStableRangeLE R r)
    (hp : p + r ≤ Fintype.card m) : ((affineFrameSystem R m).chainComplex k).ExactAt p := by
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun A ↦ ?_)
    (hR.isWordExactAt_unimodularListsIn_pi k (.refl _) 1 [] (by simpa))
  simp [isUnimodularList_ofFn_col_iff, and_comm, Unique.forall_iff]

end TauCeti
