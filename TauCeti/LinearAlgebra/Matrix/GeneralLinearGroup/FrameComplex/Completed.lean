/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex

/-!
# The relative complexes of unimodular frames

Let `u` be a matrix with `q` columns in `Rᵐ ⊕ R^κ`. The frames `v` which `u` completes to a frame
`(v, u)` are closed under deleting columns, and so are those whose vectors lie in the affine
subspace `Rᵐ + d`, for a fixed `d` in `R^κ`. They form a `TauCeti.ColumnSystem`, whose augmented
chain complex is van der Kallen's relative complex `F_n^δ(u)`, with `n = card m`; his cases are
`d = 0` and `d` a standard basis vector. His frame `u` consists of vectors of `R^(∞)`; these are
finitely many vectors with finite support, so that they lie in `Rᵐ ⊕ R^κ` for some finite `κ`.

The group acting on the relative complex is the subgroup of the `g` in `GL m R` for which
`diag(g, 1)` fixes the columns of `u` (`TauCeti.columnsFixingSubgroup`).

## Main definitions

* `TauCeti.completedFrameSystem d u`: the frames with vectors in `Rᵐ + d` which `u` completes to a
  frame.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §2 (the complexes `O(X)` and Theorem 2.6).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
  [DecidableEq κ] {p q : ℕ}

/-- The unimodular frames `v` of `Rᵐ ⊕ R^κ` with vectors in the affine subspace `Rᵐ + d` which the
matrix `u` completes to a frame `(v, u)`, with the action of the subgroup of `GL m R` fixing `u`.
For `d = 0` and for `d` a standard basis vector these are van der Kallen's `F_n^0(u)` and
`F_n^1(u)`. -/
def completedFrameSystem (d : κ → R) (u : Matrix (m ⊕ κ) (Fin q) R) :
    ColumnSystem ((fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL κ R))).comp
      (columnsFixingSubgroup (fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL κ R))) u).subtype) where
  carrier p := {A | fromCols A u ∈ unimodularFrames R (m ⊕ κ) (Fin p ⊕ Fin q) ∧
    ∀ c j, A (.inr c) j = d c}
  submatrix_succAbove_mem {p A} i hA := by
    refine ⟨?_, fun c j ↦ hA.2 c _⟩
    convert submatrix_mem_unimodularFrames hA.1
      (Sum.map_injective.2 ⟨Fin.succAbove_right_injective (p := i), Function.injective_id⟩) using 1
    ext a (b | b) <;> simp
  mul_mem {p} g {A} hA := by
    refine ⟨?_, fun c j ↦ ?_⟩
    · have h := mul_mem_unimodularFrames
        (fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL κ R)) g) hA.1
      rwa [mul_fromCols, mem_columnsFixingSubgroup_iff.1 g.property] at h
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hA.2 c j

@[simp]
theorem mem_completedFrameSystem_carrier_iff {d : κ → R} {u : Matrix (m ⊕ κ) (Fin q) R}
    {A : Matrix (m ⊕ κ) (Fin p) R} :
    A ∈ (completedFrameSystem d u).carrier p ↔
      fromCols A u ∈ unimodularFrames R (m ⊕ κ) (Fin p ⊕ Fin q) ∧ ∀ c j, A (.inr c) j = d c :=
  Iff.rfl

end TauCeti
