/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RepresentationTheory.Basic

/-!
# Bilinear forms and orbit column sums of matrices under group actions

Precomposing a bilinear form on the free module `R[I]` with the linearized monoid actions
`Representation.ofMulAction R Γ I g` and `Representation.ofMulAction R Δ I h` corresponds to
reindexing its matrix in the standard basis `MonoidAlgebra.basis I R` by `(g • ·)` on rows and
`(h • ·)` on columns. In particular, a matrix invariant under the action of `g` on rows and `h` on
columns yields a bilinear form preserved by `Representation.ofMulAction R Γ I g` and
`Representation.ofMulAction R Δ I h`. This holds for monoid actions over any commutative semiring,
without assuming that the action maps are bijective.

For a group `Γ` acting on row indices `I` (finite) and column indices `J`, `Matrix.orbitColumnSum`
sums a column of a matrix `A : Matrix I J M` over a row orbit at a chosen representative of the
column orbit; when `A (g • i) (g • j) = A i j` for all `g` and `i` (invariance under the diagonal
action at column `j`), this sum is independent of the chosen representative. Scaling each row by
the ring inverse of the row orbit's size gives `Matrix.orbitColumnAvg`.

## Main results

* `LinearMap.BilinForm.toMatrix_comp_ofMulAction`: the matrix of a bilinear form precomposed with
  `Representation.ofMulAction` is the submatrix reindexed by the actions.
* `Matrix.toBilin_comp_ofMulAction`: precomposing `Matrix.toBilin (MonoidAlgebra.basis I R) A`
  with `Representation.ofMulAction` gives the bilinear form of `A.submatrix (g • ·) (h • ·)`.
* `Matrix.toBilin_comp_ofMulAction_eq_self_iff`: precomposing `Matrix.toBilin` with
  `Representation.ofMulAction` fixes the form if and only if the matrix is invariant under the
  corresponding index actions.
* `Matrix.toBilin_ofMulAction`: pointwise invariance of `Matrix.toBilin (MonoidAlgebra.basis I R) A`
  under `Representation.ofMulAction` when `A (g • i) (h • j) = A i j`.
* `Matrix.orbitColumnSum`, `Matrix.orbitColumnSum_def`, `Matrix.orbitColumnSum_eq_sum`:
  row-orbit column sums of a rectangular matrix and their representative independence when
  `A (g • i) (g • j) = A i j` for all `g` and `i` (invariance under the diagonal action at
  column `j`).
* `Matrix.orbitColumnAvg`, `Matrix.orbitColumnAvg_apply`: the matrix of orbit column sums scaled
  by the ring inverse of each row orbit's size.
-/

public section

open MonoidAlgebra MulAction Representation

section BilinForm

variable {R Γ Δ I : Type*} [CommSemiring R] [Monoid Γ] [MulAction Γ I]
  [Monoid Δ] [MulAction Δ I] [Fintype I] [DecidableEq I]

namespace LinearMap.BilinForm

/-- Precomposing a bilinear form on `R[I]` with linearized monoid actions reindexes its matrix in
the standard basis by the actions on rows and columns. -/
@[simp]
theorem toMatrix_comp_ofMulAction (B : LinearMap.BilinForm R R[I]) (g : Γ) (h : Δ) :
    (B.comp (ofMulAction R Γ I g) (ofMulAction R Δ I h)).toMatrix (MonoidAlgebra.basis I R) =
      (B.toMatrix (MonoidAlgebra.basis I R)).submatrix (g • ·) (h • ·) := by
  ext i j
  simp [MonoidAlgebra.basis_apply]

end LinearMap.BilinForm

namespace Matrix

/-- Precomposing `Matrix.toBilin (MonoidAlgebra.basis I R) A` with linearized monoid actions gives
the bilinear form of the reindexed matrix `A.submatrix (g • ·) (h • ·)`. -/
@[simp]
theorem toBilin_comp_ofMulAction (A : Matrix I I R) (g : Γ) (h : Δ) :
    (toBilin (MonoidAlgebra.basis I R) A).comp
        (ofMulAction R Γ I g) (ofMulAction R Δ I h) =
      toBilin (MonoidAlgebra.basis I R) (A.submatrix (g • ·) (h • ·)) := by
  apply (LinearMap.BilinForm.toMatrix (MonoidAlgebra.basis I R)).injective
  simp

/-- Precomposing `Matrix.toBilin (MonoidAlgebra.basis I R) A` with linearized monoid actions fixes
the bilinear form if and only if `A` is invariant under the corresponding action on rows and
columns. -/
theorem toBilin_comp_ofMulAction_eq_self_iff (A : Matrix I I R) (g : Γ) (h : Δ) :
    (toBilin (MonoidAlgebra.basis I R) A).comp
        (ofMulAction R Γ I g) (ofMulAction R Δ I h) =
      toBilin (MonoidAlgebra.basis I R) A ↔
    ∀ i j, A (g • i) (h • j) = A i j := by
  simp only [toBilin_comp_ofMulAction, EmbeddingLike.apply_eq_iff_eq, ← Matrix.ext_iff,
    Matrix.submatrix_apply]

/-- A matrix invariant under the action of `g` on its row indices and `h` on its column indices
induces a bilinear form preserved by `ofMulAction R Γ I g` and `ofMulAction R Δ I h`. The action
maps need not be bijective. -/
theorem toBilin_ofMulAction (A : Matrix I I R) {g : Γ} {h : Δ}
    (hact : ∀ i j, A (g • i) (h • j) = A i j) (x y : R[I]) :
    toBilin (MonoidAlgebra.basis I R) A
        (ofMulAction R Γ I g x) (ofMulAction R Δ I h y) =
      toBilin (MonoidAlgebra.basis I R) A x y := by
  rw [← LinearMap.BilinForm.comp_apply, (toBilin_comp_ofMulAction_eq_self_iff A g h).mpr hact]

end Matrix

end BilinForm

namespace Matrix

section OrbitColumnSum

variable {Γ I J M : Type*} [Group Γ] [MulAction Γ I] [MulAction Γ J] [Fintype I] [AddCommMonoid M]

open Classical in
/-- The sum of one column over a row orbit, evaluated at a representative of the column orbit. -/
noncomputable def orbitColumnSum (A : Matrix I J M) (O : orbitRel.Quotient Γ I)
    (P : orbitRel.Quotient Γ J) : M :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), A i P.out

/-- The orbit column sum is the filtered row sum at the chosen column representative. -/
theorem orbitColumnSum_def (A : Matrix I J M) (O : orbitRel.Quotient Γ I)
    (P : orbitRel.Quotient Γ J) [DecidablePred fun i ↦ Quotient.mk (orbitRel Γ I) i = O] :
    orbitColumnSum A O P =
      ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), A i P.out := by
  classical
  exact Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ ↦ rfl

/-- When `A (g • i) (g • j) = A i j` for all `g` and `i` (invariance under the diagonal action at
column `j`), the orbit column sum is independent of the chosen representative of the column
orbit. -/
theorem orbitColumnSum_eq_sum (A : Matrix I J M)
    (O : orbitRel.Quotient Γ I) (P : orbitRel.Quotient Γ J)
    (j : J) (hj : Quotient.mk (orbitRel Γ J) j = P)
    (hact : ∀ (g : Γ) (i : I), A (g • i) (g • j) = A i j)
    [DecidablePred fun i ↦ Quotient.mk (orbitRel Γ I) i = O] :
    orbitColumnSum A O P =
      ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), A i j := by
  obtain ⟨g, hg⟩ : ∃ g : Γ, g • j = (Quotient.mk (orbitRel Γ J) j).out :=
    Quotient.mk_out (s := orbitRel Γ J) j
  rw [hj] at hg
  rw [orbitColumnSum_def, ← hg]
  symm
  apply Finset.sum_bij (fun i _ ↦ g • i)
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      orbitRel.Quotient.quotient_smul_eq] using hi
  · intro i _ k _ h
    exact MulAction.injective g h
  · intro i hi
    refine ⟨g⁻¹ • i, ?_, by simp⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      orbitRel.Quotient.quotient_smul_eq] using hi
  · intro i _
    exact (hact g i).symm

end OrbitColumnSum

section OrbitColumnAvg

variable {I J R : Type*} [Fintype I] [Semiring R]

/-- The matrix of orbit column sums scaled by the ring inverse of each row orbit's size. -/
noncomputable def orbitColumnAvg (Γ : Type*) [Group Γ] [MulAction Γ I] [MulAction Γ J]
    (A : Matrix I J R) : Matrix (orbitRel.Quotient Γ I) (orbitRel.Quotient Γ J) R :=
  Matrix.of fun O P ↦ Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P

/-- Entrywise formula for `Matrix.orbitColumnAvg`. -/
@[simp]
theorem orbitColumnAvg_apply {Γ : Type*} [Group Γ] [MulAction Γ I] [MulAction Γ J]
    (A : Matrix I J R) (O : orbitRel.Quotient Γ I) (P : orbitRel.Quotient Γ J) :
    orbitColumnAvg Γ A O P = Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P := by
  rw [orbitColumnAvg, of_apply]

end OrbitColumnAvg

end Matrix
