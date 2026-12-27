/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
public import TauCeti.LinearAlgebra.Matrix.TensorProduct
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Block-scalar similitudes

Over a commutative ring `R` an invertible `2 × 2` matrix `g = [[a, b], [c, d]]` gives the block
matrix

```text
g ⊗ 1 = [[a • 1, b • 1], [c • 1, d • 1]]
```

in `GL (l ⊕ l) R`, and `(g ⊗ 1) J (g ⊗ 1)ᵀ = det g • J`. So `g ↦ g ⊗ 1` is a homomorphism from
`GL₂(R)` to the symplectic similitude group `GSp(l ⊕ l, R)`, and for nonempty `l` its multiplier is
the determinant. In terms of the symplectic space `R² ⊗ Rˡ` it is the action on the first factor. It
carries `diag(1, c)` to the Siegel cocharacter and `[[0, 1], [-1, 0]]` to `-J`. On all `2 × 2`
matrices, invertible or not, `g ↦ g ⊗ 1` is a homomorphism of `R`-algebras, and this only needs a
commutative semiring `R`.

## Main definitions

* `TauCeti.GSp.blockScalarMatrix`: the algebra homomorphism `g ↦ g ⊗ 1` on `2 × 2` matrices, and
  `TauCeti.GSp.blockScalarMatrixFin`: the same in `Fin (m + m)` coordinates.
* `TauCeti.GSp.blockScalar`: the homomorphism `GL₂(R) →* GSp(l ⊕ l, R)`, `g ↦ g ⊗ 1`.
* `TauCeti.GSp.blockScalarFin`: the same homomorphism in `Fin (m + m)` coordinates.

## Main results

* `TauCeti.GSp.multiplier_blockScalar`: for nonempty `l` the multiplier of `g ⊗ 1` is `det g`.
* `TauCeti.GSp.blockScalarMatrixFin_mul_JFin_mul_transpose`: `(g ⊗ 1) Jₘ (g ⊗ 1)ᵀ = det g • Jₘ` for
  `TauCeti.JFin`, in every rank and for every `2 × 2` matrix `g`.
-/

public section

open Matrix

namespace TauCeti.GSp

section Sum

variable (l : Type*) [DecidableEq l] [Fintype l]

section Semiring

variable {R : Type*} [CommSemiring R]

/-- **The block-scalar matrix `g ⊗ 1`** of a `2 × 2` matrix `g`, as a homomorphism of algebras: the
Kronecker product with the identity, indexed by `l ⊕ l`. -/
def blockScalarMatrix : Matrix (Fin 2) (Fin 2) R →ₐ[R] Matrix (l ⊕ l) (l ⊕ l) R :=
  (reindexAlgEquiv R R ((finTwoEquiv.prodCongr (.refl l)).trans
    (Equiv.boolProdEquivSum l))).toAlgHom.comp (kroneckerOneAlgHom R l)

variable {l} in
/-- The matrix `g ⊗ 1`, in blocks. -/
@[simp]
theorem blockScalarMatrix_apply (g : Matrix (Fin 2) (Fin 2) R) :
    blockScalarMatrix l g =
      fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) := by
  ext (i | i) (j | j) <;> simp [blockScalarMatrix, finTwoEquiv]

end Semiring

variable {R : Type*} [CommRing R]

/-- **Block-scalar similitudes**: the homomorphism `g ↦ g ⊗ 1` from `GL₂(R)` to the symplectic
similitude group, sending `[[a, b], [c, d]]` to `[[a • 1, b • 1], [c • 1, d • 1]]`. -/
def blockScalar : GL (Fin 2) R →* GSp l R :=
  (Units.map (MonoidHom.ofClass (blockScalarMatrix l))).codRestrict _ fun g ↦
    mem_iff.2 ⟨GeneralLinearGroup.det g, by
      rw [Units.coe_map, MonoidHom.coe_ofClass, blockScalarMatrix_apply]
      exact fromBlocks_smul_one_mul_J_mul_transpose g.val⟩

variable {l}

/-- The matrix of `blockScalar l g` is `g ⊗ 1`, in blocks. -/
@[simp]
theorem coe_blockScalar (g : GL (Fin 2) R) :
    ((blockScalar l g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) := by
  rw [blockScalar, MonoidHom.codRestrict_apply, Units.coe_map, MonoidHom.coe_ofClass,
    blockScalarMatrix_apply]

/-- **The multiplier of a block-scalar similitude is the determinant.** -/
@[simp]
theorem multiplier_blockScalar [Nonempty l] (g : GL (Fin 2) R) :
    multiplier l R (blockScalar l g) = GeneralLinearGroup.det g := by
  rw [multiplier_eq_iff, coe_blockScalar]
  exact fromBlocks_smul_one_mul_J_mul_transpose g.val

/-- Block-scalar similitudes commute with change of the coefficient ring. -/
@[simp]
theorem map_blockScalar {S : Type*} [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    map l f (blockScalar l g) = blockScalar l (GeneralLinearGroup.map f g) := by
  refine Subtype.ext (Units.ext ?_)
  simp [fromBlocks_map, Matrix.map_smul', Matrix.map_one]

end Sum

section FinIndex

variable (m : ℕ)

section Semiring

variable {R : Type*} [CommSemiring R]

/-- **The block-scalar matrix `g ⊗ 1` in `Fin (m + m)` coordinates**:
`TauCeti.GSp.blockScalarMatrix`, reindexed along `finSumFinEquiv` as `TauCeti.JFin` is. -/
def blockScalarMatrixFin : Matrix (Fin 2) (Fin 2) R →ₐ[R] Matrix (Fin (m + m)) (Fin (m + m)) R :=
  (reindexAlgEquiv R R finSumFinEquiv).toAlgHom.comp (blockScalarMatrix (Fin m))

variable {m}

/-- The matrix `g ⊗ 1` in `Fin (m + m)` coordinates, in blocks. -/
@[simp]
theorem blockScalarMatrixFin_apply (g : Matrix (Fin 2) (Fin 2) R) :
    blockScalarMatrixFin m g =
      (fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp [blockScalarMatrixFin]

/-- For `m = 1` the block-scalar matrix `g ⊗ 1` is `g`. -/
theorem blockScalarMatrixFin_one (g : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R) :
    blockScalarMatrixFin 1 g = g := by
  rw [blockScalarMatrixFin_apply]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> obtain rfl := Subsingleton.elim i 0 <;>
    obtain rfl := Subsingleton.elim j 0 <;>
    simp only [submatrix_apply, Equiv.symm_apply_apply] <;> simp <;> rfl

end Semiring

variable {m} {R : Type*} [CommRing R]

/-- **Block-scalar matrices scale `Jₘ` by the determinant**: `(g ⊗ 1) Jₘ (g ⊗ 1)ᵀ = det g • Jₘ` for
every `2 × 2` matrix `g`, which need not be invertible. -/
theorem blockScalarMatrixFin_mul_JFin_mul_transpose (g : Matrix (Fin 2) (Fin 2) R) :
    blockScalarMatrixFin m g * JFin m R * (blockScalarMatrixFin m g)ᵀ = g.det • JFin m R := by
  rw [blockScalarMatrixFin_apply, JFin_eq_submatrix, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, fromBlocks_smul_one_mul_J_mul_transpose]
  -- `(c • X).submatrix e e` is `c • X.submatrix e e`.
  exact congrFun (congrFun (submatrix_smul g.det (J (Fin m) R)) _) _

/-- The block-scalar matrix of `[[0, 1], [-1, 0]]` is `-Jₘ`. -/
theorem blockScalarMatrixFin_eq_neg_JFin :
    blockScalarMatrixFin m !![0, 1; -1, 0] = -JFin m R := by
  rw [blockScalarMatrixFin_apply, JFin_eq_submatrix, J]
  ext i j
  rcases h : finSumFinEquiv.symm i with a | a <;> rcases h' : finSumFinEquiv.symm j with b | b <;>
    simp [h, h']

variable (m) in
/-- **Block-scalar similitudes in `Fin (m + m)` coordinates**: `TauCeti.GSp.blockScalar`, reindexed
along `finSumFinEquiv` as `TauCeti.JFin` is. -/
def blockScalarFin : GL (Fin 2) R →* GL (Fin (m + m)) R :=
  (GeneralLinearGroup.reindex R finSumFinEquiv).toMonoidHom.comp
    ((GSp (Fin m) R).subtype.comp (blockScalar (Fin m)))

/-- The matrix of `blockScalarFin m g` is `g ⊗ 1`, in blocks. -/
@[simp]
theorem coe_blockScalarFin (g : GL (Fin 2) R) :
    (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R) =
      (fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp [blockScalarFin]

/-- The matrix of `blockScalarFin m g` is the value of `blockScalarMatrixFin m` at the matrix
of `g`. -/
theorem coe_blockScalarFin_eq_blockScalarMatrixFin (g : GL (Fin 2) R) :
    (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R) = blockScalarMatrixFin m g.val := by
  rw [coe_blockScalarFin, blockScalarMatrixFin_apply]

/-- **Block-scalar similitudes scale `Jₘ` by the determinant**. -/
theorem blockScalarFin_mul_JFin_mul_transpose (g : GL (Fin 2) R) :
    (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R) * JFin m R *
        (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R)ᵀ =
      (GeneralLinearGroup.det g : R) • JFin m R := by
  rw [coe_blockScalarFin_eq_blockScalarMatrixFin, blockScalarMatrixFin_mul_JFin_mul_transpose,
    GeneralLinearGroup.val_det_apply]

/-- Block-scalar similitudes in `Fin (m + m)` coordinates commute with change of the coefficient
ring. -/
@[simp]
theorem map_blockScalarFin {S : Type*} [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    GeneralLinearGroup.map f (blockScalarFin m g) =
      blockScalarFin m (GeneralLinearGroup.map f g) := by
  simp only [blockScalarFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← GeneralLinearGroup.reindex_map, Subgroup.coe_subtype, ← coe_map, map_blockScalar]

/-- The block-scalar matrix of `diag(1, c)` is the value of the Siegel cocharacter at `c`. -/
theorem blockScalarFin_diagonal_one (c : Rˣ) :
    blockScalarFin m (GeneralLinearGroup.diagonal ![1, c]) = siegelCocharacterFin m c := by
  refine Units.ext ?_
  simp

/-- For `m = 1` a block-scalar matrix is the given `2 × 2` matrix. -/
@[simp]
theorem blockScalarFin_one (g : GL (Fin (1 + 1)) R) : blockScalarFin 1 g = g :=
  Units.ext ((coe_blockScalarFin_eq_blockScalarMatrixFin g).trans (blockScalarMatrixFin_one g.val))

end FinIndex

end TauCeti.GSp
