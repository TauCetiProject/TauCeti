/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic

/-!
# Block-scalar similitudes

Over a commutative ring `R` an invertible `2 × 2` matrix `g = [[a, b], [c, d]]` gives the block
matrix

```text
g ⊗ 1 = [[a • 1, b • 1], [c • 1, d • 1]]
```

in `GL (l ⊕ l) R`, and `(g ⊗ 1) J (g ⊗ 1)ᵀ = det g • J`. So `g ↦ g ⊗ 1` is a homomorphism from
`GL₂(R)` to the symplectic similitude group `GSp(l ⊕ l, R)` whose multiplier is the determinant. In
terms of the symplectic space `R² ⊗ Rˡ` it is the action on the first factor. It carries
`diag(1, c)` to the Siegel cocharacter and `[[0, 1], [-1, 0]]` to `-J`.

## Main definitions

* `TauCeti.GSp.blockScalar`: the homomorphism `GL₂(R) →* GSp(l ⊕ l, R)`, `g ↦ g ⊗ 1`.
* `TauCeti.GSp.blockScalarFin`: the same homomorphism in `Fin (m + m)` coordinates.

## Main results

* `TauCeti.GSp.multiplier_blockScalar`: the multiplier of `g ⊗ 1` is `det g`.
* `TauCeti.GSp.blockScalarFin_mul_JFin_mul_transpose`: the same statement for `TauCeti.JFin`.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.GSp

variable {R : Type*} [CommRing R]

section Sum

variable (l : Type*) [DecidableEq l] [Fintype l]

/-- The matrix `g ⊗ 1` as an invertible matrix indexed by `l ⊕ l`. -/
private def blockScalarGL : GL (Fin 2) R →* GL (l ⊕ l) R :=
  (((finTwoEquiv.prodCongr (.refl l)).trans (Equiv.boolProdEquivSum l)).reindexGL
    R).toMonoidHom.comp
      (GeneralLinearGroup.kroneckerHom.comp (MonoidHom.prod (MonoidHom.id _) 1))

private theorem coe_blockScalarGL (g : GL (Fin 2) R) :
    (blockScalarGL l g : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) := by
  ext (i | i) (j | j) <;> simp [blockScalarGL, finTwoEquiv]

/-- Block-scalar matrices scale the standard alternating form by the determinant. -/
private theorem fromBlocks_smul_one_mul_J_mul_transpose (g : Matrix (Fin 2) (Fin 2) R) :
    fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) * J l R *
        (fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1))ᵀ = g.det • J l R := by
  rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    det_fin_two]
  congr 1 <;> ext i j <;> simp [Matrix.one_apply] <;> split_ifs <;> ring

/-- **Block-scalar similitudes**: the homomorphism `g ↦ g ⊗ 1` from `GL₂(R)` to the symplectic
similitude group, sending `[[a, b], [c, d]]` to `[[a • 1, b • 1], [c • 1, d • 1]]`. -/
def blockScalar : GL (Fin 2) R →* GSp l R :=
  (blockScalarGL l).codRestrict _ fun g ↦ mem_iff.2 ⟨GeneralLinearGroup.det g, by
    rw [coe_blockScalarGL]
    exact fromBlocks_smul_one_mul_J_mul_transpose l g.val⟩

variable {l}

/-- The matrix of `blockScalar l g` is `g ⊗ 1`, in blocks. -/
@[simp]
theorem coe_blockScalar (g : GL (Fin 2) R) :
    ((blockScalar l g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) := by
  rw [blockScalar, MonoidHom.codRestrict_apply, coe_blockScalarGL]

/-- **The multiplier of a block-scalar similitude is the determinant.** -/
@[simp]
theorem multiplier_blockScalar [Nonempty l] (g : GL (Fin 2) R) :
    multiplier l R (blockScalar l g) = GeneralLinearGroup.det g := by
  rw [multiplier_eq_iff, coe_blockScalar]
  exact fromBlocks_smul_one_mul_J_mul_transpose l g.val

/-- Block-scalar similitudes commute with change of the coefficient ring. -/
@[simp]
theorem map_blockScalar {S : Type*} [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    map l f (blockScalar l g) = blockScalar l (GeneralLinearGroup.map f g) := by
  refine Subtype.ext (Units.ext ?_)
  simp [fromBlocks_map, Matrix.map_smul', Matrix.map_one]

end Sum

section FinIndex

variable (m : ℕ)

/-- **Block-scalar similitudes in `Fin (m + m)` coordinates**: `TauCeti.GSp.blockScalar`, reindexed
along `finSumFinEquiv` as `TauCeti.JFin` is. -/
def blockScalarFin : GL (Fin 2) R →* GL (Fin (m + m)) R :=
  (GeneralLinearGroup.reindex R finSumFinEquiv).toMonoidHom.comp
    ((GSp (Fin m) R).subtype.comp (blockScalar (Fin m)))

variable {m}

/-- The matrix of `blockScalarFin m g` is `g ⊗ 1`, in blocks. -/
@[simp]
theorem coe_blockScalarFin (g : GL (Fin 2) R) :
    (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R) =
      (fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp [blockScalarFin]

/-- **Block-scalar matrices scale `Jₘ` by the determinant**: `(g ⊗ 1) Jₘ (g ⊗ 1)ᵀ = det g • Jₘ`. -/
theorem blockScalarFin_mul_JFin_mul_transpose (g : GL (Fin 2) R) :
    (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R) * JFin m R *
        (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R)ᵀ =
      (GeneralLinearGroup.det g : R) • JFin m R := by
  rw [coe_blockScalarFin, JFin_eq_submatrix, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, fromBlocks_smul_one_mul_J_mul_transpose]
  -- `(c • X).submatrix e e` is `c • X.submatrix e e`.
  exact congrFun (congrFun (submatrix_smul (g.val.det) (J (Fin m) R)) _) _

/-- Block-scalar similitudes in `Fin (m + m)` coordinates commute with change of the coefficient
ring. -/
@[simp]
theorem map_blockScalarFin {S : Type*} [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    GeneralLinearGroup.map f (blockScalarFin m g) =
      blockScalarFin m (GeneralLinearGroup.map f g) := by
  simp only [blockScalarFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← GeneralLinearGroup.reindex_map, Subgroup.coe_subtype, ← coe_map, map_blockScalar]

/-- The block-scalar matrix of `[[0, 1], [-1, 0]]` is `-Jₘ`. -/
theorem coe_blockScalarFin_eq_neg_JFin {g : GL (Fin 2) R} (hg : g.val = !![0, 1; -1, 0]) :
    (blockScalarFin m g : Matrix (Fin (m + m)) (Fin (m + m)) R) = -JFin m R := by
  rw [coe_blockScalarFin, JFin_eq_submatrix, J, hg]
  ext i j
  rcases h : finSumFinEquiv.symm i with a | a <;> rcases h' : finSumFinEquiv.symm j with b | b <;>
    simp [h, h']

/-- The block-scalar matrix of `diag(1, c)` is the value of the Siegel cocharacter at `c`. -/
theorem blockScalarFin_diagonal_one (c : Rˣ) :
    blockScalarFin m (GeneralLinearGroup.diagonal ![1, c]) = siegelCocharacterFin m c := by
  refine Units.ext ?_
  simp

/-- For `m = 1` a block-scalar matrix is the given `2 × 2` matrix. -/
@[simp]
theorem blockScalarFin_one (g : GL (Fin (1 + 1)) R) : blockScalarFin 1 g = g := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [coe_blockScalarFin]
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> obtain rfl := Subsingleton.elim i 0 <;>
    obtain rfl := Subsingleton.elim j 0 <;>
    simp only [submatrix_apply, Equiv.symm_apply_apply] <;> simp <;> rfl

end FinIndex

end TauCeti.GSp
