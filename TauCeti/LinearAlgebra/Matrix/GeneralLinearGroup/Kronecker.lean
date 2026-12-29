/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.GeneralLinearGroup.TensorProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Kronecker products of invertible matrices

The Kronecker product gives the homomorphism from a product of general linear groups to the
one indexed by pairs (`Matrix.GeneralLinearGroup.kroneckerHom`), together with the induced
coordinate action on `m × n → R` (`Matrix.GeneralLinearGroup.kroneckerDistribMulAction`), where
`(g, h)` acts as `y ↦ g y hᵀ` on `m × n` matrices
(`Matrix.GeneralLinearGroup.of_curry_kroneckerHom_smul`); read along equivalences of the rows and
of the columns, the factors act through their reindexings
(`Matrix.GeneralLinearGroup.kroneckerHom_smul_equiv`, with the one-sided forms
`Matrix.GeneralLinearGroup.kroneckerHom_smul_rows_equiv` and
`Matrix.GeneralLinearGroup.kroneckerHom_smul_cols_equiv`), whose matrices are given by
`Matrix.GeneralLinearGroup.coe_reindex`.
It expresses the action on a tensor product in product-basis coordinates: under
`Matrix.GeneralLinearGroup.toLin`, `kroneckerHom` is the tensor product of automorphisms
(`Matrix.GeneralLinearGroup.toLin_kroneckerHom`).
Entrywise ring homomorphisms commute with it (`RingHom.map_kroneckerHom`), and its determinant is
`(det g₁)^|n| (det g₂)^|m|` (`Matrix.GeneralLinearGroup.det_kroneckerHom`).
If one factor is block diagonal, so is the product, along the induced splitting of the pairs
(`Matrix.GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_left`,
`Matrix.GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_right`).
Exchanging the two factors of the index set exchanges the two arguments of `kroneckerHom`
(`Matrix.GeneralLinearGroup.kroneckerHom_smul_comp_swap`).
-/

public section

open scoped Kronecker

namespace Matrix.GeneralLinearGroup

section

variable {R S a b c d e : Type*} [CommSemiring R] [CommSemiring S]
  [Fintype a] [Fintype c] (f : R →+* S)

/-- The transposed change of basis cancels on the identity factor of a mapped product. -/
theorem kronecker_transpose_mul_map_kronecker_one_mul_inv_transpose
    [Fintype b] [DecidableEq c]
    (P : Matrix d a S) (X : Matrix a b R) (Q : GL c S) (Z : Matrix b e S) :
    (P ⊗ₖ (Q : Matrix c c S)ᵀ) *
      ((X ⊗ₖ (1 : Matrix c c R)).map f * (Z ⊗ₖ (Q⁻¹ : GL c S).valᵀ)) =
      (P * (X.map f * Z)) ⊗ₖ 1 := by
  rw [← Matrix.mul_assoc, kronecker_transpose_mul_map_kronecker, transpose_one,
    Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, ← mul_kronecker_mul, ← transpose_mul, Units.inv_mul, transpose_one,
    Matrix.mul_assoc]

end

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The Kronecker product of two invertible matrices, as a group homomorphism. -/
def kroneckerHom : GL m R × GL n R →* GL (m × n) R :=
  { toFun := fun g ↦ g.1.kronecker g.2
    map_one' := Units.ext one_kronecker_one
    map_mul' := fun g h ↦ Units.ext <|
      mul_kronecker_mul (g.1 : Matrix m m R) (h.1 : Matrix m m R)
        (g.2 : Matrix n n R) (h.2 : Matrix n n R) }

/-- The underlying matrix of `kroneckerHom` is the Kronecker product of the underlying matrices. -/
@[simp]
theorem coe_kroneckerHom (g : GL m R × GL n R) :
    (kroneckerHom g : Matrix (m × n) (m × n) R) =
      (g.1 : Matrix m m R) ⊗ₖ (g.2 : Matrix n n R) := (rfl)

/-- The action of `(g, h)` on families indexed by `m × n` is `y ↦ g y hᵀ` on the `m × n`
matrices. -/
theorem of_curry_kroneckerHom_smul (g : GL m R) (h : GL n R) (y : m × n → R) :
    of (Function.curry (kroneckerHom (g, h) • y)) =
      (g : Matrix m m R) * of (Function.curry y) * (h : Matrix n n R)ᵀ := by
  rw [Units.smul_def, smul_eq_mulVec, coe_kroneckerHom]
  -- `y` is `uncurry (of (curry y))` and `of (curry (uncurry Z))` is `Z` by definition
  -- (`Function.uncurry_curry`, `Function.curry_uncurry`, and `of` is the identity on functions).
  exact congrArg (fun v ↦ of (Function.curry v))
    (kronecker_mulVec_uncurry (g : Matrix m m R) (of (Function.curry y)) (h : Matrix n n R))

section Block

open TauCeti

variable {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- **Kronecker products are block diagonal in the first factor**: along a splitting
`e : m₁ ⊕ m₂ ≃ m`, `diag(a₁, a₂) ⊗ b` is `diag(a₁ ⊗ b, a₂ ⊗ b)`, reindexed along the splitting
`(m₁ × n) ⊕ (m₂ × n) ≃ m × n`. -/
theorem kroneckerHom_reindexGL_fromBlocksGL_left (e : m₁ ⊕ m₂ ≃ m) (a₁ : GL m₁ R) (a₂ : GL m₂ R)
    (b : GL n R) :
    kroneckerHom (e.reindexGL R (fromBlocksGL (a₁, a₂)), b) =
      ((Equiv.sumProdDistrib m₁ m₂ n).symm.trans (e.prodCongr (.refl n))).reindexGL R
        (fromBlocksGL (kroneckerHom (a₁, b), kroneckerHom (a₂, b))) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  obtain ⟨i | i, rfl⟩ :=
    ((Equiv.sumProdDistrib m₁ m₂ n).symm.trans (e.prodCongr (.refl n))).surjective i <;>
  obtain ⟨j | j, rfl⟩ :=
    ((Equiv.sumProdDistrib m₁ m₂ n).symm.trans (e.prodCongr (.refl n))).surjective j <;>
  simp

/-- **Kronecker products are block diagonal in the second factor**: along a splitting
`e : m₁ ⊕ m₂ ≃ m`, `b ⊗ diag(a₁, a₂)` is `diag(b ⊗ a₁, b ⊗ a₂)`, reindexed along the splitting
`(n × m₁) ⊕ (n × m₂) ≃ n × m`. -/
theorem kroneckerHom_reindexGL_fromBlocksGL_right (e : m₁ ⊕ m₂ ≃ m) (a₁ : GL m₁ R) (a₂ : GL m₂ R)
    (b : GL n R) :
    kroneckerHom (b, e.reindexGL R (fromBlocksGL (a₁, a₂))) =
      ((Equiv.prodSumDistrib n m₁ m₂).symm.trans ((Equiv.refl n).prodCongr e)).reindexGL R
        (fromBlocksGL (kroneckerHom (b, a₁), kroneckerHom (b, a₂))) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  obtain ⟨i | i, rfl⟩ :=
    ((Equiv.prodSumDistrib n m₁ m₂).symm.trans ((Equiv.refl n).prodCongr e)).surjective i <;>
  obtain ⟨j | j, rfl⟩ :=
    ((Equiv.prodSumDistrib n m₁ m₂).symm.trans ((Equiv.refl n).prodCongr e)).surjective j <;>
  simp

end Block

/-- The distributive action of a monoid `G` on `m × n → R` induced by a pair of matrix
representations `σ : G →* GL m R` and `ρ : G →* GL n R` via `kroneckerHom`. -/
@[instance_reducible]
def kroneckerDistribMulAction {G : Type*} [Monoid G] (σ : G →* GL m R) (ρ : G →* GL n R) :
    DistribMulAction G (m × n → R) :=
  DistribMulAction.compHom (m × n → R)
    (Matrix.mulVecModuleEnd.comp
      ((Units.coeHom (Matrix (m × n) (m × n) R)).comp (kroneckerHom.comp (σ.prod ρ))))

/-- Evaluating `kroneckerDistribMulAction` applies the Kronecker product matrix by `mulVec`. -/
@[simp]
theorem kroneckerDistribMulAction_smul {G : Type*} [Monoid G] (σ : G →* GL m R) (ρ : G →* GL n R)
    (g : G) (w : m × n → R) :
    letI := kroneckerDistribMulAction σ ρ
    g • w = ((σ g : Matrix m m R) ⊗ₖ (ρ g : Matrix n n R)) *ᵥ w := by
  simp [MulAction.compHom_smul_def, Matrix.mulVecModuleEnd]

/-- The coordinate action `kroneckerDistribMulAction` commutes with scalar multiplication by
`R`. -/
theorem kroneckerDistribMulAction_smulCommClass {G : Type*} [Monoid G] (σ : G →* GL m R)
    (ρ : G →* GL n R) :
    letI := kroneckerDistribMulAction σ ρ
    SMulCommClass R G (m × n → R) := by
  let := kroneckerDistribMulAction σ ρ
  exact ⟨fun _ _ _ ↦ by simp [Matrix.mulVec_smul]⟩

/-- Exchanging the factors of the index set carries `(g, h)` to `(h, g)`. -/
theorem kroneckerHom_smul_comp_swap (g : GL m R) (h : GL n R) (x : n × m → R) :
    (kroneckerHom (h, g) • x) ∘ Prod.swap = kroneckerHom (g, h) • (x ∘ Prod.swap) := by
  ext ⟨i, j⟩
  simp only [Function.comp_apply, Units.smul_def, Matrix.smul_eq_mulVec, coe_kroneckerHom,
    mulVec, dotProduct, Prod.swap_prod_mk]
  exact Fintype.sum_equiv (Equiv.prodComm n m) _ _ fun p ↦ by simp [mul_comm]

section CommRing

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under `Matrix.GeneralLinearGroup.toLin`, a Kronecker product of invertible matrices is the
tensor product automorphism, transported along the identification of the tensor product of the
standard bases with the standard basis of `m × n → R`. -/
theorem toLin_kroneckerHom (g : GL m R) (h : GL n R) :
    toLin (kroneckerHom (g, h)) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun
        (LinearMap.GeneralLinearGroup.tensorProduct (toLin g) (toLin h)) := by
  let b := (Pi.basisFun R m).tensorProduct (Pi.basisFun R n)
  apply Units.ext
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  have hcoord (A : Matrix (m × n) (m × n) R) :
      A.mulVecLin (b.equivFun x) = b.equivFun (Matrix.toLin b b A x) := by
    simpa only [Matrix.mulVecLin_apply, Module.Basis.equivFun_apply] using
      (Matrix.repr_toLin b b A x).symm
  rw [coe_toLin, coe_kroneckerHom, hcoord]
  rw [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]
  simp [b, LinearMap.GeneralLinearGroup.coe_tensorProduct, Matrix.toLin_kronecker,
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply', coe_toLin]

end CommRing

/-- The determinant of the Kronecker product of `g₁ ∈ GL_m(R)` and `g₂ ∈ GL_n(R)` is
`(det g₁)^|n| (det g₂)^|m|`. -/
@[simp] theorem det_kroneckerHom {R : Type*} [CommRing R] (g : GL m R × GL n R) :
    GeneralLinearGroup.det (kroneckerHom g) =
      GeneralLinearGroup.det g.1 ^ Fintype.card n * GeneralLinearGroup.det g.2 ^ Fintype.card m :=
  Units.ext (by simp [val_det_apply, det_kronecker])

end Matrix.GeneralLinearGroup

namespace RingHom

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Entrywise application of a ring homomorphism commutes with Kronecker products of invertible
matrices. -/
@[simp]
theorem map_kroneckerHom {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (g : GL m A × GL n A) :
    Units.map (MonoidHom.ofClass (f.mapMatrix (m := m × n))) (GeneralLinearGroup.kroneckerHom g) =
      GeneralLinearGroup.kroneckerHom (Units.map (MonoidHom.ofClass (f.mapMatrix (m := m))) g.1,
        Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) g.2) :=
  Units.ext <| by simp [map_kronecker]

end RingHom

namespace Matrix.GeneralLinearGroup

variable {R S m n : Type*} [CommRing R] [CommRing S] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The matrix of a reindexed invertible matrix is the reindexed matrix. -/
theorem coe_reindex (e : m ≃ n) (g : GL m R) :
    (GeneralLinearGroup.reindex R e g).val = Matrix.reindex e e g.val := by
  simp

/-- With the rows read along `e : l ≃ m` and the columns along `e' : l' ≃ n`, the action of `(g, h)`
on `m × n` vectors is `y ↦ g y hᵀ` on `l × l'` matrices, for `g` and `h` reindexed by `e` and
`e'`. -/
theorem kroneckerHom_smul_equiv {l l' : Type*} [Fintype l] [DecidableEq l] [Fintype l']
    [DecidableEq l'] (e : l ≃ m) (e' : l' ≃ n) (g : GL m R) (h : GL n R) (y : Matrix l l' R) :
    kroneckerHom (g, h) • (fun p ↦ y (e.symm p.1) (e'.symm p.2) : m × n → R) =
      fun p ↦ ((GeneralLinearGroup.reindex R e.symm g).val * y *
        (GeneralLinearGroup.reindex R e'.symm h).valᵀ) (e.symm p.1) (e'.symm p.2) := by
  have key := of_curry_kroneckerHom_smul g h fun p : m × n ↦ y (e.symm p.1) (e'.symm p.2)
  have hy : of (Function.curry fun p : m × n ↦ y (e.symm p.1) (e'.symm p.2)) =
      y.submatrix e.symm e'.symm := by
    ext
    simp
  have hg : g.val = (GeneralLinearGroup.reindex R e.symm g).val.submatrix e.symm e.symm := by
    simp
  have hh : h.valᵀ = (GeneralLinearGroup.reindex R e'.symm h).valᵀ.submatrix e'.symm e'.symm := by
    simp
  rw [hy, hg, hh, submatrix_mul_equiv, submatrix_mul_equiv] at key
  funext p
  simpa using congrFun₂ key p.1 p.2

/-- With the rows read along `e : l ≃ m`, the action of `(g, 1)` on `m × n` vectors is left
multiplication of `l × n` matrices by `g` reindexed by `e`. -/
theorem kroneckerHom_smul_rows_equiv {l : Type*} [Fintype l] [DecidableEq l] (e : l ≃ m)
    (g : GL m R) (y : Matrix l n R) :
    kroneckerHom (g, (1 : GL n R)) • (fun p ↦ y (e.symm p.1) p.2 : m × n → R) =
      fun p ↦ ((GeneralLinearGroup.reindex R e.symm g).val * y) (e.symm p.1) p.2 := by
  simpa using kroneckerHom_smul_equiv e (.refl n) g 1 y

/-- With the columns read along `e : l ≃ n`, the action of `(1, h)` on `m × n` vectors is right
multiplication of `m × l` matrices by the transpose of `h` reindexed by `e`. -/
theorem kroneckerHom_smul_cols_equiv {l : Type*} [Fintype l] [DecidableEq l] (e : l ≃ n)
    (h : GL n R) (x : Matrix m l R) :
    kroneckerHom ((1 : GL m R), h) • (fun p ↦ x p.1 (e.symm p.2) : m × n → R) =
      fun p ↦ (x * (GeneralLinearGroup.reindex R e.symm h).valᵀ) p.1 (e.symm p.2) := by
  simpa using kroneckerHom_smul_equiv (.refl m) e 1 h x

/-- The general linear group map takes a Kronecker product to the Kronecker product of the
mapped factors. -/
@[simp] theorem map_kroneckerHom (f : R →+* S) (P : GL m R × GL n R) :
    map f (kroneckerHom P) = kroneckerHom (map f P.1, map f P.2) := by
  simp only [map_eq_unitsMap, RingHom.map_kroneckerHom]

end Matrix.GeneralLinearGroup
