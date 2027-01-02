/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Polynomial.NK1
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Polynomial.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Operators on `NK₁` defined by matrices

Let `A` be an algebra over a commutative ring `R`, and `f` a nonempty square matrix over `R`, of
size `κ`. Since the entries of `f` are central in `A`, there is a ring homomorphism from `A[X]` to
the `κ × κ` matrices over `A[X]` which sends `a ∈ A` to the scalar matrix `a` and `X` to `f X`.
Together with the Morita isomorphism it induces an endomorphism of `K₁(A[X])`, which preserves
`NK₁(A)`. This is the operator of `f` on `NK₁(A)`.

On symbols the operator sends `[1 - νX]` to `[1 - (ν ⊗ f)X]`. This class is also that of the single
invertible matrix obtained by substituting `νX` for the variable of `det(1 - t f)`, because the
matrix `1 - t f` and its determinant have the same class once `t` is nilpotent. So the operator
only depends on the reversed characteristic polynomial of `f`. It turns Kronecker products of
matrices into compositions, and block triangular matrices into products.

## Main definitions

* `TauCeti.algebraicNK1.matrixOperator`: the operator of a matrix over `R` on `NK₁(A)`.

## Main results

* `TauCeti.algebraicNK1.matrixOperator_ofNilpotent`: `[1 - νX]` goes to `[1 - (ν ⊗ f)X]`.
* `TauCeti.algebraicNK1.coe_matrixOperator_ofNilpotent`: `[1 - νX]` goes to the class of
  `det(1 - t f)` evaluated at `t = νX`.
* `TauCeti.algebraicNK1.matrixOperator_eq_of_charpolyRev_eq`: the operator only depends on
  `det(1 - t f)`.
* `TauCeti.algebraicNK1.matrixOperator_matrixOperator`,
  `TauCeti.algebraicNK1.matrixOperator_fromBlocks_zero₂₁`: Kronecker products and block triangular
  matrices.
* `TauCeti.algebraicNK1.matrixOperator_one`, `TauCeti.algebraicNK1.matrixOperator_zero`: the
  identity matrix of size `κ` acts by the power with exponent the cardinality of `κ`, and the zero
  matrix acts trivially.
* `TauCeti.algebraicNK1.map_matrixOperator`: naturality in `R` and `A`.

## References

* C. A. Weibel, *Mayer–Vietoris sequences and module structures on `NK_*`*, in: Algebraic K-theory,
  Evanston 1980, Lecture Notes in Mathematics 854 (1981), 466–493, for the action of the
  endomorphisms of finite projective `R`-modules on `NK_*(A)`.
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]

namespace algebraicNK1

variable {A : Type*} [Ring A] [Algebra R A]

/-! ### The operator of a matrix -/

variable (A) in
/-- The substitution `X ↦ fX` of a matrix `f` over `R` for the variable, as a ring homomorphism
from `A[X]` to the matrices over `A[X]`. -/
private def substHom (f : Matrix κ κ R) : A[X] →+* Matrix κ κ A[X] :=
  eval₂RingHom' ((Matrix.scalar κ).comp C) (f.map fun r ↦ monomial 1 (algebraMap R A r)) fun a ↦ by
    rw [commute_iff_eq]
    ext i j : 1
    simp [C_mul_monomial, monomial_mul_C, Algebra.commutes]

private theorem substHom_C (f : Matrix κ κ R) (a : A) :
    substHom A f (C a) = diagonal fun _ ↦ C a := by
  rw [substHom, eval₂RingHom'_apply, eval₂_C, RingHom.comp_apply, scalar_apply]

private theorem substHom_X (f : Matrix κ κ R) :
    substHom A f X = f.map fun r ↦ monomial 1 (algebraMap R A r) := by
  rw [substHom, eval₂RingHom'_apply, eval₂_X]

private theorem substHom_monomial (f : Matrix κ κ R) (a : A) :
    substHom A f (monomial 1 a) = f.map fun r ↦ monomial 1 (r • a) := by
  ext i j : 1
  simp [← C_mul_X_eq_monomial, substHom_C, substHom_X, Algebra.smul_def, Algebra.commutes,
    ← mul_assoc]

private theorem mapMatrix_constantCoeff_comp_substHom (f : Matrix κ κ R) :
    (constantCoeff (R := A)).mapMatrix.comp (substHom A f) =
      (Matrix.scalar κ).comp constantCoeff := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [substHom_C, *]
  · ext i j
    simp [substHom_X]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coe_compGL_map_substHom (f : Matrix κ κ R) {ν : Matrix ι ι A} {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) = 1 - ν.map (monomial 1)) :
    (compGL ι κ A[X] (Units.map (substHom A f).mapMatrix.toMonoidHom u) :
      Matrix (ι × κ) (ι × κ) A[X]) =
      1 - (kroneckerMap (fun a r ↦ r • a) ν f).map (monomial 1) := by
  ext ⟨i, k⟩ ⟨j, l⟩ : 1
  have h : substHom A f ((1 - ν.map (monomial 1) : Matrix ι ι A[X]) i j) k l =
      (1 - (kroneckerMap (fun a r ↦ r • a) ν f).map (monomial 1) :
        Matrix (ι × κ) (ι × κ) A[X]) (i, k) (j, l) := by
    rw [Matrix.sub_apply, map_sub, Matrix.map_apply, substHom_monomial, Matrix.sub_apply]
    obtain rfl | hij := eq_or_ne i j
    · simp [Matrix.one_apply]
    · simp [hij]
  rw [← h, ← hu]
  simp

variable [Nonempty κ]

variable (A) in
/-- The **operator of a matrix** `f` over `R` on `NK₁(A)`, for an `R`-algebra `A`. It is induced by
the substitution `X ↦ f X`, as a ring homomorphism from `A[X]` to the matrices over `A[X]`, and by
the Morita isomorphism. On symbols it sends `[1 - νX]` to `[1 - (ν ⊗ f)X]`
(`TauCeti.algebraicNK1.matrixOperator_ofNilpotent`). -/
def matrixOperator (f : Matrix κ κ R) : algebraicNK1 A →* algebraicNK1 A :=
  (((AlgebraicK1.matrixEquiv A[X] κ).toMonoidHom.comp (AlgebraicK1.map (substHom A f))).comp
    (algebraicNK1 A).subtype).codRestrict _ fun x ↦ by
      simp only [mem_algebraicNK1_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        AlgebraicK1.map_matrixEquiv, AlgebraicK1.map_map, mapMatrix_constantCoeff_comp_substHom]
      rw [← AlgebraicK1.map_map, Subgroup.coe_subtype, mem_algebraicNK1_iff.1 x.property, map_one,
        map_one]

/-- The operator of `f` sends `[1 - νX]` to `[1 - (ν ⊗ f)X]`. -/
@[simp]
theorem matrixOperator_ofNilpotent (f : Matrix κ κ R) {ν : Matrix ι ι A} (hν : IsNilpotent ν) :
    matrixOperator A f (ofNilpotent ν hν) =
      ofNilpotent (kroneckerMap (fun a r ↦ r • a) ν f) (hν.kroneckerMap_smul f) := by
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν
  ext
  rw [matrixOperator, MonoidHom.codRestrict_apply]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
  rw [coe_ofNilpotent hν hu, AlgebraicK1.map_mkOfFintype, AlgebraicK1.matrixEquiv_mkOfFintype,
    coe_ofNilpotent _ (coe_compGL_map_substHom f hu)]

/-- **The symbol law.** The operator of `f` sends `[1 - νX]` to the class of the determinant
`det(1 - tf)` evaluated at `t = νX`. -/
theorem coe_matrixOperator_ofNilpotent (f : Matrix κ κ R) {ν : Matrix ι ι A}
    (hν : IsNilpotent ν) {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) = aeval (ν.map (monomial 1)) f.charpolyRev) :
    (matrixOperator A f (ofNilpotent ν hν) : AlgebraicK1 A[X]) =
      AlgebraicK1.mkOfFintype A[X] ι u := by
  have hνf := hν.kroneckerMap_smul f
  obtain ⟨v, hv⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hνf
  rw [matrixOperator_ofNilpotent f hν, coe_ofNilpotent hνf hv]
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim u 1, Subsingleton.elim v 1, map_one, map_one]
  -- Both sides are images of classes over the matrix ring `S = Matrix ι ι A[X]`.
  let w : GL κ (Matrix ι ι A[X]) :=
    (compGL κ ι A[X]).symm ((Equiv.prodComm ι κ).reindexGL A[X] v)
  have hN : IsNilpotent (ν.map (monomial 1)) := Matrix.isNilpotent_map_monomial_one_iff.2 hν
  have key := AlgebraicK1.mkOfFintype_eq_ofUnits_of_coe_eq_map_aeval hN
    (M := 1 - (X : R[X]) • f.map C) (by
      ext i j
      obtain rfl | hij := eq_or_ne i j <;> simp [*]) (u := w) (v := u) (by
      ext k l i j : 3
      simp only [w, coe_compGL_symm, Equiv.coe_reindexGL, hv]
      obtain rfl | hkl := eq_or_ne k l
      · simp [Matrix.one_apply, ← Algebra.smul_def]
      · simp [hkl, ← Algebra.smul_def]) (by rw [hu, charpolyRev])
  rw [← AlgebraicK1.matrixEquiv_ofUnits u, ← key, AlgebraicK1.matrixEquiv_mkOfFintype,
    MulEquiv.apply_symm_apply, AlgebraicK1.mkOfFintype_reindexGL]

/-- The operator of a matrix `f` depends only on its reversed characteristic polynomial
`det(1 - t f)`. -/
theorem matrixOperator_eq_of_charpolyRev_eq {μ : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {f : Matrix κ κ R} {g : Matrix μ μ R} (h : f.charpolyRev = g.charpolyRev) :
    matrixOperator A f = matrixOperator A g := by
  refine hom_ext fun n ν hν ↦ Subtype.ext ?_
  obtain ⟨u, hu⟩ := isUnit_aeval_of_isNilpotent (Matrix.isNilpotent_map_monomial_one_iff.2 hν)
    (f.coeff_charpolyRev_zero ▸ isUnit_one)
  rw [coe_matrixOperator_ofNilpotent f hν hu, coe_matrixOperator_ofNilpotent g hν (h ▸ hu)]

/-- Composing the operators of two matrices gives the operator of their Kronecker product. -/
theorem matrixOperator_matrixOperator {μ : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    (f : Matrix κ κ R) (g : Matrix μ μ R) (x : algebraicNK1 A) :
    matrixOperator A g (matrixOperator A f x) = matrixOperator A (f.kronecker g) x := by
  obtain ⟨n, ν, hν, rfl⟩ := exists_ofNilpotent_eq x
  have h : kroneckerMap (fun a r ↦ r • a) (kroneckerMap (fun a r ↦ r • a) ν f) g =
      (kroneckerMap (fun a r ↦ r • a) ν (f.kronecker g)).submatrix (Equiv.prodAssoc (Fin n) κ μ)
        (Equiv.prodAssoc (Fin n) κ μ) := by
    ext ⟨⟨i, k⟩, m⟩ ⟨⟨j, l⟩, m'⟩
    simp [smul_smul, mul_comm]
  simp only [matrixOperator_ofNilpotent, h]
  exact ofNilpotent_submatrix ..

/-- The identity matrix with index type `κ` acts on `NK₁(A)` by the power with exponent the
cardinality of `κ`. In particular the `1 × 1` identity matrix acts as the identity. -/
@[simp]
theorem matrixOperator_one (x : algebraicNK1 A) :
    matrixOperator A (1 : Matrix κ κ R) x = x ^ Fintype.card κ := by
  obtain ⟨n, ν, hν, rfl⟩ := exists_ofNilpotent_eq x
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν
  ext
  rw [coe_matrixOperator_ofNilpotent 1 hν (u := u ^ Fintype.card κ) (by
      rw [← diagonal_one, charpolyRev_diagonal]
      simp [hu]),
    map_pow, SubmonoidClass.coe_pow, coe_ofNilpotent hν hu]

/-- The zero matrix acts trivially on `NK₁(A)`. -/
@[simp]
theorem matrixOperator_zero : matrixOperator A (0 : Matrix κ κ R) = 1 := by
  refine hom_ext fun n ν hν ↦ Subtype.ext ?_
  rw [coe_matrixOperator_ofNilpotent 0 hν (u := 1) (by simp), map_one, _root_.one_apply,
    OneMemClass.coe_one]

/-- The operator of a block triangular matrix is the product of the operators of its diagonal
blocks. -/
@[simp]
theorem matrixOperator_fromBlocks_zero₂₁ {μ : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    (f : Matrix κ κ R) (Y : Matrix κ μ R) (g : Matrix μ μ R) :
    matrixOperator A (fromBlocks f Y 0 g) = matrixOperator A f * matrixOperator A g := by
  refine hom_ext fun n ν hν ↦ Subtype.ext ?_
  have hN := Matrix.isNilpotent_map_monomial_one_iff.2 hν
  obtain ⟨u, hu⟩ := isUnit_aeval_of_isNilpotent hN (f.coeff_charpolyRev_zero ▸ isUnit_one)
  obtain ⟨v, hv⟩ := isUnit_aeval_of_isNilpotent hN (g.coeff_charpolyRev_zero ▸ isUnit_one)
  rw [_root_.mul_apply, Subgroup.coe_mul, coe_matrixOperator_ofNilpotent f hν hu,
    coe_matrixOperator_ofNilpotent g hν hv, ← map_mul]
  exact coe_matrixOperator_ofNilpotent _ hν (by
    rw [charpolyRev_fromBlocks_zero₂₁, map_mul, Units.val_mul, hu, hv])

/-- The operators of matrices are natural in the algebra and in the ring of scalars. -/
theorem map_matrixOperator {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B] (φ : R →+* R')
    (g : A →+* B) (h : ∀ r, g (algebraMap R A r) = algebraMap R' B (φ r)) (f : Matrix κ κ R)
    (x : algebraicNK1 A) :
    map g (matrixOperator A f x) = matrixOperator B (f.map φ) (map g x) := by
  obtain ⟨n, ν, hν, rfl⟩ := exists_ofNilpotent_eq x
  simp only [matrixOperator_ofNilpotent, map_ofNilpotent]
  congr 1
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Algebra.smul_def, h]

end algebraicNK1

end TauCeti
