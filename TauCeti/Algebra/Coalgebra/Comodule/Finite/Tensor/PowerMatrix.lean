/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Constructions
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Elementary

/-!
# Coefficient matrices of tensor powers of a comodule

Let `V` be a finitely generated right comodule over a bialgebra `C`, with a basis `b` indexed by
`ι`. The tensor power `tensorPow V n` has the monomial basis `Module.Basis.tensorPowBasis b n`,
indexed by the words `Fin n → ι`. If `c` is the coefficient matrix of `b`, the entry of the
coefficient matrix of `tensorPowBasis b n` at the words `v` and `w` is the ordered product
`c (v 0) (w 0) * c (v 1) (w 1) * ⋯`. When `C` is commutative this is the `n`-th Kronecker power of
the coefficient matrix of `b`.

Together with `Module.Basis.map_coact_iff_coefficientMatrix`, which says that a linear map is a
morphism of comodules exactly when its matrix intertwines the coefficient matrices, this turns
questions about morphisms between tensor powers of `V` into questions about matrices over `R`
intertwining Kronecker powers of one matrix.

## Main definitions

* `Module.Basis.tensorPowBasis`: the monomial basis of a tensor power.

## Main results

* `Module.Basis.coefficientMatrix_tensorPowBasis_apply`: the entries of the coefficient
  matrix of a tensor power are ordered products.
* `Module.Basis.coefficientMatrix_tensorPowBasis`: over a commutative bialgebra the
  coefficient matrix of a tensor power is a Kronecker power.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for the coefficients of a tensor product of
  comodules.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

namespace Module.Basis

universe u v

variable {R : Type u} [CommSemiring R] {C : Type v} {ι : Type*}

section Semiring

/- `tensorPow V 0` and `tensorPow V (n + 1)` reduce to `𝟙_ _` and `V ⊗ tensorPow V n`
(`tensorPow_zero`, `tensorPow_succ`), and the monoidal structure of `FGComoduleCat` takes these to
be `R` with the trivial coaction and the module `V ⊗[R] tensorPow V n` with the coaction
`Comodule.tensor`. The type ascriptions below use these identifications of modules. They
cannot be rewritten along, as the types of the bases depend on them. The evaluation lemmas of
`tensorPowBasis` are not `simp` lemmas: the `simpNF` linter reports that `simp` cannot rewrite their
left sides with them. -/

variable [Semiring C] [Bialgebra R C] {V : FGComoduleCat.{u, v, u} R C}

/-- The monomial basis of the tensor power `tensorPow V n` attached to a basis of `V`, indexed by
the words of length `n` in the index type. -/
noncomputable def tensorPowBasis (b : Basis ι R V) :
    (n : ℕ) → Basis (Fin n → ι) R ↥(tensorPow V n)
  | 0 => (Basis.singleton (Fin 0 → ι) R : Basis (Fin 0 → ι) R R)
  | n + 1 => (Basis.tensorProduct b (tensorPowBasis b n) : Basis (ι × (Fin n → ι)) R
      (V ⊗[R] ↥(tensorPow V n))).reindex (Fin.consEquiv fun _ ↦ ι)

/-- The monomial basis of the zeroth tensor power consists of `1`. -/
theorem tensorPowBasis_zero_apply (b : Basis ι R V) (w : Fin 0 → ι) :
    tensorPowBasis b 0 w = (1 : R) :=
  Basis.singleton_apply _ _ _

/-- The coordinate of a scalar in the monomial basis of the zeroth tensor power is the scalar. -/
theorem tensorPowBasis_zero_repr (b : Basis ι R V) (x : R) (w : Fin 0 → ι) :
    (tensorPowBasis b 0).repr x w = x :=
  Basis.singleton_repr _ _ _ _

/-- The monomial basis vector of a word is the tensor product of the basis vector of its first
letter and the monomial basis vector of the remaining word. -/
theorem tensorPowBasis_succ_apply (b : Basis ι R V) (n : ℕ) (w : Fin (n + 1) → ι) :
    tensorPowBasis b (n + 1) w = b (w 0) ⊗ₜ[R] tensorPowBasis b n (Fin.tail w) :=
  (Basis.reindex_apply _ _ _).trans (Basis.tensorProduct_apply' _ _ _)

/-- The coordinates of a pure tensor in the monomial basis. -/
theorem tensorPowBasis_succ_repr_tmul (b : Basis ι R V) (n : ℕ) (x : V) (y : ↥(tensorPow V n))
    (w : Fin (n + 1) → ι) :
    (tensorPowBasis b (n + 1)).repr (x ⊗ₜ[R] y : V ⊗[R] ↥(tensorPow V n)) w =
      b.repr x (w 0) * (tensorPowBasis b n).repr y (Fin.tail w) := by
  have h : (tensorPowBasis b (n + 1)).repr (x ⊗ₜ[R] y : V ⊗[R] ↥(tensorPow V n)) w =
      (Basis.tensorProduct b (tensorPowBasis b n)).repr (x ⊗ₜ[R] y) (w 0, Fin.tail w) :=
    Basis.repr_reindex_apply ..
  exact h.trans ((Basis.tensorProduct_repr_tmul_apply _ _ x y (w 0) (Fin.tail w)).trans
    (mul_comm _ _))

/-- The entry of the coefficient matrix of a tensor power at two words is the ordered product of
the entries of the coefficient matrix at their letters. The coefficient bialgebra need not be
commutative. -/
theorem coefficientMatrix_tensorPowBasis_apply (b : Basis ι R V) :
    ∀ (n : ℕ) (v w : Fin n → ι),
      Comodule.coefficientMatrix (C := C) (tensorPowBasis b n) v w =
        (List.ofFn fun i ↦ Comodule.coefficientMatrix (C := C) b (v i) (w i)).prod
  | 0, v, w => by
    classical
    have h := congrFun₂ (coefficientMatrix_trivial (C := C)
      (Basis.singleton (Fin 0 → ι) R)) v w
    rw [Subsingleton.elim v w, Matrix.one_apply_eq] at h
    rw [List.ofFn_zero, List.prod_nil, Subsingleton.elim v w]
    -- the coaction of `tensorPow V 0 = 𝟙_ _` is by definition the trivial one on `R`
    exact h
  | n + 1, v, w => by
    -- the coaction of `tensorPow V (n + 1) = V ⊗ tensorPow V n` is by definition the one of
    -- `Comodule.tensor`, for which `coefficientMatrix_tensorProduct` is stated
    have h : Comodule.coefficientMatrix (C := C) (tensorPowBasis b (n + 1)) v w =
        Comodule.coefficientMatrix (C := C) b (v 0) (w 0) *
          Comodule.coefficientMatrix (C := C) (tensorPowBasis b n) (Fin.tail v) (Fin.tail w) :=
      (congrFun₂ (coefficientMatrix_reindex (C := C)
        (M := ↥(V ⊗ tensorPow V n)) (Basis.tensorProduct b (tensorPowBasis b n))
        (Fin.consEquiv fun _ ↦ ι)) v w).trans
        (congrFun₂ (coefficientMatrix_tensorProduct (C := C) b (tensorPowBasis b n))
          (v 0, Fin.tail v) (w 0, Fin.tail w))
    rw [h, coefficientMatrix_tensorPowBasis_apply b n, List.ofFn_succ, List.prod_cons]
    simp only [Fin.tail_def]

end Semiring

variable [CommSemiring C] [Bialgebra R C] {V : FGComoduleCat.{u, v, u} R C}

/-- Over a commutative bialgebra the coefficient matrix of the `n`-th tensor power of a comodule,
in the monomial basis, is the `n`-th Kronecker power of the coefficient matrix. -/
theorem coefficientMatrix_tensorPowBasis (b : Basis ι R V) (n : ℕ) :
    Comodule.coefficientMatrix (C := C) (tensorPowBasis b n) =
      (Comodule.coefficientMatrix (C := C) b).kroneckerPower (Fin n) := by
  ext v w
  rw [coefficientMatrix_tensorPowBasis_apply, Matrix.kroneckerPower_apply, List.prod_ofFn]

end Module.Basis
