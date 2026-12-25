/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ChangeBasis
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product

/-!
# Bases and matrix coefficients of the tensor powers of a comodule

Let `X` be a finitely generated comodule over a bialgebra, with a basis `b`. The tensors of basis
vectors form a basis of the tensor power `X^{⊗ m}` (`TauCeti.tensorPow`). If the bialgebra is
commutative, the matrix coefficients in this basis are the products of `m` matrix coefficients of
`X`.

## Main definitions

* `Module.Basis.tensorPow`: the basis of `X^{⊗ m}` of tensors of basis vectors of `X`.

## Main results

* `Module.Basis.tensorPow_zero_apply` and `Module.Basis.tensorPow_succ_cons`: the basis vectors, and
  `Module.Basis.tensorPow_zero_repr` and `Module.Basis.tensorPow_succ_repr_tmul_cons`: the
  coordinates.
* `TauCeti.Comodule.coefficientMatrix_tensorPow`: the matrix coefficients of `X^{⊗ m}`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

namespace Module.Basis

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]
  {X : TauCeti.FGComoduleCat.{u, v, u} R C} {ι : Type*} (b : Module.Basis ι R X)

-- The unit of `FGComoduleCat R C` is `R`, and the tensor product of `X` and `Y` is `X ⊗[R] Y`, by
-- definition of the monoidal structure. The basis and the lemmas below use this.
-- The lemmas are for `rw`, and are not `simp` lemmas. `TauCeti.tensorPow X m` is reducible and
-- occurs in their types. If `X` is a variable, `simp` unfolds it for `m = 0` and `m + 1` before it
-- looks for a lemma, and does not find them.
/-- For a basis `b` of a finitely generated comodule `X`, the basis of the `m`-th tensor power of
`X` which consists of the tensors `b (i 0) ⊗ ⋯ ⊗ b (i (m - 1))`. -/
noncomputable def tensorPow : (m : ℕ) → Module.Basis (Fin m → ι) R ↥(TauCeti.tensorPow X m)
  | 0 => Module.Basis.singleton _ R
  | m + 1 => (b.tensorProduct (tensorPow m)).reindex (Fin.consEquiv fun _ ↦ ι)

/-- The basis vector of the zeroth tensor power is `1`. -/
theorem tensorPow_zero_apply (i : Fin 0 → ι) : b.tensorPow 0 i = (1 : R) :=
  Module.Basis.singleton_apply _ R i

/-- The basis vectors of a tensor power are the tensors of a basis vector with the basis vectors of
the preceding tensor power. -/
theorem tensorPow_succ_cons (m : ℕ) (i₀ : ι) (i : Fin m → ι) :
    b.tensorPow (m + 1) (Fin.cons i₀ i : Fin (m + 1) → ι) = b i₀ ⊗ₜ[R] b.tensorPow m i := by
  rw [tensorPow, Module.Basis.reindex_apply, Fin.consEquiv_symm_apply, Fin.cons_zero, Fin.tail_cons]
  exact Module.Basis.tensorProduct_apply _ _ _ _

/-- The coordinate of an element of the zeroth tensor power is the element. -/
theorem tensorPow_zero_repr (r : R) (i : Fin 0 → ι) : (b.tensorPow 0).repr r i = r :=
  Module.Basis.singleton_repr _ R r i

/-- The coordinates of a pure tensor are the products of the coordinates. -/
theorem tensorPow_succ_repr_tmul_cons (m : ℕ) (x : X) (y : ↥(TauCeti.tensorPow X m)) (i₀ : ι)
    (i : Fin m → ι) :
    (b.tensorPow (m + 1)).repr (x ⊗ₜ[R] y) (Fin.cons i₀ i : Fin (m + 1) → ι) =
      b.repr x i₀ * (b.tensorPow m).repr y i := by
  rw [tensorPow, Module.Basis.repr_reindex_apply, Fin.consEquiv_symm_apply, Fin.cons_zero,
    Fin.tail_cons]
  exact (Module.Basis.tensorProduct_repr_tmul_apply _ _ _ _ _ _).trans (mul_comm _ _)

end Module.Basis

namespace TauCeti.Comodule

/-- In the basis of tensors of basis vectors, the matrix coefficients of a tensor power of a
comodule are the products of the matrix coefficients of the comodule. -/
theorem coefficientMatrix_tensorPow {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C]
    [Bialgebra R C] {X : FGComoduleCat.{u, v, u} R C} {ι : Type*} (b : Module.Basis ι R X) (m : ℕ)
    (i j : Fin m → ι) :
    coefficientMatrix (C := C) (b.tensorPow m) i j =
      ∏ s, coefficientMatrix (C := C) b (i s) (j s) := by
  -- By definition of the monoidal structure of `FGComoduleCat R C`, the coaction of the unit is
  -- `Comodule.trivial`, and the coaction of a tensor product is `Comodule.tensor`.
  induction m with
  | zero =>
    rw [Fin.prod_univ_zero, coefficientMatrix_apply]
    refine (matrixCoefficient_trivial _ _).trans ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Subsingleton.elim i j,
      Finsupp.single_eq_same, one_smul]
  | succ m ih =>
    rw [Fin.prod_univ_succ, ← Fin.cons_self_tail i, ← Fin.cons_self_tail j]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← ih, Module.Basis.tensorPow]
    refine (congrFun₂ (coefficientMatrix_reindex _ _) _ _).trans ?_
    exact congrFun₂ (coefficientMatrix_tensorProduct b (b.tensorPow m)) (i 0, Fin.tail i)
      (j 0, Fin.tail j)

end TauCeti.Comodule
