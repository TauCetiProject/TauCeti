/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.Basic

/-!
# The bialgebra structure on Manin's quantized coordinate algebra

For a finite linearly ordered type `ι`, the quantized coordinate algebra `O_q(ι)` is a bialgebra
with the matrix coproduct and counit of its matrix of generators,

`Δ(x_(i,k)) = ∑_j x_(i,j) ⊗ x_(j,k)` and `ε(x_(i,j)) = δ_(i,j)`.

Both are algebra maps defined by the universal property of `O_q(ι)`. The counit is defined by the
identity matrix, which is a quantum matrix (`Matrix.IsQuantum.one`). The coproduct is defined by
the product of the two images of the matrix of generators in `O_q(ι) ⊗ O_q(ι)`, in the left and
in the right tensor factor; their entries commute with each other, so the product is a quantum
matrix by Manin's theorem (`Matrix.IsQuantum.mul`). Coassociativity and the counit laws are
checked on the generators.

## Main definitions

* `TauCeti.QuantizedCoordinateAlgebra.comul`, `TauCeti.QuantizedCoordinateAlgebra.counit`: the
  coproduct and counit as algebra maps.
* `TauCeti.QuantizedCoordinateAlgebra.instBialgebra`: the bialgebra structure on `O_q(ι)`.

## Main results

* `TauCeti.QuantizedCoordinateAlgebra.comul_fundamentalMatrix`:
  `Δ(x_(i,k)) = ∑_j x_(i,j) ⊗ x_(j,k)`.
* `TauCeti.QuantizedCoordinateAlgebra.counit_fundamentalMatrix`: `ε(x_(i,j)) = δ_(i,j)`.

## References

* J. Brundan, *The q-Schur category and polynomial tilting modules for quantum `GL_n`*,
  Pacific J. Math. 336 (2025), 63–112, §3, (3-6).
* Yu. I. Manin, *Quantum groups and non-commutative geometry*, CRM, Montréal, 1988.
* The construction follows the bialgebra structure of `TauCeti.OqSL2`.
-/

public section

open scoped TensorProduct

namespace TauCeti.QuantizedCoordinateAlgebra

open Algebra.TensorProduct

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The coproduct of `O_q(ι)` as an algebra map, defined by its values `∑_j x_(i,j) ⊗ x_(j,k)` on
the generators: the matrix of these values is the product of the images of the matrix of
generators in the left and in the right tensor factor, whose entries commute, so it is a quantum
matrix by Manin's theorem. It is the coproduct of `TauCeti.QuantizedCoordinateAlgebra.instBialgebra`
(`TauCeti.QuantizedCoordinateAlgebra.comul_apply`). -/
noncomputable def comul :
    QuantizedCoordinateAlgebra q ι →ₐ[R] QuantizedCoordinateAlgebra q ι ⊗[R]
      QuantizedCoordinateAlgebra q ι :=
  lift ((fundamentalMatrix q).map includeLeft * (fundamentalMatrix q).map includeRight)
    (((isQuantum_fundamentalMatrix q).map _).mul ((isQuantum_fundamentalMatrix q).map _)
      fun a b c d => by
        simp only [Matrix.map_apply, includeLeft_apply, includeRight_apply, Commute, SemiconjBy,
          tmul_mul_tmul, mul_one, one_mul])

/-- The counit of `O_q(ι)` as an algebra map, defined by the identity matrix, so that it takes the
values `δ_(i,j)` on the generators. It is the counit of
`TauCeti.QuantizedCoordinateAlgebra.instBialgebra`
(`TauCeti.QuantizedCoordinateAlgebra.counit_apply`). -/
noncomputable def counit : QuantizedCoordinateAlgebra q ι →ₐ[R] R :=
  lift 1 (Matrix.IsQuantum.one q)

@[local simp] private theorem comul_fundamentalMatrixAux (i k : ι) :
    comul q (fundamentalMatrix q i k) =
      ∑ j, fundamentalMatrix q i j ⊗ₜ[R] fundamentalMatrix q j k := by
  simp [comul, Matrix.mul_apply]

omit [Fintype ι] in
@[local simp] private theorem counit_fundamentalMatrixAux (i j : ι) :
    counit q (fundamentalMatrix q i j) = if i = j then 1 else 0 := by
  simp [counit, Matrix.one_apply]

/-- The bialgebra structure of `O_q(ι)`, with the matrix coproduct
`Δ(x_(i,k)) = ∑_j x_(i,j) ⊗ x_(j,k)` and counit `ε(x_(i,j)) = δ_(i,j)`. -/
noncomputable instance instBialgebra : Bialgebra R (QuantizedCoordinateAlgebra q ι) :=
  Bialgebra.ofAlgHom (comul q) (counit q)
    (hom_ext fun i k => by
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        comul_fundamentalMatrixAux, map_sum, map_tmul, AlgHom.coe_id, id_eq,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, assoc_tmul]
      exact Finset.sum_comm)
    (hom_ext fun i j => by simp [TensorProduct.ite_tmul])
    (hom_ext fun i j => by simp [TensorProduct.tmul_ite])

/-- The coproduct of a generator: `Δ(x_(i,k)) = ∑_j x_(i,j) ⊗ x_(j,k)`. -/
@[simp]
theorem comul_fundamentalMatrix (i k : ι) :
    Coalgebra.comul (R := R) (fundamentalMatrix q i k) =
      ∑ j, fundamentalMatrix q i j ⊗ₜ[R] fundamentalMatrix q j k :=
  comul_fundamentalMatrixAux q i k

/-- The counit of a generator: `ε(x_(i,j)) = δ_(i,j)`. -/
@[simp]
theorem counit_fundamentalMatrix (i j : ι) :
    Coalgebra.counit (R := R) (fundamentalMatrix q i j) = if i = j then 1 else 0 :=
  counit_fundamentalMatrixAux q i j

/-- `TauCeti.QuantizedCoordinateAlgebra.comul` is the coproduct of the bialgebra structure. -/
@[simp]
theorem comul_apply (x : QuantizedCoordinateAlgebra q ι) : comul q x = Coalgebra.comul x := (rfl)

/-- `TauCeti.QuantizedCoordinateAlgebra.counit` is the counit of the bialgebra structure. -/
@[simp]
theorem counit_apply (x : QuantizedCoordinateAlgebra q ι) : counit q x = Coalgebra.counit x :=
  (rfl)

end TauCeti.QuantizedCoordinateAlgebra

end
