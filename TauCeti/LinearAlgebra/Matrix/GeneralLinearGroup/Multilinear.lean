/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
-- `MvPolynomial.eq_of_eval_eq_on_gl`, the Zariski density of the invertible matrices.
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.StdBasis
import TauCeti.LinearAlgebra.Multilinear.MvPolynomial

/-!
# A multilinear map on matrices is determined on the diagonal by the invertible matrices

Let `Θ` be a multilinear form in `ι` matrix arguments over a field `K`. Its **diagonal**
`Y ↦ Θ (Y, …, Y)` is a polynomial function of the entries of `Y`, which are the coordinates of `Y`
in the basis of matrix units `Matrix.stdBasis`: this is
`MultilinearMap.exists_isHomogeneous_eval_repr_eq_apply_const`.

Over an *infinite* field the invertible square matrices are Zariski dense, so such a polynomial
function vanishes everywhere as soon as it vanishes on `GL m K`
(`MvPolynomial.eq_of_eval_eq_on_gl`). Hence a multilinear map, with values in any `K`-vector space,
whose diagonal kills every invertible matrix has zero diagonal:
`MultilinearMap.apply_const_eq_zero_of_eq_zero_on_gl`.

This is the form in which density is used to pass from the invertible diagonal operators `g^{⊗ι}`
on a tensor power to all of them; the argument is stated here on matrices, where the ambient
polynomial ring `MvPolynomial (m × m) K` and the density statement live.

## Main results

* `MultilinearMap.apply_const_eq_zero_of_eq_zero_on_gl`: over an infinite field, a vector-valued
  multilinear map on matrices whose diagonal vanishes on the invertible matrices has vanishing
  diagonal.
-/

public section

open Matrix MvPolynomial

namespace MultilinearMap

universe u v w w'

variable {ι : Type u} {m : Type v} {K : Type w} [Finite ι] {M : Type w'} [Fintype m] [DecidableEq m]
  [Field K] [Infinite K] [AddCommGroup M] [Module K M]

/-- **A multilinear map on matrices whose diagonal vanishes on the invertible matrices has
vanishing diagonal**, over an infinite field `K` and with values in any `K`-vector space `M`. Each
coordinate of the diagonal in a basis of `M` is a polynomial function of the matrix entries
(`MultilinearMap.exists_isHomogeneous_eval_repr_eq_apply_const`), and over an infinite field the
invertible matrices are Zariski dense. -/
theorem apply_const_eq_zero_of_eq_zero_on_gl (Θ : MultilinearMap (RingHom.id K) (fun _ : ι =>
    Matrix m m K) M)
    (h : ∀ g : GL m K, (Θ fun _ => (g : Matrix m m K)) = 0) (Y : Matrix m m K) :
    (Θ fun _ => Y) = 0 := by
  let b := Module.Free.chooseBasis K M
  refine b.ext_elem fun i => ?_
  cases nonempty_fintype ι
  -- The coordinates of a matrix in the basis of matrix units are its entries.
  obtain ⟨P, -, hP⟩ :=
    ((b.coord i).compMultilinearMap Θ).exists_isHomogeneous_eval_repr_eq_apply_const
      (stdBasis K m m)
  have hzero : P = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    simpa [h g] using hP (g : Matrix m m K)
  simpa [hzero] using (hP Y).symm

end MultilinearMap
