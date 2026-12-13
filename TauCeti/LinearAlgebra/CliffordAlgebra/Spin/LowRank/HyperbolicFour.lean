/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Matrix
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.MatrixProd
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Structure

/-!
# The Spin group of a four-dimensional hyperbolic space

Let `K` be a field of characteristic different from two. The standard hyperbolic quadratic space
of dimension four is the dual product on `M* × M`, for `M = Fin 2 → K`. Its canonical
polarization gives a product-of-matrix-algebras model

```text
  Cl⁺(M* × M) ≃ M₂(K) × M₂(K).
```

The general rank-four comparison between Spin and the reverse-unitary carrier then identifies its
Spin group with `SL₂(K) × SL₂(K)`. In particular this supplies the split rational model after
specializing `K` to `ℚ`.

Since each matrix factor is central, the centre of the even Clifford algebra, the discriminant
quadratic algebra of the space, is the split algebra `K × K`. Here the two factors cut out by the
split centre are matrix algebras. A split centre alone does not force this: the even Clifford
algebra of the sum of four squares over `ℝ` also has split centre, but its factors are
quaternion division algebras (`TauCeti.isEmpty_realCliffordFourZeroEven_algEquiv_matrix_prod`).

## Main definitions and results

* `TauCeti.hyperbolicFourEvenEquivMatrixProd` identifies the even Clifford algebra with two
  two-by-two matrix algebras.
* `TauCeti.hyperbolicFourEvenEquivMatrixProd_apply` relates it to the canonical half-spin
  matrix-product model.
* `TauCeti.hyperbolicFourCenterEvenEquivProd` identifies the centre of the even Clifford algebra
  with the split quadratic algebra `K × K`.
* `TauCeti.hyperbolicFourSpinEquivSpecialLinearProd` identifies the Spin group with
  `SL₂(K) × SL₂(K)`.
* The accompanying coercion theorems expose the forward and inverse maps through the chosen even
  Clifford algebra model.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §4.
* M.-A. Knus, A. Merkurjev, M. Rost and J.-P. Tignol, *The Book of Involutions* (1998), §15.
-/

public section

namespace TauCeti

open Module _root_.CliffordAlgebra

universe u

variable (K : Type u) [Field K]

variable [NeZero (2 : K)]

/-- The internal invertibility witness used by the characteristic-not-two Clifford APIs. -/
local instance hyperbolicFourInvertibleTwo : Invertible (2 : K) :=
  invertibleOfNonzero (NeZero.ne (2 : K))

/-- The even Clifford algebra of the four-dimensional hyperbolic space is a product of two
two-by-two matrix algebras. The two factors are its actions on the half-spin summands of the
canonical hyperbolic polarization. -/
noncomputable def hyperbolicFourEvenEquivMatrixProd :
    even (splitEvenForm K 2) ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K := by
  simpa using (splitEvenPolarization K 2).evenCliffordEquivProdMatrix
    (splitEvenPolarization_W_ne_bot K (by norm_num)) (finrank_splitEvenSpace K 2)

omit [NeZero (2 : K)] in
/-- The hyperbolic even-Clifford equivalence applies the matrix-product model of the canonical
polarization. The latter's application theorem identifies its two coordinates with the matrices
of the two half-spin actions. -/
@[simp]
theorem hyperbolicFourEvenEquivMatrixProd_apply
    (x : even (splitEvenForm K 2)) :
    hyperbolicFourEvenEquivMatrixProd K x =
      (splitEvenPolarization K 2).evenCliffordEquivProdMatrix (l := 2)
        (splitEvenPolarization_W_ne_bot K (by norm_num))
        (finrank_splitEvenSpace K 2) x := by
  simp [hyperbolicFourEvenEquivMatrixProd]

/-- The centre of the even Clifford algebra of the four-dimensional hyperbolic space, its
discriminant quadratic algebra, is the split algebra `K × K`. -/
noncomputable def hyperbolicFourCenterEvenEquivProd :
    Subalgebra.center K (even (splitEvenForm K 2)) ≃ₐ[K] K × K :=
  (Subalgebra.centerCongr (hyperbolicFourEvenEquivMatrixProd K)).trans
    (centerProdAlgEquivOfIsCentral K _ _)

omit [NeZero (2 : K)] in
/-- The inverse of the hyperbolic centre equivalence sends a pair of scalars to the even Clifford
element whose two matrix components are the corresponding scalar matrices. -/
@[simp]
theorem coe_hyperbolicFourCenterEvenEquivProd_symm (r : K × K) :
    ((hyperbolicFourCenterEvenEquivProd K).symm r : even (splitEvenForm K 2)) =
      (hyperbolicFourEvenEquivMatrixProd K).symm
        (algebraMap K (Matrix (Fin 2) (Fin 2) K) r.1,
          algebraMap K (Matrix (Fin 2) (Fin 2) K) r.2) := by
  simp [hyperbolicFourCenterEvenEquivProd]

/-- The Spin group of the four-dimensional hyperbolic space is the product of two special linear
groups of degree two. -/
noncomputable def hyperbolicFourSpinEquivSpecialLinearProd :
    spinGroup (splitEvenForm K 2) ≃*
      Matrix.SpecialLinearGroup (Fin 2) K × Matrix.SpecialLinearGroup (Fin 2) K :=
  spinGroupEquivSpecialLinearProdOfAlgEquiv (splitEvenForm K 2)
    (nondegenerate_splitEvenForm K 2)
      ((finrank_splitEvenSpace K 2).trans (by norm_num))
      (hyperbolicFourEvenEquivMatrixProd K)

/-- The hyperbolic four-dimensional Spin equivalence evaluates the chosen even-Clifford
matrix-product model on the underlying Spin element. -/
@[simp]
theorem coe_hyperbolicFourSpinEquivSpecialLinearProd_apply
    (s : spinGroup (splitEvenForm K 2)) :
    (((hyperbolicFourSpinEquivSpecialLinearProd K s).1 : Matrix (Fin 2) (Fin 2) K),
      ((hyperbolicFourSpinEquivSpecialLinearProd K s).2 : Matrix (Fin 2) (Fin 2) K)) =
      hyperbolicFourEvenEquivMatrixProd K
        (evenUnitaryGroupEvenPart (splitEvenForm K 2)
          (spinGroupToEvenUnitary (splitEvenForm K 2) s)) := by
  exact coe_spinGroupEquivSpecialLinearProdOfAlgEquiv_apply _ _ _ _ _

/-- The inverse hyperbolic four-dimensional Spin equivalence recovers the Clifford value through
the inverse even-Clifford matrix-product model. -/
@[simp]
theorem coe_hyperbolicFourSpinEquivSpecialLinearProd_symm_apply
    (g : Matrix.SpecialLinearGroup (Fin 2) K ×
      Matrix.SpecialLinearGroup (Fin 2) K) :
    ((hyperbolicFourSpinEquivSpecialLinearProd K).symm g :
        CliffordAlgebra (splitEvenForm K 2)) =
      ((hyperbolicFourEvenEquivMatrixProd K).symm
        ((g.1 : Matrix (Fin 2) (Fin 2) K), (g.2 : Matrix (Fin 2) (Fin 2) K)) :
          CliffordAlgebra (splitEvenForm K 2)) := by
  exact coe_spinGroupEquivSpecialLinearProdOfAlgEquiv_symm_apply _ _ _ _ _

end TauCeti

end
