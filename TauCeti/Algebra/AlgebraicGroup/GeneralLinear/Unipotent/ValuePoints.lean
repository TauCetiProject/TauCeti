/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential

/-!
# Exponentials and logarithms of points of a closed subgroup of `GLₙ` in a value algebra

Let `H` be a closed subgroup of `GLₙ` over a commutative ring `R`, cut out by a Hopf ideal `I` of
the coordinate Hopf algebra, and let `A` be a commutative `R`-algebra containing `ℚ`. The
`A`-valued tangent vectors of `H` at the identity form a Lie subalgebra `Lie(H)(A)` of `𝔤𝔩ₙ(A)`,
the image of `I.lieSubalgebra (B := A)` under `TauCeti.GeneralLinear.tangentLieEquivMatrix`. This
file proves that the finite exponential and logarithm are inverse bijections between the
nilpotent matrices in `Lie(H)(A)` and the unipotent points of `H(A)`.

`TauCeti.GeneralLinear.expEquivHopfIdealPoints` is the case `A = R`. The general case is deduced
from it over the base ring `A`, applied to the scalar extension of `I`: that extension has the
same matrix points and the same matrix Lie algebra as `I`
(`TauCeti.GeneralLinear.hopfIdealPointsSubgroup_map_baseChangeHopfIdeal` and
`TauCeti.GeneralLinear.map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal`). Only the
value algebra is assumed rational, and `H` need not be smooth, connected or reduced, so the
bijection holds on points with values in nonreduced algebras. This is the form in which the
exponential identifies the functor of unipotent points of `H` with the functor of nilpotent
tangent vectors.

When the cotangent space of `H` is finite projective, in particular over a field, `Lie(H)(A)` is
the `A`-span of the Lie algebra of `H`. The unipotent `A`-points of `H` are then the exponentials
of the nilpotent matrices in the scalar extension of the Lie algebra, which is the description of
a unipotent subgroup by the points of its Lie subspace.

## Main declarations

* `TauCeti.GeneralLinear.expSMulHom_mem_hopfIdealPointsSubgroup_of_mem_map_lieSubalgebra`: for a
  nilpotent `X ∈ Lie(H)(A)`, the curve `t ↦ exp(tX)` lies in `H` over every rational `A`-algebra.
* `TauCeti.GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra`:
  for a nilpotent matrix `X` over `A`, `exp X ∈ H(A)` exactly when `X ∈ Lie(H)(A)`.
* `TauCeti.GeneralLinear.log_mem_map_lieSubalgebra_of_mem_hopfIdealPointsSubgroup`: the logarithm
  of a unipotent point of `H(A)` lies in `Lie(H)(A)`.
* `TauCeti.GeneralLinear.expEquivHopfIdealValuePoints`: exponential and logarithm identify the
  nilpotent elements of `Lie(H)(A)` with the unipotent points of `H(A)`.
* `TauCeti.GeneralLinear.toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span`: when the
  cotangent space of `H` is finite projective, `Lie(H)(A)` is the `A`-span of the Lie algebra of
  `H`.
* `TauCeti.GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_span`: in that case
  `exp X ∈ H(A)` exactly when the nilpotent matrix `X` lies in the `A`-span of the Lie algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.c, 14.31 and Proposition 14.32.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.3.
-/

public section

namespace TauCeti.GeneralLinear

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} [CommRing R] (n : ℕ) (I : HopfIdeal R (coordinateHopfAlgebra R n))
  {A : Type max u v} [CommRing A] [Algebra R A] [Algebra ℚ A] {X : Matrix (Fin n) (Fin n) A}

/-- **For a nilpotent `A`-valued tangent vector `X` of a closed subgroup `H` of `GLₙ`, the whole
curve `t ↦ exp(tX)` lies in `H`**, over every rational `A`-algebra. The subgroup is cut out by the
Hopf ideal `I` over `R`, and its `A`-valued tangent vectors are read inside `𝔤𝔩ₙ(A)` through
`tangentLieEquivMatrix`. -/
theorem expSMulHom_mem_hopfIdealPointsSubgroup_of_mem_map_lieSubalgebra (hX : IsNilpotent X)
    (hXI : X ∈ (I.lieSubalgebra (B := A)).map (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom)
    {B : Type w} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra ℚ B]
    (t : B) :
    expSMulHom B (hX.map (algebraMap A B).mapMatrix) (Multiplicative.ofAdd t) ∈
      hopfIdealPointsSubgroup n I B := by
  rw [← hopfIdealPointsSubgroup_map_baseChangeHopfIdeal (A := A) n I B]
  exact expSMulHom_mem_hopfIdealPointsSubgroup n _ hX
    (by rwa [map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal]) t

/-- **A nilpotent matrix over a rational value algebra `A` is an `A`-valued tangent vector of a
closed subgroup of `GLₙ` exactly when its exponential is an `A`-point of the subgroup.** -/
theorem nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra
    (hX : IsNilpotent X) :
    nilpotentExpUnit hX ∈ hopfIdealPointsSubgroup n I A ↔
      X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom := by
  rw [← hopfIdealPointsSubgroup_map_baseChangeHopfIdeal (A := A) n I A,
    ← map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal]
  exact nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff n _ hX

/-- **The logarithm of a unipotent point of a closed subgroup of `GLₙ` with values in a rational
algebra `A` is an `A`-valued tangent vector of the subgroup.** Here `g - 1` is nilpotent, so
`log g` is the finite logarithm series. -/
theorem log_mem_map_lieSubalgebra_of_mem_hopfIdealPointsSubgroup
    (g : Matrix.GeneralLinearGroup (Fin n) A)
    (hg : IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1))
    (hI : g ∈ hopfIdealPointsSubgroup n I A) :
    IsNilpotent.log (g : Matrix (Fin n) (Fin n) A) ∈
      (I.lieSubalgebra (B := A)).map (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom :=
  (nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra n I
    (IsNilpotent.isNilpotent_log hg)).mp (by rwa [Units.nilpotentExpUnit_log g hg])

/-- **The finite exponential and logarithm identify the nilpotent `A`-valued tangent vectors of
a closed subgroup of `GLₙ` with its unipotent `A`-points**, for every rational value algebra `A`.
This is an equivalence of sets, not of groups. -/
noncomputable def expEquivHopfIdealValuePoints :
    {X : Matrix (Fin n) (Fin n) A // X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom ∧ IsNilpotent X} ≃
      {g : Matrix.GeneralLinearGroup (Fin n) A //
        g ∈ hopfIdealPointsSubgroup n I A ∧ IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1)} :=
  (Equiv.subtypeEquivRight fun X ↦ by
      rw [map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal]).trans
    ((expEquivHopfIdealPoints n ((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
        (coordinateHopfAlgebraBaseChangeIso R A n).hom.hom)).trans
      (Equiv.subtypeEquivRight fun g ↦ by
        rw [hopfIdealPointsSubgroup_map_baseChangeHopfIdeal (A := A) n I A]))

/-- The forward map of `expEquivHopfIdealValuePoints` is the finite exponential. -/
@[simp]
theorem coe_expEquivHopfIdealValuePoints_apply
    (X : {X : Matrix (Fin n) (Fin n) A // X ∈ (I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom ∧ IsNilpotent X}) :
    ((expEquivHopfIdealValuePoints n I X : Matrix.GeneralLinearGroup (Fin n) A) :
        Matrix (Fin n) (Fin n) A) = IsNilpotent.exp (X : Matrix (Fin n) (Fin n) A) := by
  simp [expEquivHopfIdealValuePoints]

/-- The inverse map of `expEquivHopfIdealValuePoints` is the finite logarithm. -/
@[simp]
theorem coe_expEquivHopfIdealValuePoints_symm_apply
    (g : {g : Matrix.GeneralLinearGroup (Fin n) A //
        g ∈ hopfIdealPointsSubgroup n I A ∧ IsNilpotent ((g : Matrix (Fin n) (Fin n) A) - 1)}) :
    ((expEquivHopfIdealValuePoints n I).symm g : Matrix (Fin n) (Fin n) A) =
      IsNilpotent.log ((g : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
  simp [expEquivHopfIdealValuePoints]

/-- **The `A`-valued tangent vectors of a closed subgroup of `GLₙ` are the scalar extension of
its Lie algebra.** If the cotangent space of the subgroup cut out by `I` is finite projective, as
it is over a field, then the matrices of its `A`-valued tangent vectors are the `A`-span of the
matrices in its Lie algebra, with entries mapped along `R → A`. -/
theorem toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span
    (A : Type w) [CommRing A] [Algebra R A]
    [Module.Finite R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))]
    [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))] :
    ((I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom).toSubmodule =
      Submodule.span A ((algebraMap R A).mapMatrix ''
        ((I.lieSubalgebra (B := R)).map (tangentLieEquivMatrix (R := R) (B := R) n).toLieHom :
          Set (Matrix (Fin n) (Fin n) R))) := by
  have hA : ((I.lieSubalgebra (B := A)).map
      (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom).toSubmodule =
      (I.lieSubalgebra (B := A)).toSubmodule.map (tangentMatrix (R := R) (B := A) n) := by
    ext X
    simp [LieSubalgebra.mem_map]
  have hR : (((I.lieSubalgebra (B := R)).map
      (tangentLieEquivMatrix (R := R) (B := R) n).toLieHom :
        LieSubalgebra R (Matrix (Fin n) (Fin n) R)) : Set (Matrix (Fin n) (Fin n) R)) =
      tangentMatrix (R := R) (B := R) n '' (I.lieSubalgebra (B := R) :
        Set (Derivation R (coordinateHopfAlgebra R n)
          (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R))) := by
    ext X
    simp [LieSubalgebra.mem_map]
  rw [hA, hR, I.lieSubalgebra_toSubmodule_eq_span_mapValue, Submodule.map_span,
    Set.image_image, Set.image_image]
  congr 2 with d : 1
  rw [tangentMatrix_mapValue, RingHom.mapMatrix_apply]
  exact congrArg (tangentMatrix n d).map (funext (Algebra.ofId_apply A))

/-- **A nilpotent matrix over a rational value algebra `A` exponentiates into a closed subgroup of
`GLₙ` exactly when it lies in the scalar extension of the Lie algebra of the subgroup**, the
`A`-span of the matrices in the Lie algebra. The cotangent space of the subgroup is assumed finite
projective, as it is over a field. -/
theorem nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_span
    [Module.Finite R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))]
    [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))]
    (hX : IsNilpotent X) :
    nilpotentExpUnit hX ∈ hopfIdealPointsSubgroup n I A ↔
      X ∈ Submodule.span A ((algebraMap R A).mapMatrix ''
        ((I.lieSubalgebra (B := R)).map (tangentLieEquivMatrix (R := R) (B := R) n).toLieHom :
          Set (Matrix (Fin n) (Fin n) R))) := by
  rw [nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff_mem_map_lieSubalgebra,
    ← toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span, LieSubalgebra.mem_toSubmodule]

end TauCeti.GeneralLinear
