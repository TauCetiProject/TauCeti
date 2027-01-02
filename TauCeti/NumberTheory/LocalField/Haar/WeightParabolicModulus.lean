/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.NumberTheory.LocalField.Haar.Unipotent.RadicalModulus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology

/-!
# The modulus character of the standard parabolic subgroups of `GL_N`

Let `F` be a nonarchimedean local field and `w : Fin N → ℤ` a weight. The closed subgroup `P(w)` of
`GL_N` consists of the matrices whose `(i, j)` entry vanishes if `w i < w j`. This file identifies
its modulus character `TauCeti.HopfIdeal.unipotentRadicalModulusChar`, which is defined by the
unipotent radical of `P(w)` as an algebraic group, with the character `TauCeti.blockModulusChar` of
the group of block triangular matrices, which is defined by block unitriangular matrices and has
explicit values.

## Main results

* `TauCeti.GeneralLinear.unipotentRadicalModulusChar_weightParabolicDefiningHopfIdeal`: the two
  modulus characters agree.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open TauCeti.PointTopology OrderDual

universe u

namespace TauCeti.GeneralLinear

variable {F : Type u} [Field F] {N : ℕ}

/-- **The modulus character of the standard parabolic subgroups of `GL_N`**, defined by the
unipotent radical of the algebraic group `P(w)`, is the modulus character of the group of block
triangular matrices. -/
theorem unipotentRadicalModulusChar_weightParabolicDefiningHopfIdeal [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (w : Fin N → ℤ) {A : Type*} [Monoid A]
    (u : Aˣ)
    {b : CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra F N)
      (weightParabolicDefiningHopfIdeal F w) (CommAlgCat.of F F)}
    {p : blockTriangularGroup F (toDual ∘ w)} (hbp : pointsMulEquiv (R := F) (A := F) N b = p) :
    HopfIdeal.unipotentRadicalModulusChar
        (G := FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F N))
        (weightParabolicDefiningHopfIdeal F w) u b =
      blockModulusChar F (toDual ∘ w) u p := by
  rw [HopfIdeal.unipotentRadicalModulusChar_def, Units.blockModulusChar_def]
  exact ((pointsContinuousMulEquiv N).modulusChar_eq_modulusChar _ _ _ _ _
    (by rw [coe_pointsContinuousMulEquiv]
        exact map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal F w) u
    ((pointsContinuousMulEquiv_apply N _).trans hbp)).symm

end TauCeti.GeneralLinear
