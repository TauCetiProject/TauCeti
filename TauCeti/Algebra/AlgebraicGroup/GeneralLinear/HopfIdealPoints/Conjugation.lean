/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# Points of a conjugate of a closed subgroup of `GLₙ`

Let `N ⊆ GLₙ` be a closed subgroup over a commutative ring `R`, cut out by a Hopf ideal `I`, and let
`a` be a point of `GLₙ` over `R`. The conjugate `a N a⁻¹` is cut out by `I.conjugate a`
(`TauCeti.HopfIdeal.conjugate`). For every commutative `R`-algebra `A`, its group of `A`-valued
points, as a group of matrices, is the conjugate of the group of `A`-valued points of `N` by the
matrix of `a`.

## Main results

* `TauCeti.GeneralLinear.hopfIdealPointsSubgroup_conjugate`: the matrix points of a conjugate
  subgroup.
-/

public section

open scoped Pointwise

namespace TauCeti.GeneralLinear

universe u w

/-- The matrices over `A` in the conjugate `a N a⁻¹` of a closed subgroup `N` of `GLₙ` are the
conjugates, by the matrix of `a`, of the matrices over `A` in `N`. -/
@[simp]
theorem hopfIdealPointsSubgroup_conjugate {R : Type u} [CommRing R] {n : ℕ}
    (I : HopfIdeal R (coordinateHopfAlgebra R n))
    (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (A : Type w) [CommRing A] [Algebra R A] :
    hopfIdealPointsSubgroup n (I.conjugate a) A =
      MulAut.conj (Matrix.GeneralLinearGroup.map (algebraMap R A) (pointsMulEquiv n a)) •
        hopfIdealPointsSubgroup n I A := by
  have ha : Matrix.GeneralLinearGroup.map (algebraMap R A) (pointsMulEquiv n a) =
      pointsMulEquiv n (AlgHom.mapValue (Algebra.ofId R A) a) :=
    (pointsMulEquiv_mapValue n (Algebra.ofId R A) a).symm
  ext g
  obtain ⟨x, rfl⟩ := (pointsMulEquiv (R := R) n).surjective g
  rw [pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    CommHopfAlgCat.quotientPointsSubgroup_conjugate, ha,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, MulAut.smul_def, MulAut.conj_inv_apply, MulAut.conj_inv_apply,
    ← pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff, map_mul, map_mul, map_inv]

end TauCeti.GeneralLinear
