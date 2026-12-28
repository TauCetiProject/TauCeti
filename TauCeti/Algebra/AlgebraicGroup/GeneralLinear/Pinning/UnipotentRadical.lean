/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Unipotent.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.UnipotentRadical

/-!
# The unipotent radical of the standard Borel subgroup of the general linear group

The Borel subgroup of the standard pinning of `GL_(r+1)` is the group of upper-triangular
matrices. Its unipotent radical, as a closed subgroup of `GL_(r+1)`, is the group of
upper-unitriangular matrices. For `r = 1` these are the matrices `!![1, a; 0, 1]` of `GL₂`. The
statements hold over every field.

## Main declarations

* `TauCeti.GeneralLinear.unipotentRadical_standardPinning_borel`: the defining ideal of the
  unipotent radical.
* `TauCeti.GeneralLinear.mem_points_unipotentRadical_standardPinning_borel_iff`: its points are
  the upper-unitriangular matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

namespace TauCeti.GeneralLinear

universe u v

/-- The unipotent radical of the Borel subgroup of the standard pinning of `GL_(r+1)` is cut out
by the equations of the upper-unitriangular matrices. -/
theorem unipotentRadical_standardPinning_borel (k : Type u) [Field k] (r : ℕ) :
    HopfIdeal.unipotentRadical
        (G := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (r + 1)))
        (standardPinning k r).borel =
      weightUnipotentDefiningHopfIdeal k (UpperTriangular.weights (r + 1)) := by
  rw [standardPinning_borel]
  exact unipotentRadical_weightParabolicDefiningHopfIdeal k _

/-- **The unipotent radical of the Borel subgroup of the standard pinning of `GL_(r+1)` is the
group of upper-unitriangular matrices**, on points in every commutative `k`-algebra. -/
theorem mem_points_unipotentRadical_standardPinning_borel_iff (k : Type u) [Field k] (r : ℕ)
    {A : Type v} [CommRing A] [Algebra k A]
    (g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k (r + 1))
      (CommAlgCat.of k A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k (r + 1))
        (HopfIdeal.unipotentRadical
          (G := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (r + 1)))
          (standardPinning k r).borel) (CommAlgCat.of k A) ↔
      pointsMulEquiv (r + 1) g ∈ upperUnitriangularGroup (Fin (r + 1)) A := by
  rw [unipotentRadical_standardPinning_borel]
  exact UpperTriangular.mem_weightUnipotentDefiningPointsSubgroup_weights_iff k (r + 1) g

end TauCeti.GeneralLinear
