/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Geometry
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
import Mathlib.RingTheory.Smooth.Flat

/-!
# Geometry of the upper-triangular subgroup scheme

The standard upper-triangular subgroup of `GL_n` is the weight parabolic for the strictly
decreasing weights `i ↦ n - 1 - i`. This file specializes the general geometry of weight
parabolics to establish smoothness and geometric connectedness of the upper-triangular group
over an arbitrary commutative ring for smoothness and over a field for geometric connectedness.

## Main declarations

* `TauCeti.GeneralLinear.UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra`:
  the upper-triangular coordinate Hopf algebra is smooth.
* `TauCeti.GeneralLinear.UpperTriangular.
    geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra`:
  the upper-triangular coordinate Hopf algebra is geometrically connected.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12--13 and 17.
* T. A. Springer, *Linear Algebraic Groups*, Sections 6.2--6.3.
-/

public section

namespace TauCeti.GeneralLinear

universe u

noncomputable section

namespace UpperTriangular

variable (n : ℕ)

/-- **The standard upper-triangular subgroup of `GL_n` is smooth over every commutative ring.** -/
theorem smoothCommHopfAlgProperty_coordinateHopfAlgebra
    (R : Type u) [CommRing R] :
    smoothCommHopfAlgProperty R (coordinateHopfAlgebra R n) :=
  smoothCommHopfAlgProperty_weightParabolicCoordinateHopfAlgebra
    R (weights n)

/-- The coordinate ring of the upper triangular subgroup is flat over the base ring. -/
instance flat_coordinateHopfAlgebra (R : Type u) [CommRing R] :
    Module.Flat R (GeneralLinear.coordinateHopfAlgebra R n ⧸ (definingHopfIdeal R n).toIdeal) := by
  have : Algebra.Smooth R (coordinateHopfAlgebra R n) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_coordinateHopfAlgebra n R)
  exact Algebra.Smooth.flat R (coordinateHopfAlgebra R n)

/-- A vector of a subcomodule has a given upper triangular weight precisely when its image in
the ambient comodule has that weight. -/
theorem mem_weightSpace_subcomodule_iff {R : Type u} [CommRing R] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V]
    [Comodule R (GeneralLinear.coordinateHopfAlgebra R n) V]
    {W : Subcomodule R (GeneralLinear.coordinateHopfAlgebra R n) V}
    {χ : GroupLike R (coordinateHopfAlgebra R n)} {v : W} :
    v ∈ (definingHopfIdeal R n).weightSpace W χ ↔
      (v : V) ∈ (definingHopfIdeal R n).weightSpace V χ := by
  rw [HopfIdeal.weightSpace_subcomodule, Submodule.mem_comap, SMulMemClass.subtype_apply]

/-- **The standard upper-triangular subgroup of `GL_n` is geometrically connected over every
field.** -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
    (k : Type u) [Field k] :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k n) :=
  geometricallyConnectedCommHopfAlgProperty_weightParabolicCoordinateHopfAlgebra
    k (weights n)

end UpperTriangular

end

end TauCeti.GeneralLinear
