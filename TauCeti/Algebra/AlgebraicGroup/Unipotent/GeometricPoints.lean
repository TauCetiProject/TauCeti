/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Unipotent
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Unipotence by geometric points over an arbitrary field

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `H`. The
comodule definition of unipotence, `TauCeti.unipotentCommHopfAlgProperty` (every nonzero
representation has a nonzero fixed vector), always implies that every geometric point acts
unipotently in every finite-dimensional representation,
`TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty`. For smooth `G` the converse holds
(Milne, Corollary 14.12), and this file proves it over every field.

The proof only uses that `G` is geometrically reduced, that is, `K ⊗[k] H` is reduced for an
algebraic closure `K` of `k`. Then `G_K` is a reduced finite-type group over an algebraically
closed field, whose `K`-points are the `K`-points of `G` under the base-change adjunction and are
therefore unipotent. Kolchin's theorem
(`TauCeti.unipotentCommHopfAlgProperty_of_forall_isUnipotentPoint`) makes `G_K` unipotent, and
unipotence descends from `G_K` to `G` (`TauCeti.unipotentCommHopfAlgProperty.of_baseChange`).

Applied to the smooth group `Uₙ` of upper-unitriangular matrices, whose geometric points are
unipotent, this shows that `Uₙ` is unipotent in the comodule sense over every field.

Some reducedness hypothesis is necessary: over a field of characteristic `p`, the group `μ_p` has
the single geometric point `1`, but its weight-one character has no nonzero fixed vector.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty_of_geometricallyUnipotentPoints`: a geometrically reduced
  finite-type affine group whose geometric points are unipotent is unipotent.
* `TauCeti.unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints_of_isGeometricallyReduced`:
  for geometrically reduced finite-type affine groups, the comodule and geometric-point
  definitions agree.
* `TauCeti.smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent`: a finite-type affine
  group is smooth with unipotent geometric points exactly when it is smooth and unipotent in the
  comodule sense.
* `TauCeti.UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra`: `Uₙ` is
  unipotent in the comodule sense.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.12, p. 283.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **Unipotence from geometric points.** A geometrically reduced finite-type affine group over
any field whose geometric points are all unipotent is unipotent in the comodule sense: by
Kolchin's theorem over an algebraic closure, followed by descent of unipotence. -/
theorem unipotentCommHopfAlgProperty_of_geometricallyUnipotentPoints
    [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H]
    (hH : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H)) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) := by
  have : IsReduced (AlgebraicClosure k ⊗[k] H) :=
    (Algebra.isGeometricallyReduced_field_iff k H).mp inferInstance
  refine unipotentCommHopfAlgProperty.of_baseChange (K := AlgebraicClosure k)
    (unipotentCommHopfAlgProperty_of_forall_isUnipotentPoint fun g ↦ ?_)
  rw [← (AlgHom.baseChangePointsMulEquiv (k := k) (K := AlgebraicClosure k) (A := H)
    (R := AlgebraicClosure k)).apply_symm_apply g]
  exact HopfAlgebra.IsUnipotentPoint.baseChangePointsMulEquiv
    ((geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mp hH _)

/-- **Unipotence by geometric points** (Milne, Corollary 14.12). For a geometrically reduced
finite-type affine group over any field, unipotence in the comodule sense is equivalent to
unipotence of every geometric point in every finite-dimensional representation. -/
theorem unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints_of_isGeometricallyReduced
    [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H] :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) ↔
      geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  ⟨unipotentCommHopfAlgProperty.geometricallyUnipotentPoints,
    unipotentCommHopfAlgProperty_of_geometricallyUnipotentPoints⟩

/-- **Smooth unipotent groups are unipotent** (Milne, Corollary 14.12). A finite-type affine group
over any field is smooth with unipotent geometric points exactly when it is smooth and unipotent
in the comodule sense. -/
theorem smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    smoothUnipotentCommHopfAlgProperty k H ↔
      Algebra.Smooth k H ∧ unipotentCommHopfAlgProperty k H.obj := by
  rw [smoothUnipotentCommHopfAlgProperty_iff]
  refine and_congr_right fun _ ↦ ?_
  -- The bundled object `H.obj` is `CommHopfAlgCat.of k H` up to structure eta, so the comparison
  -- for the underlying Hopf algebra rewrites it; smoothness supplies geometric reducedness.
  rw [unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints_of_isGeometricallyReduced,
    geometricallyUnipotentPointsCommHopfAlgProperty_iff]

/-- **The upper-unitriangular group `Uₙ` is unipotent** in the comodule sense, over every field:
it is smooth with unipotent geometric points. -/
theorem UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra (n : ℕ)
    (k : Type u) [Field k] :
    unipotentCommHopfAlgProperty k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n)) := by
  rw [← UpperUnitriangular.finiteTypeCoordinateHopfAlgebra_obj]
  exact ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    (UpperUnitriangular.smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)).2

end TauCeti
