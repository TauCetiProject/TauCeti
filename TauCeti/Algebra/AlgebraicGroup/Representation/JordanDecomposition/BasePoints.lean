/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality

/-!
# Representations preserve the Jordan decomposition of rational points

Let `G` be an affine group over a perfect field `k` with coordinate Hopf algebra `H`, and let `g` be
a `k`-point with Jordan decomposition `g = gₛ gᵤ`. On a finite-dimensional representation `M`, in
any universe, `gₛ` and `gᵤ` act by the semisimple and the unipotent factor of the action of `g`.

## Main results

* `TauCeti.HopfAlgebra.Point.toHomUnits_basePointsRepresentation_semisimplePart` and
  `.toHomUnits_basePointsRepresentation_unipotentPart`: the two parts act by the two factors.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open LinearMap WithConv

namespace TauCeti.HopfAlgebra

universe u

private theorem Point.toHomUnits_basePointsRepresentation_jordanParts {k H : Type u} [Field k]
    [PerfectField k] [CommRing H] [_root_.HopfAlgebra k H] (g : WithConv (H →ₐ[k] k))
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    (Comodule.basePointsRepresentation (H := H) M).toHomUnits (semisimplePart k H k g) =
      GeneralLinearGroup.semisimplePart
        ((Comodule.basePointsRepresentation (H := H) M).toHomUnits g) ∧
    (Comodule.basePointsRepresentation (H := H) M).toHomUnits (unipotentPart k H k g) =
      GeneralLinearGroup.unipotentPart
        ((Comodule.basePointsRepresentation (H := H) M).toHomUnits g) := by
  refine GeneralLinearGroup.isSemisimple_isUnipotent_unique
    ((GeneralLinearGroup.isSemisimple_def _).2 ?_)
    ((GeneralLinearGroup.isUnipotent_def ((Comodule.basePointsRepresentation (H := H) M).toHomUnits
      (unipotentPart k H k g))).2 ?_)
    ((commute_semisimplePart_unipotentPart k H k g).map _)
    (GeneralLinearGroup.isSemisimple_semisimplePart _)
    (GeneralLinearGroup.isUnipotent_unipotentPart _)
    (GeneralLinearGroup.commute_semisimplePart_unipotentPart _) ?_
  · exact (isSemisimplePoint_semisimplePart g).isSemisimple_basePointsRepresentation
  · exact (isUnipotentPoint_unipotentPart k H k g).isNilpotent_basePointsRepresentation_sub_one M
  · rw [← map_mul, semisimplePart_mul_unipotentPart,
      GeneralLinearGroup.semisimplePart_mul_unipotentPart]

/-- **Representations preserve the Jordan decomposition**: over a perfect field the semisimple part
of a rational point acts on a finite-dimensional representation by the semisimple factor of the
action of the point. The representation may lie in any universe. -/
theorem Point.toHomUnits_basePointsRepresentation_semisimplePart {k H : Type u} [Field k]
    [PerfectField k] [CommRing H] [_root_.HopfAlgebra k H] (g : WithConv (H →ₐ[k] k))
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    (Comodule.basePointsRepresentation (H := H) M).toHomUnits (semisimplePart k H k g) =
      GeneralLinearGroup.semisimplePart
        ((Comodule.basePointsRepresentation (H := H) M).toHomUnits g) :=
  (toHomUnits_basePointsRepresentation_jordanParts g M).1

/-- **Representations preserve the Jordan decomposition**: over a perfect field the unipotent part
of a rational point acts on a finite-dimensional representation by the unipotent factor of the
action of the point. The representation may lie in any universe. -/
theorem Point.toHomUnits_basePointsRepresentation_unipotentPart {k H : Type u} [Field k]
    [PerfectField k] [CommRing H] [_root_.HopfAlgebra k H] (g : WithConv (H →ₐ[k] k))
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    (Comodule.basePointsRepresentation (H := H) M).toHomUnits (unipotentPart k H k g) =
      GeneralLinearGroup.unipotentPart
        ((Comodule.basePointsRepresentation (H := H) M).toHomUnits g) :=
  (toHomUnits_basePointsRepresentation_jordanParts g M).2

end TauCeti.HopfAlgebra
