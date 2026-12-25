/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Representations preserve the Jordan decomposition of rational points

Let `G` be an affine group over a perfect field `k` with coordinate Hopf algebra `H`, and let `g` be
a `k`-point with Jordan decomposition `g = gₛ gᵤ`. On a finite-dimensional representation `M`, in
any universe, the point `gᵤ` acts by a unipotent operator, and `gₛ` acts by the semisimple factor of
the action of `g`.

## Main results

* `TauCeti.HopfAlgebra.isUnipotentPoint_unipotentPart`: the unipotent part of a point is a unipotent
  point.
* `TauCeti.HopfAlgebra.IsUnipotentPoint.isNilpotent_basePointsRepresentation_sub_one`: a unipotent
  point acts unipotently.
* `TauCeti.HopfAlgebra.Point.toHomUnits_basePointsRepresentation_semisimplePart`: the semisimple
  part acts by the semisimple factor.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open LinearMap WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u

/-- A unipotent base-valued point acts on every finite-dimensional comodule by an operator `ρ(u)`
with `ρ(u) - 1` nilpotent. The comodule may lie in any universe. -/
theorem IsUnipotentPoint.isNilpotent_basePointsRepresentation_sub_one {k : Type*} {H : Type*}
    [Field k] [CommRing H] [_root_.HopfAlgebra k H] {u : WithConv (H →ₐ[k] k)}
    (hu : IsUnipotentPoint u) (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M]
    [FiniteDimensional k M] :
    IsNilpotent (Comodule.basePointsRepresentation (H := H) M u - 1) := by
  -- Transport `M` to a coordinate space, which lies in the universe of `k`.
  let e : M ≃ₗ[k] (Fin (Module.finrank k M) → k) := (Module.finBasis k M).equivFun
  let _ : Comodule k H (Fin (Module.finrank k M) → k) := Comodule.Transport (C := H) e
  let e' : (k ⊗[k] (Fin (Module.finrank k M) → k)) ≃ₗ[k] M := (TensorProduct.lid k _).trans e.symm
  have h := (isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one u).1 hu
    (FGComoduleCat.of (R := k) (C := H) (Fin (Module.finrank k M) → k))
  have key : Comodule.basePointsRepresentation (H := H) M u =
      e'.conjRingEquiv (Comodule.endOfPoint (Fin (Module.finrank k M) → k) u.ofConv) := by
    refine LinearMap.ext fun m ↦ e.injective ?_
    have hm := (Comodule.transportToHom (R := k) (C := H) e).map_basePointsRepresentation u m
    rw [Comodule.transportToHom_apply, Comodule.transportToHom_apply] at hm
    rw [hm, Comodule.basePointsRepresentation_apply, LinearEquiv.conjRingEquiv_apply_apply]
    simp only [e', LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply]
  rw [key, ← map_one e'.conjRingEquiv, ← map_sub]
  exact h.map e'.conjRingEquiv

/-- The unipotent part of a point is a unipotent point. -/
@[simp]
theorem isUnipotentPoint_unipotentPart {k H K : Type u} [Field k] [CommRing H]
    [_root_.HopfAlgebra k H] [Field K] [Algebra k K] [PerfectField K] (g : WithConv (H →ₐ[k] K)) :
    IsUnipotentPoint (Point.unipotentPart k H K g) :=
  Point.jordanDecomposition_snd k H K g ▸ (Point.jordanDecomposition_spec k H K g).2.1

/-- **Representations preserve the Jordan decomposition**: over a perfect field the semisimple part
of a rational point acts on a finite-dimensional representation by the semisimple factor of the
action of the point. The representation may lie in any universe. -/
theorem Point.toHomUnits_basePointsRepresentation_semisimplePart {k H : Type u} [Field k]
    [PerfectField k] [CommRing H] [_root_.HopfAlgebra k H] (g : WithConv (H →ₐ[k] k))
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    (Comodule.basePointsRepresentation (H := H) M).toHomUnits (semisimplePart k H k g) =
      GeneralLinearGroup.semisimplePart
        ((Comodule.basePointsRepresentation (H := H) M).toHomUnits g) := by
  refine (GeneralLinearGroup.isSemisimple_isUnipotent_unique
    ((GeneralLinearGroup.isSemisimple_def _).2 ?_)
    ((GeneralLinearGroup.isUnipotent_def ((Comodule.basePointsRepresentation (H := H) M).toHomUnits
      (unipotentPart k H k g))).2 ?_)
    ((commute_semisimplePart_unipotentPart k H k g).map _)
    (GeneralLinearGroup.isSemisimple_semisimplePart _)
    (GeneralLinearGroup.isUnipotent_unipotentPart _)
    (GeneralLinearGroup.commute_semisimplePart_unipotentPart _) ?_).1
  · exact (isSemisimplePoint_semisimplePart g).isSemisimple_basePointsRepresentation
  · exact (isUnipotentPoint_unipotentPart g).isNilpotent_basePointsRepresentation_sub_one M
  · rw [← map_mul, semisimplePart_mul_unipotentPart,
      GeneralLinearGroup.semisimplePart_mul_unipotentPart]

end TauCeti.HopfAlgebra
