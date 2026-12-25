/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
import TauCeti.LinearAlgebra.Semisimple

/-!
# Points of the multiplicative group are semisimple

Transporting semisimplicity of points of the diagonalizable group `D(ℤ)` across the standard
bialgebra isomorphism proves that every point of the multiplicative group `𝔾ₘ` is semisimple.
Moreover the product of a semisimple point of an affine group and a commuting value of a cocharacter
is semisimple, over any field.

## Main declarations

* `TauCeti.MultiplicativeGroup.isSemisimplePoint`: every point of `𝔾ₘ` is semisimple.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.mul_pointsHom`: multiplication by a commuting value of a
  cocharacter preserves semisimple points.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u x

namespace MultiplicativeGroup

variable {R : Type u} {K : Type x} [CommSemiring R] [Field K] [Algebra R K]

/-- **Every point of the multiplicative group `𝔾ₘ` is a semisimple point.** -/
theorem isSemisimplePoint
    (g : WithConv (LaurentPolynomial R →ₐ[R] K)) :
    HopfAlgebra.IsSemisimplePoint g := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  have h := DiagonalizableGroup.isSemisimplePoint
    (BialgHom.mapDomain e.symm.toBialgHom g)
  exact (HopfAlgebra.isSemisimplePoint_mapDomain_iff e.symm g).mp h

end MultiplicativeGroup

/-- The product of a semisimple point and a commuting value of a cocharacter is semisimple. Unlike
`TauCeti.HopfAlgebra.IsSemisimplePoint.mul_of_commute` this does not need a perfect field, because
the values of a cocharacter are diagonalizable in every representation. -/
theorem HopfAlgebra.IsSemisimplePoint.mul_pointsHom {k : Type u} {H : Type x} [Field k]
    [CommRing H] [_root_.HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)} (hg : IsSemisimplePoint g)
    (l : H →ₐc[k] LaurentPolynomial k) (u : kˣ) (h : Commute g (Cocharacter.pointsHom k l u)) :
    IsSemisimplePoint (g * Cocharacter.pointsHom k l u) := by
  rw [isSemisimplePoint_def] at hg ⊢
  intro M
  have hM := hg M
  rw [isSemisimple_pointsAction_iff_basePointsRepresentation] at hM ⊢
  rw [map_mul]
  refine hM.mul_of_commute_of_iSup_eigenspace_eq_top (h.map _) (eq_top_iff.2 ?_)
  rw [← l.iSup_cocharacterWeightSpace_eq_top M]
  exact iSup_le fun i ↦ le_iSup_of_le ((u ^ i : kˣ) : k) fun v hv ↦
    Module.End.mem_eigenspace_iff.mpr <|
      l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace u hv

end TauCeti
