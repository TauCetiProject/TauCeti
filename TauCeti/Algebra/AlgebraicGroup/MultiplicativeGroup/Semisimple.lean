/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points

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
* `TauCeti.HopfAlgebra.isSemisimplePoint_mul_pointsHom_iff`: it also reflects them.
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
theorem HopfAlgebra.IsSemisimplePoint.mul_pointsHom {R : Type u} {H : Type*} {K : Type x}
    [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H] [Field K] [Algebra R K]
    {g : WithConv (H →ₐ[R] K)} (hg : IsSemisimplePoint g) (l : H →ₐc[R] LaurentPolynomial R)
    (u : Kˣ) (h : Commute g (Cocharacter.pointsHom K l u)) :
    IsSemisimplePoint (g * Cocharacter.pointsHom K l u) := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  have hu : Cocharacter.pointsHom K l u = BialgHom.mapDomain (e.toBialgHom.comp l)
      (BialgHom.mapDomain e.symm.toBialgHom (toConv (laurentEval (R := R) u))) := by
    rw [Cocharacter.pointsHom_apply]
    apply WithConv.ext
    ext x
    simp
  rw [hu] at h ⊢
  exact hg.mul_mapDomain_monoidAlgebra _ _ h

/-- The product of a point and a commuting value of a cocharacter is semisimple exactly when the
point is. -/
theorem HopfAlgebra.isSemisimplePoint_mul_pointsHom_iff {R : Type u} {H : Type*} {K : Type x}
    [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H] [Field K] [Algebra R K]
    {g : WithConv (H →ₐ[R] K)} (l : H →ₐc[R] LaurentPolynomial R) (u : Kˣ)
    (h : Commute g (Cocharacter.pointsHom K l u)) :
    IsSemisimplePoint (g * Cocharacter.pointsHom K l u) ↔ IsSemisimplePoint g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.mul_pointsHom l u h⟩
  have hu : Commute (g * Cocharacter.pointsHom K l u) (Cocharacter.pointsHom K l u⁻¹) := by
    rw [map_inv]
    exact (h.mul_left (Commute.refl _)).inv_right
  simpa [mul_assoc, ← map_mul] using hg.mul_pointsHom l u⁻¹ hu

end TauCeti
