/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic

/-!
# Right translation on the coordinate algebra of the special linear group

A rational point `g` of `SLₙ` acts on the coordinate algebra by right translation,
`(ρ_g f)(x) = f(x g)`. On the generic matrix this is right multiplication by the matrix of `g`:
the entry `xᵢⱼ` is sent to `∑ₗ xᵢₗ gₗⱼ`.

## Main declarations

* `TauCeti.SpecialLinear.map_rightTranslationAlgHom_genericMatrix`: right translation by `g` maps
  the generic matrix to its product with the matrix of `g`.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **Right translation of the generic matrix.** Right translation by a rational point `g` of
`SLₙ` multiplies the generic matrix on the right by the matrix of `g`. -/
theorem map_rightTranslationAlgHom_genericMatrix
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) :
    ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom).map
        (HopfAlgebra.rightTranslationAlgHom g) =
      (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom *
        (pointsMulEquiv (R := R) (A := R) n g : Matrix (Fin n) (Fin n) R).map
          (algebraMap R (coordinateHopfAlgebra R n)) := by
  ext i j
  -- The coordinate map of right translation is the generic point times the constant point `g`.
  have h := congrArg (pointsMulEquiv (R := R) (A := coordinateHopfAlgebra R n) n)
    (HopfAlgebra.toConv_rightTranslationAlgHom g)
  rw [map_mul, pointsMulEquiv_mapValue] at h
  have hij := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) (coordinateHopfAlgebra R n) ↦
    (M : Matrix (Fin n) (Fin n) (coordinateHopfAlgebra R n)) i j) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply] at hij
  rw [coe_pointsMulEquiv_apply, ofConv_toConv] at hij
  rw [Matrix.map_apply, hij, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coe_pointsMulEquiv_apply, ofConv_toConv, AlgHom.id_apply]
  simp

end TauCeti.SpecialLinear
