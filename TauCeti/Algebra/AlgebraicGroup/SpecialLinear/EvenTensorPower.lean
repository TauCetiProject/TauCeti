/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.EssImage
import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# The even tensor powers of the standard representation of `SL₂` come from `PGL₂`

Let `V` be the standard representation of `SL₂` over a commutative ring `R`. Every product of two
matrix coefficients of `V` lies in the image of the coordinate map `O(PGL₂) → O(SL₂)` of the
conjugation homomorphism `SL₂ → PGL₂`: this image contains the products `x_{pi} (x⁻¹)_{jq}`, and the
entries of `x⁻¹` are, up to sign, those of `x`. If `O(PGL₂)` is flat over `R`, for example if `R` is
a field, then `V ⊗ V`, and with it every even tensor power of `V`, is the restriction of a
representation of `PGL₂`.

If `2 = 0` in `R`, then the central element `-1` of `SL₂(R)` is trivial, so its action does not
detect the representations that come from `PGL₂`. The argument with coefficients does not depend on
the characteristic.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule

/-- The products of two entries of the generic matrix of `SL₂` lie in the image of `O(PGL₂)`. -/
private theorem coefficient_mul_coefficient_mem_range (p i r s : Fin 2) :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) p i *
        Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) r s ∈
      (conjugationMap 2 R).hom.toAlgHom.range := by
  set x := Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2))
    with hx
  have hx' : x = (GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom :=
    coefficientMatrix_basisFun R 2
  have hinv : x⁻¹ = x.adjugate := by
    rw [Matrix.inv_def, hx, det_coefficientMatrix_basisFun, Ring.inverse_one, one_smul]
  have key (j q : Fin 2) : x p i * x⁻¹ j q ∈ (conjugationMap 2 R).hom.toAlgHom.range := by
    rw [hx']
    exact genericMatrix_mul_inv_mem_range_conjugationMap 2 R p i j q
  rw [hinv, Matrix.adjugate_fin_two] at key
  fin_cases r <;> fin_cases s
  · simpa using key 1 1
  · simpa using neg_mem (key 0 1)
  · simpa using neg_mem (key 1 0)
  · simpa using key 0 0

/-- The products of two matrix coefficients of the standard representation of `SL₂` lie in the image
of `O(PGL₂)`. -/
private theorem matrixCoefficientSubmodule_mul_le :
    Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R 2)
          (M := Fin 2 → R) *
        Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R 2)
          (M := Fin 2 → R) ≤
      LinearMap.range (conjugationMap 2 R).hom.toCoalgHom.toLinearMap := by
  have h (p i r s : Fin 2) := coefficient_mul_coefficient_mem_range R p i r s
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  have h₁ (p i : Fin 2) : Comodule.matrixCoefficientSubmodule (R := R)
      (C := coordinateHopfAlgebra R 2) (M := Fin 2 → R) ≤
        (LinearMap.range (conjugationMap 2 R).hom.toCoalgHom.toLinearMap).comap
          (LinearMap.mulLeft R (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
            (Pi.basisFun R (Fin 2)) p i)) :=
    (Pi.basisFun R (Fin 2)).matrixCoefficientSubmodule_le_of_coefficientMatrix_mem (h p i)
  have h₂ : Comodule.matrixCoefficientSubmodule (R := R)
      (C := coordinateHopfAlgebra R 2) (M := Fin 2 → R) ≤
        (LinearMap.range (conjugationMap 2 R).hom.toCoalgHom.toLinearMap).comap
          (LinearMap.mulRight R y) :=
    (Pi.basisFun R (Fin 2)).matrixCoefficientSubmodule_le_of_coefficientMatrix_mem
      fun p i => h₁ p i hy
  exact h₂ hx

variable [Module.Flat R (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 R)]

/-- **The tensor square of the standard representation of `SL₂` comes from `PGL₂`**, if `O(PGL₂)` is
flat over the base ring. -/
theorem tensorObj_mem_essImage_corestrict_conjugationMap :
    (FGComoduleCat.corestrict.{u, u, u, u} (conjugationMap 2 R).hom.toCoalgHom).essImage
      (FGComoduleCat.of (Fin 2 → R) ⊗ FGComoduleCat.of (Fin 2 → R)) := by
  -- The underlying module of the tensor product of comodules is the tensor product of modules.
  have : Module.Free R ↥(FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R) ⊗
      FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)) :=
    inferInstanceAs (Module.Free R (TensorProduct R (Fin 2 → R) (Fin 2 → R)))
  rw [CoalgHom.essImage_corestrict_iff _ (injective_conjugationMap 2 R),
    FGComoduleCat.matrixCoefficientSubmodule_tensorObj]
  exact matrixCoefficientSubmodule_mul_le R

/-- **The even tensor powers of the standard representation of `SL₂` come from `PGL₂`**, if
`O(PGL₂)` is flat over the base ring. -/
theorem tensorPow_mem_essImage_corestrict_conjugationMap {n : ℕ} (hn : Even n) :
    (FGComoduleCat.corestrict.{u, u, u, u} (conjugationMap 2 R).hom.toCoalgHom).essImage
      (tensorPow (FGComoduleCat.of (Fin 2 → R)) n) := by
  obtain ⟨j, rfl⟩ := hn.two_dvd
  induction j with
  | zero => exact ObjectProperty.prop_unit _
  | succ j ih =>
    exact Functor.essImage.ofIso (α_ _ _ (tensorPow (FGComoduleCat.of (Fin 2 → R)) (2 * j)))
      (ObjectProperty.prop_tensor (tensorObj_mem_essImage_corestrict_conjugationMap R)
        (ih (even_two_mul j)))

end TauCeti.SpecialLinear
