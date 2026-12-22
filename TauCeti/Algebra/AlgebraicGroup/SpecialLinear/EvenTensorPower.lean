/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.EssImage
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# The even tensor powers of the standard representation of `SL₂` come from `PGL₂`

Let `V` be the standard representation of `SL₂` over a field `k`. Every product of two matrix
coefficients of `V` lies in the image of the coordinate map `O(PGL₂) → O(SL₂)` of the conjugation
homomorphism `SL₂ → PGL₂`: this image contains the products `x_{pi} (x⁻¹)_{jq}`, and the entries of
`x⁻¹` are, up to sign, those of `x`. So `V ⊗ V`, and with it every even tensor power of `V`, is the
restriction of a representation of `PGL₂`.

In characteristic two the central element `-1` of `SL₂(k)` is trivial, so its action does not detect
the representations that come from `PGL₂`. The argument with coefficients holds in every
characteristic.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

attribute [local instance] standardComodule

/-- The products of two entries of the generic matrix of `SL₂` lie in the image of `O(PGL₂)`. -/
private theorem coefficient_mul_coefficient_mem_range (p i r s : Fin 2) :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2) (Pi.basisFun k (Fin 2)) p i *
        Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2) (Pi.basisFun k (Fin 2)) r s ∈
      (conjugationMap 2 k).hom.toAlgHom.range := by
  set x := Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2) (Pi.basisFun k (Fin 2))
    with hx
  have hx' : x = (GeneralLinear.genericMatrix k 2).map (coordinateMap k 2).hom :=
    coefficientMatrix_basisFun k 2
  have hinv : x⁻¹ = x.adjugate := by
    rw [Matrix.inv_def, hx, det_coefficientMatrix_basisFun, Ring.inverse_one, one_smul]
  have key (j q : Fin 2) : x p i * x⁻¹ j q ∈ (conjugationMap 2 k).hom.toAlgHom.range := by
    have h := congrFun (congrFun (map_genericMatrix_conjugationMap 2 k)
      (finProdFinEquiv (p, q))) (finProdFinEquiv (i, j))
    rw [← hx', ProjectiveGeneralLinear.conjugationMatrix_apply] at h
    simp only [Equiv.symm_apply_apply] at h
    rw [← h]
    exact ⟨_, rfl⟩
  rw [hinv, Matrix.adjugate_fin_two] at key
  fin_cases r <;> fin_cases s
  · simpa using key 1 1
  · simpa using neg_mem (key 0 1)
  · simpa using neg_mem (key 1 0)
  · simpa using key 0 0

/-- The products of two matrix coefficients of the standard representation of `SL₂` lie in the image
of `O(PGL₂)`. -/
private theorem matrixCoefficientSubmodule_mul_le :
    Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
          (M := Fin 2 → k) *
        Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
          (M := Fin 2 → k) ≤
      LinearMap.range (conjugationMap 2 k).hom.toCoalgHom.toLinearMap := by
  have h (p i r s : Fin 2) := coefficient_mul_coefficient_mem_range k p i r s
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  have h₁ (p i : Fin 2) : Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k 2) (M := Fin 2 → k) ≤
        (LinearMap.range (conjugationMap 2 k).hom.toCoalgHom.toLinearMap).comap
          (LinearMap.mulLeft k (Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2)
            (Pi.basisFun k (Fin 2)) p i)) :=
    (Pi.basisFun k (Fin 2)).matrixCoefficientSubmodule_le_of_coefficientMatrix_mem (h p i)
  have h₂ : Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k 2) (M := Fin 2 → k) ≤
        (LinearMap.range (conjugationMap 2 k).hom.toCoalgHom.toLinearMap).comap
          (LinearMap.mulRight k y) :=
    (Pi.basisFun k (Fin 2)).matrixCoefficientSubmodule_le_of_coefficientMatrix_mem
      fun p i => h₁ p i hy
  exact h₂ hx

/-- **The tensor square of the standard representation of `SL₂` comes from `PGL₂`.** -/
theorem tensorObj_mem_essImage_corestrict_conjugationMap :
    (FGComoduleCat.corestrict.{u, u, u, u} (conjugationMap 2 k).hom.toCoalgHom).essImage
      (FGComoduleCat.of (Fin 2 → k) ⊗ FGComoduleCat.of (Fin 2 → k)) := by
  rw [CoalgHom.essImage_corestrict_iff _ (injective_conjugationMap 2 k),
    FGComoduleCat.matrixCoefficientSubmodule_tensorObj]
  exact matrixCoefficientSubmodule_mul_le k

/-- **The even tensor powers of the standard representation of `SL₂` come from `PGL₂`.** -/
theorem tensorPow_mem_essImage_corestrict_conjugationMap {n : ℕ} (hn : Even n) :
    (FGComoduleCat.corestrict.{u, u, u, u} (conjugationMap 2 k).hom.toCoalgHom).essImage
      (tensorPow (FGComoduleCat.of (Fin 2 → k)) n) := by
  obtain ⟨j, rfl⟩ := hn.two_dvd
  induction j with
  | zero => exact ObjectProperty.prop_unit _
  | succ j ih =>
    exact Functor.essImage.ofIso (α_ _ _ (tensorPow (FGComoduleCat.of (Fin 2 → k)) (2 * j)))
      (ObjectProperty.prop_tensor (tensorObj_mem_essImage_corestrict_conjugationMap k)
        (ih (even_two_mul j)))

end TauCeti.SpecialLinear
