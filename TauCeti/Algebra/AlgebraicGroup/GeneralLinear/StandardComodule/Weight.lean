/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# Weights of the standard representation of `GL_n`

The diagonal torus of `GL_n` acts on the standard basis vector `e_l` of `kⁿ` through its `l`-th
coordinate character: `e_l` lies in the weight space of the character `e_l`.

## Main declarations

* `TauCeti.GeneralLinear.single_mem_weightSpace_diagonalTorus`: the standard basis vector `e_l`
  has the diagonal-torus weight `e_l`.
* `TauCeti.GeneralLinear.single_mem_cocharacterWeightSpace_weightCocharacter`: the standard basis
  vector `e_i` has weight `w i` for the weight cocharacter `t ↦ diag(t ^ w 0, ..., t ^ w (n - 1))`.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [CommRing k] {n : ℕ}

attribute [local instance] standardComodule

/-- The standard basis vector `e_l` of `kⁿ` has the diagonal-torus weight `e_l`. -/
theorem single_mem_weightSpace_diagonalTorus (l : Fin n) :
    (Pi.single l 1 : Fin n → k) ∈ DiagonalizableGroup.weightSpace (Fin n → k)
      (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (Multiplicative.ofAdd (Finsupp.single (ULift.up l) 1)) := by
  -- `diagonalTorusCoordinateMap_X` is stated for the bialgebra map; the weight space applies the
  -- same map through its underlying coalgebra map.
  have hX (i : Fin n) :
      (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom.toLinearMap
          (coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n (MvPolynomial.X (i, l)))) =
        if i = l then
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1
        else 0 :=
    diagonalTorusCoordinateMap_X i l
  rw [DiagonalizableGroup.mem_weightSpace, standardComodule_coact, standardCoact_apply_basisFun,
    map_sum, Finset.sum_eq_single l]
  · simp only [TensorProduct.map_tmul, LinearMap.id_apply, hX, ↓reduceIte]
  · intro i _ hil
    simp only [TensorProduct.map_tmul, hX, hil, ↓reduceIte, TensorProduct.tmul_zero]
  · simp

/-- The `i`-th standard basis vector has weight `w i` for the weight cocharacter with weights
`w`. -/
theorem single_mem_cocharacterWeightSpace_weightCocharacter (w : Fin n → ℤ) (i : Fin n) :
    (Pi.single i 1 : Fin n → k) ∈
      (weightCocharacter (R := k) w).cocharacterWeightSpace (Fin n → k) (w i) := by
  rw [BialgHom.mem_cocharacterWeightSpace, standardComodule_coact, standardCoact_apply_basisFun]
  simp [weightCocharacter_apply_X, TensorProduct.tmul_ite]

end TauCeti.GeneralLinear
