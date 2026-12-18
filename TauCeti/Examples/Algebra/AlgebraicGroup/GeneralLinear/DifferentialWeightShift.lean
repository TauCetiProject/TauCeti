/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential

/-!
# The weight shift for the standard representation of `GL_n`

This file checks `Derivation.differential_mem_weightSpace_mul` on the standard representation
`kⁿ` of `GL_n` with its diagonal torus. The basis vector `e_l` has the weight `e_l`
(`TauCeti.GeneralLinear.single_mem_weightSpace_diagonalTorus`), and the matrix unit `E_ij`, a
vector of the adjoint weight space of `e_i - e_j`, acts by `E_ij e_l = δ_jl e_i`
(`TauCeti.GeneralLinear.differential_matrixUnitTangent_single`), so that it moves the weight `e_j`
to `e_j + (e_i - e_j) = e_i`.

For `GL₂`, the matrix unit `E₁₂` carries the weight space of `(0, 1)` into that of `(1, 0)`,
sends `e₂` to `e₁` and kills `e₁`; the diagonal matrix unit `E₁₁`, of trivial weight, preserves
every weight space.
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

/-- The matrix unit `E_ij` acts on the standard basis by `E_ij e_l = δ_jl e_i`. -/
theorem differential_matrixUnitTangent_single (i j l : Fin n) :
    Comodule.differential (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k)
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k n) (B := k)
          (matrixUnitTangent i j)) (Pi.single l 1) =
      if j = l then Pi.single i 1 else 0 := by
  have hentry (a : Fin n) :
      Bialgebra.CounitAlgebra.algEquivSelf k (coordinateHopfAlgebra k n) k
          (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k n) (B := k)
            (matrixUnitTangent i j)
            (coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n (MvPolynomial.X (a, l))))) =
        Matrix.single i j (1 : k) a l := by
    rw [← cotangentDualMatrixEquiv_matrixUnitTangent, cotangentDualMatrixEquiv_apply,
      tangentMatrix_apply]
  rw [Comodule.differential_apply, standardComodule_coact, standardCoact_apply_basisFun,
    map_sum]
  simp only [LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
    AlgEquiv.toLinearMap_apply, hentry, Matrix.single_apply]
  split_ifs with hjl
  · subst hjl
    simp
  · simp [hjl]

/-- **`E₁₂` raises the weight `(0, 1)` to `(1, 0)`.** For the standard representation of `GL₂`
and its diagonal torus, every vector of weight `(0, 1)` is sent by the matrix unit `E₁₂` to a
vector of weight `(1, 0)`. -/
theorem differential_matrixUnitTangent_zero_one_mem_weightSpace {v : Fin 2 → k}
    (hv : v ∈ DiagonalizableGroup.weightSpace (Fin 2 → k)
      (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom
      (Multiplicative.ofAdd (Finsupp.single (ULift.up 1) 1))) :
    Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
          (matrixUnitTangent 0 1)) v ∈
      DiagonalizableGroup.weightSpace (Fin 2 → k)
        (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom
        (Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1)) := by
  have h := Derivation.differential_mem_weightSpace_mul
    (matrixUnitTangent_mem_adjointWeightSpace (k := k) 0 1) hv
  have hw : Multiplicative.ofAdd (Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℤ)) *
      matrixUnitWeight 0 1 = Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1) := by
    apply Multiplicative.toAdd.injective
    ext ⟨a⟩
    fin_cases a <;> simp
  rwa [hw] at h

/-- `E₁₂` sends the basis vector `e₂` of weight `(0, 1)` to the basis vector `e₁`. -/
example : Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
    (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
      (matrixUnitTangent 0 1)) (Pi.single 1 1) = Pi.single 0 1 := by
  rw [differential_matrixUnitTangent_single]
  simp

/-- `E₁₂` kills the basis vector `e₁` of weight `(1, 0)`. -/
example : Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
    (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
      (matrixUnitTangent 0 1)) (Pi.single 0 1) = 0 := by
  rw [differential_matrixUnitTangent_single]
  simp

/-- The diagonal matrix unit `E₁₁`, of trivial adjoint weight, preserves every weight space of the
standard representation of `GL₂`. -/
example {μ : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)} {v : Fin 2 → k}
    (hv : v ∈ DiagonalizableGroup.weightSpace (Fin 2 → k)
      (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom μ) :
    Comodule.differential (R := k) (H := coordinateHopfAlgebra k 2) (M := Fin 2 → k)
        (Derivation.cotangentLinearEquiv (R := k) (A := coordinateHopfAlgebra k 2) (B := k)
          (matrixUnitTangent 0 0)) v ∈
      DiagonalizableGroup.weightSpace (Fin 2 → k)
        (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom μ :=
  Derivation.differential_mem_weightSpace_of_mem_adjointWeightSpace_one
    (matrixUnitTangent_mem_trivialAdjointWeightSpace 0) hv

end TauCeti.GeneralLinear
