/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Differential
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential

/-!
# The weight shift for the standard representation of `GL_n`

This file checks `Derivation.differential_mem_weightSpace_mul` on the standard representation
`kⁿ` of `GL_n` with its diagonal torus. By the library results used here, the basis vector `e_l`
has the weight `e_l` (`TauCeti.GeneralLinear.single_mem_weightSpace_diagonalTorus`), and the
matrix unit `E_ij`, a vector of the adjoint weight space of `e_i - e_j`, acts by
`E_ij e_l = δ_jl e_i` (`TauCeti.GeneralLinear.differential_matrixUnitTangent_single`), so that it
moves the weight `e_j` to `e_j + (e_i - e_j) = e_i`.

For `GL₂`, the matrix unit `E₁₂` carries the weight space of `(0, 1)` into that of `(1, 0)`,
sends `e₂` to `e₁` and kills `e₁`; the diagonal matrix unit `E₁₁`, of trivial weight, preserves
every weight space.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [CommRing k]

attribute [local instance] standardComodule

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
