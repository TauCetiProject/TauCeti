/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Constructions
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Generation by unitary comodule coefficients

The diagonal tensor coaction multiplies coefficients. The coefficient matrix in the product
basis is unitary by `Module.Basis.coefficientMatrix_tensorProduct` and
`Matrix.kronecker_mem_unitary`. The dual comodule gives an inverse for the entrywise star
of a unitary coefficient matrix.
-/

public section

open TauCeti TauCeti.Comodule Module

namespace Module.Basis

variable {R A M ι : Type*} [CommSemiring R] [Semiring A] [StarRing A]
  [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- The entrywise star of a unitary coefficient matrix is invertible. Its inverse is the
antipode matrix of the dual comodule. -/
theorem isUnit_map_star_coefficientMatrix [HopfAlgebra R A] [Comodule R A M]
    (b : Basis ι R M) (hb : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    IsUnit ((coefficientMatrix (C := A) b).map star) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  let _ := Comodule.dual (R := R) (H := A) (M := M)
  rw [← coefficientMatrix_dualBasis_of_mem_unitary b hb]
  exact ⟨⟨_, _, coefficientMatrix_mul_map_antipode _, map_antipode_mul_coefficientMatrix _⟩, rfl⟩

end Module.Basis

namespace TauCeti

variable {A : Type*} [Semiring A] [StarRing A] [Bialgebra ℂ A]

/-- Products of finite unitary coefficients are finite unitary coefficients. -/
theorem mul_mem_unitaryCoefficientSet {x y : A}
    (hx : x ∈ unitaryCoefficientSet A) (hy : y ∈ unitaryCoefficientSet A) :
    x * y ∈ unitaryCoefficientSet A := by
  obtain ⟨n, ρ, hu, i, j, rfl⟩ := mem_unitaryCoefficientSet_iff.mp hx
  obtain ⟨m, σ, hv, k, l, rfl⟩ := mem_unitaryCoefficientSet_iff.mp hy
  let _ := ρ
  let _ := σ
  let _ := Comodule.tensor ℂ A (Fin n → ℂ) (Fin m → ℂ)
  let b := Pi.basisFun ℂ (Fin n)
  let c := Pi.basisFun ℂ (Fin m)
  have h : coefficientMatrix (C := A) (b.tensorProduct c) ∈ unitary _ := by
    rw [b.coefficientMatrix_tensorProduct c]
    exact Matrix.kronecker_mem_unitary hu hv
  simpa only [b.coefficientMatrix_tensorProduct c, Matrix.kroneckerMap_apply] using
    (b.tensorProduct c).coefficientMatrix_mem_unitaryCoefficientSet h (i, k) (j, l)

/-- Algebra generators that are finite unitary coefficients imply linear spanning by all
finite unitary coefficients. -/
theorem span_unitaryCoefficientSet_eq_top_of_adjoin_eq_top {s : Set A}
    (hs : s ⊆ unitaryCoefficientSet A) (hgen : Algebra.adjoin ℂ s = ⊤) :
    Submodule.span ℂ (unitaryCoefficientSet A) = ⊤ := by
  let g : GroupLike ℂ A := 1
  let _ := Comodule.groupLike (R := ℂ) (C := A) (M := Fin 1 → ℂ) g
  let b := Pi.basisFun ℂ (Fin 1)
  have hb : coefficientMatrix (C := A) b = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [b, coefficientMatrix_apply, matrixCoefficient_groupLike, g, Basis.coord_apply]
  have hu : coefficientMatrix (C := A) b ∈ unitary (Matrix (Fin 1) (Fin 1) A) := by
    rw [hb]
    exact one_mem _
  have hone : (1 : A) ∈ unitaryCoefficientSet A := by
    have h := b.coefficientMatrix_mem_unitaryCoefficientSet hu 0 0
    simpa only [hb, Matrix.one_apply_eq] using h
  let S : Submonoid A :=
    { carrier := unitaryCoefficientSet A
      one_mem' := hone
      mul_mem' := mul_mem_unitaryCoefficientSet }
  have hle : Submonoid.closure s ≤ S := Submonoid.closure_le.mpr hs
  apply top_unique
  rw [← Algebra.top_toSubmodule, ← hgen, Algebra.adjoin_eq_span]
  exact Submodule.span_mono hle

end TauCeti
