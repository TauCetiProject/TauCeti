/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Constructions

/-!
# Generation by unitary comodule coefficients

The set of finite unitary comodule coefficients contains `1` and is closed under
multiplication. If these coefficients generate the algebra, then they also span it
over `ℂ`. For a complex Hopf star algebra, this gives the spanning hypothesis of
`TauCeti.compactType_iff` for the existence of an algebraic Haar functional.
-/

public section

open TauCeti TauCeti.Comodule Module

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

/-- The identity is a coefficient of the one-dimensional trivial unitary comodule. -/
@[simp]
theorem one_mem_unitaryCoefficientSet : (1 : A) ∈ unitaryCoefficientSet A := by
  let _ := Comodule.trivial (R := ℂ) (C := A) (M := Fin 1 → ℂ)
  let b := Pi.basisFun ℂ (Fin 1)
  have hb : coefficientMatrix (C := A) b = 1 := b.coefficientMatrix_trivial (C := A)
  have hu : coefficientMatrix (C := A) b ∈ unitary (Matrix (Fin 1) (Fin 1) A) :=
    hb.symm ▸ one_mem _
  simpa only [hb, Matrix.one_apply_eq] using
    b.coefficientMatrix_mem_unitaryCoefficientSet hu 0 0

/-- Algebra generators that are finite unitary coefficients imply linear spanning by all
finite unitary coefficients. -/
theorem span_unitaryCoefficientSet_eq_top_of_adjoin_eq_top {s : Set A}
    (hs : s ⊆ unitaryCoefficientSet A) (hgen : Algebra.adjoin ℂ s = ⊤) :
    Submodule.span ℂ (unitaryCoefficientSet A) = ⊤ := by
  let S : Submonoid A :=
    { carrier := unitaryCoefficientSet A
      one_mem' := one_mem_unitaryCoefficientSet
      mul_mem' := mul_mem_unitaryCoefficientSet }
  have hle : Submonoid.closure s ≤ S := Submonoid.closure_le.mpr hs
  apply top_unique
  rw [← Algebra.top_toSubmodule, ← hgen, Algebra.adjoin_eq_span]
  exact Submodule.span_mono hle

end TauCeti
