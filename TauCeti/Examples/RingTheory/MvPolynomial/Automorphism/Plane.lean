/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Automorphism.Plane

/-!
# Affine and triangular automorphisms of the plane: small cases

Neither of the affine and triangular subgroups of the automorphism group of `R[x, y]` contains the
other: the exchange of `x` and `y` is affine and not triangular, and `x ↦ x`, `y ↦ y + x²` is
triangular and not affine. The images of `x` and `y` under the product of these two automorphisms
fix the convention for the product: `(α * β) f = α (β f)`.
-/

public section

open MvPolynomial

namespace TauCeti.Examples.PlaneAutomorphism

variable (R : Type*) [CommRing R]

/-- The exchange of `x` and `y` is affine and not triangular. -/
example [Nontrivial R] :
    swapAut R ∈ affineSubgroup (Fin 2) R ∧ swapAut R ∉ triangularSubgroup (Fin 2) R :=
  ⟨swapAut_mem_affineSubgroup, swapAut_notMem_triangularSubgroup⟩

/-- The automorphism `x ↦ x`, `y ↦ y + x²`. -/
noncomputable def quadraticShear : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  shearAutHom (.ofAdd (Polynomial.X ^ 2))

@[simp]
theorem quadraticShear_apply_X_zero : quadraticShear R (X 0) = X 0 :=
  shearAutHom_apply_X_zero _

@[simp]
theorem quadraticShear_apply_X_one : quadraticShear R (X 1) = X 1 + X 0 ^ 2 := by
  simp [quadraticShear]

/-- The automorphism `x ↦ x`, `y ↦ y + x²` is triangular and not affine. -/
example [Nontrivial R] : quadraticShear R ∈ triangularSubgroup (Fin 2) R ∧
    quadraticShear R ∉ affineSubgroup (Fin 2) R := by
  have hJ : quadraticShear R ∈ triangularSubgroup (Fin 2) R :=
    shearAutHom_mem_triangularSubgroup _
  have hdeg := Polynomial.totalDegree_C_mul_X_add_toMvPolynomial (R := R)
    (Fin.zero_ne_one (n := 0)).symm one_ne_zero (Polynomial.X ^ 2)
  refine ⟨hJ, fun h ↦ ?_⟩
  rw [mem_affineSubgroup_fin_two_iff_of_mem_triangularSubgroup hJ, quadraticShear_apply_X_one] at h
  simp [h] at hdeg

/-- The product of `x ↦ x`, `y ↦ y + x²` with the exchange sends `x` to `y + x²` and `y` to `x`. -/
example : (quadraticShear R * swapAut R) (X 0) = X 1 + X 0 ^ 2 ∧
    (quadraticShear R * swapAut R) (X 1) = X 0 := by
  simp

end TauCeti.Examples.PlaneAutomorphism
