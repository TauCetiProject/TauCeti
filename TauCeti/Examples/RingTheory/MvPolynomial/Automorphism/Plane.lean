/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Automorphism.Amalgam

/-!
# Affine and triangular automorphisms of the plane: small cases

Neither of the affine and triangular subgroups of the automorphism group of `R[x, y]` contains the
other: the exchange of `x` and `y` is affine and not triangular, and `x ↦ x`, `y ↦ y + x²` is
triangular and not affine. The images of `x` and `y` under the product of these two automorphisms
fix the convention for the product: `(α * β) f = α (β f)`. The `n`-th power of this product
has degree `2 ^ n`.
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

@[simp]
theorem totalDegree_quadraticShear [Nontrivial R] : (quadraticShear R).totalDegree = 2 := by
  simp [quadraticShear]

/-- The word of length `2 n` in which `x ↦ x`, `y ↦ y + x²` and the exchange alternate has degree
`2 ^ n`: each occurrence of the first letter doubles the degree. In particular the product of the
two letters has infinite order, although the exchange has order two. -/
theorem totalDegree_quadraticShear_mul_swapAut_pow [IsDomain R] (n : ℕ) :
    ((quadraticShear R * swapAut R) ^ n).totalDegree = 2 ^ n := by
  have hJ : quadraticShear R ∈ triangularSubgroup (Fin 2) R := shearAutHom_mem_triangularSubgroup _
  have hA : quadraticShear R ∉ affineSubgroup (Fin 2) R := by
    rw [← AlgEquiv.totalDegree_le_one_iff, totalDegree_quadraticShear]
    decide
  have hS := swapAut_mem_affineSubgroup (R := R)
  have hS' : (swapAut R).totalDegree = 1 := AlgEquiv.totalDegree_eq_one_iff.2 hS
  let l := (List.replicate n [quadraticShear R, swapAut R]).flatten
  have hc : l.IsChain fun α β ↦
      α ∈ affineSubgroup (Fin 2) R ↔ β ∉ affineSubgroup (Fin 2) R := by
    rw [List.isChain_flatten (by simp)]
    refine ⟨fun w hw ↦ ?_, List.isChain_replicate_of_rel n ?_⟩
    · rw [List.eq_of_mem_replicate hw, List.isChain_pair]
      exact iff_of_false hA (not_not.2 hS)
    · rintro _ ⟨⟩ _ ⟨⟩
      exact iff_of_true hS hA
  have hl : ∀ α ∈ l, α ∈ affineSubgroup (Fin 2) R ↔ α ∉ triangularSubgroup (Fin 2) R := by
    intro α hα
    obtain ⟨w, hw, hαw⟩ := List.mem_flatten.1 hα
    rw [List.eq_of_mem_replicate hw, List.mem_pair] at hαw
    obtain rfl | rfl := hαw
    · exact iff_of_false hA (not_not.2 hJ)
    · exact iff_of_true hS swapAut_notMem_triangularSubgroup
  have hprod : l.prod = (quadraticShear R * swapAut R) ^ n := by
    rw [List.prod_flatten, List.map_replicate, List.prod_replicate, List.prod_pair]
  have hdeg : (l.map AlgEquiv.totalDegree).prod = 2 ^ n := by
    rw [List.map_flatten, List.map_replicate, List.prod_flatten, List.map_replicate,
      List.prod_replicate, List.map_cons, List.map_singleton, List.prod_pair,
      totalDegree_quadraticShear, hS', mul_one]
  rw [← hprod, AlgEquiv.totalDegree_list_prod_of_isChain hl hc, hdeg]

/-- With two triangular letters, the word sends `x` to `x + (y + x²)²` and `y` to `y + x²`, and has
degree four. -/
example [IsDomain R] :
    ((quadraticShear R * swapAut R) ^ 2) (X 0) = X 0 + (X 1 + X 0 ^ 2) ^ 2 ∧
      ((quadraticShear R * swapAut R) ^ 2) (X 1) = X 1 + X 0 ^ 2 ∧
      ((quadraticShear R * swapAut R) ^ 2).totalDegree = 4 :=
  ⟨by simp [pow_two], by simp [pow_two], totalDegree_quadraticShear_mul_swapAut_pow R 2⟩

end TauCeti.Examples.PlaneAutomorphism
