/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.IntMatrixMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Invertible linear maps with triangular integer matrices

For integers `κ p q` indexed by a finite type, the `R`-linear map `Finsupp.intMatrixMap R κ` of
`α →₀ R` sends `single p a` to `q ↦ a * κ p q`, so it multiplies a row vector of coefficients by
the matrix `κ` on the right. This file shows that these maps compose as the matrices multiply, in
the same order, and deduces that the map of an integer matrix whose determinant is a unit is
bijective, over every ring `R`, commutative or not: the integer inverse matrix gives the inverse
map.

The matrices of interest are triangular for a function `g : α → β` into a linear order that may
take the same value at several indices: the entry `κ p q` vanishes when `p ≠ q` and
`g p ≤ g q`. Ranking the indices by decreasing value of `g`, and indices with the same value
arbitrarily, makes such a matrix block triangular for an injective ranking, so its determinant is
the product of its diagonal entries (`Matrix.BlockTriangular.det_eq_prod_diag`). When these are
units, the map is bijective (`Finsupp.bijective_intMatrixMap_of_forall_ne_of_le`). The maps
between Morse chain modules counting the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` for two
pseudo-gradients of the same function are of this kind, with `g` the function.

## Main results

* `Finsupp.intMatrixMap_comp_intMatrixMap`: the composite of the maps of `κ` and of `κ'` is the map
  of the product matrix.
* `Finsupp.intMatrixMap_ite_eq`: the map of the identity matrix is the identity.
* `Finsupp.bijective_intMatrixMap_of_isUnit_det`: the map of an integer matrix with unit
  determinant is bijective.
* `Finsupp.bijective_intMatrixMap_of_forall_ne_of_le`: the map of an integer matrix that is
  triangular for a function into a linear order, with unit diagonal entries, is bijective.
-/

public section

open Function

namespace Finsupp

variable {α β γ R : Type*} [Ring R]

/-- **Integer matrix maps compose as their matrices multiply.** Following the map of `κ` by the map
of `κ'` is the map of the product matrix `(p, r) ↦ ∑ q, κ p q * κ' q r`: a row vector of
coefficients is multiplied by `κ` and then by `κ'`. -/
theorem intMatrixMap_comp_intMatrixMap [Fintype β] [Finite γ] (κ : α → β → ℤ)
    (κ' : β → γ → ℤ) :
    intMatrixMap R κ' ∘ₗ intMatrixMap R κ = intMatrixMap R fun p r ↦ ∑ q, κ p q * κ' q r := by
  refine lhom_ext fun p a ↦ ext fun r ↦ ?_
  rw [LinearMap.comp_apply, intMatrixMap_apply, sum_fintype _ _ fun _ ↦ zero_mul _,
    intMatrixMap_single_apply]
  simp only [intMatrixMap_single_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]

/-- **The identity matrix gives the identity map.** -/
@[simp]
theorem intMatrixMap_ite_eq [Finite α] [DecidableEq α] :
    intMatrixMap R (fun p q : α ↦ if p = q then 1 else 0) = LinearMap.id := by
  refine lhom_ext fun p a ↦ ext fun q ↦ ?_
  rw [intMatrixMap_single_apply, LinearMap.id_apply, single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- **An integer matrix with unit determinant gives a bijective map**, with coefficients in any
ring: the map of the integer inverse matrix is its inverse. -/
theorem bijective_intMatrixMap_of_isUnit_det [Fintype α] [DecidableEq α] {κ : α → α → ℤ}
    (h : IsUnit (Matrix.of κ).det) : Bijective (intMatrixMap R κ) := by
  have hinv (A B : Matrix α α ℤ) (hAB : A * B = 1) :
      intMatrixMap R (Matrix.of.symm B) ∘ₗ intMatrixMap R (Matrix.of.symm A) = LinearMap.id := by
    rw [intMatrixMap_comp_intMatrixMap, ← intMatrixMap_ite_eq]
    -- The product matrix is `A * B = 1`, read entrywise.
    refine congrArg (intMatrixMap R) (funext₂ fun p r ↦ ?_)
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hAB p r
  refine bijective_iff_has_inverse.2 ⟨intMatrixMap R (Matrix.of.symm (Matrix.of κ)⁻¹),
    fun c ↦ ?_, fun c ↦ ?_⟩
  · exact LinearMap.congr_fun (hinv (Matrix.of κ) _ (Matrix.mul_nonsing_inv _ h)) c
  · exact LinearMap.congr_fun (hinv _ (Matrix.of κ) (Matrix.nonsing_inv_mul _ h)) c

/-- **A triangular integer matrix with unit diagonal gives a bijective map.** Let `g` be a function
on the finite type `α` with values in a linear order, and `κ` an integer matrix with `κ p q = 0`
whenever `p ≠ q` and `g p ≤ g q`, and with diagonal entries `±1`. Then the map of `κ` is bijective,
with coefficients in any ring. -/
theorem bijective_intMatrixMap_of_forall_ne_of_le [Finite α] {β : Type*} [LinearOrder β]
    (g : α → β) {κ : α → α → ℤ} (h : ∀ p q, p ≠ q → g p ≤ g q → κ p q = 0)
    (hdiag : ∀ p, IsUnit (κ p p)) : Bijective (intMatrixMap R κ) := by
  classical
  have := Fintype.ofFinite α
  -- Rank the indices by decreasing value of `g`, breaking ties by a numbering of `α`. The matrix
  -- is block triangular for this injective ranking, so its determinant is the product of its
  -- diagonal entries.
  let e := Fintype.equivFin α
  let rank : α → βᵒᵈ ×ₗ Fin (Fintype.card α) := fun p ↦ toLex (OrderDual.toDual (g p), e p)
  have hrank : Injective rank := fun p q hpq ↦ e.injective (congrArg (fun x ↦ (ofLex x).2) hpq)
  have htri : (Matrix.of κ).BlockTriangular rank := fun p q (hqp : rank q < rank p) ↦ by
    rcases Prod.Lex.toLex_lt_toLex.1 hqp with hlt | ⟨heq, hlt⟩
    · exact h p q (fun hpq ↦ (hpq ▸ hlt).false) (OrderDual.toDual_lt_toDual.1 hlt).le
    · exact h p q (fun hpq ↦ (hpq ▸ hlt).false) (OrderDual.toDual_inj.1 heq).ge
  refine bijective_intMatrixMap_of_isUnit_det ?_
  rw [htri.det_eq_prod_diag hrank, IsUnit.prod_univ_iff]
  exact hdiag

end Finsupp
