/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.IntMatrixMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Finsupp.Unitriangular

/-!
# Invertible linear maps with triangular integer matrices

For integers `κ p q` indexed by a finite type, the `R`-linear map `Finsupp.intMatrixMap R κ` of
`α →₀ R` sends `single p a` to `q ↦ a * κ p q`, so it multiplies a row vector of coefficients by
the matrix `κ` on the right. These maps compose as the matrices multiply
(`Finsupp.intMatrixMap_comp_intMatrixMap`), so the map of an integer matrix whose determinant is a
unit is bijective, over every ring `R`, commutative or not: the integer inverse matrix gives the
inverse map.

The matrices of interest are triangular for a function `g : α → β` into a linear order that may
take the same value at several indices: the entry `κ p q` vanishes when `p ≠ q` and
`g p ≤ g q`. Such a map lowers the ranking `g`, so when the diagonal entries are units it is
bijective (`Finsupp.bijective_intMatrixMap_of_forall_ne_of_le`), as a special case of
`Finsupp.bijective_of_isUnit_of_apply_lt`. The maps between Morse chain modules counting the
points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` for two pseudo-gradients of the same function are of this
kind, with `g` the function.

## Main results

* `Finsupp.bijective_intMatrixMap_of_isUnit_det`: the map of an integer matrix with unit
  determinant is bijective.
* `Finsupp.bijective_intMatrixMap_of_forall_ne_of_le`: the map of an integer matrix that is
  triangular for a function into a linear order, with unit diagonal entries, is bijective.
-/

public section

open Function

namespace Finsupp

variable {α R : Type*} [Ring R]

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
    (hdiag : ∀ p, IsUnit (κ p p)) : Bijective (intMatrixMap R κ) :=
  bijective_of_isUnit_of_apply_lt g (Equiv.refl α)
    (fun p ↦ by simpa using (hdiag p).map (Int.castRingHom R))
    fun p q hpq hκ ↦ not_le.1 fun hle ↦ hκ (by simp [h p q hpq hle])

end Finsupp
