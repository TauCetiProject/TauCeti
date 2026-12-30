/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul

/-!
# Descending solutions of linear systems along a retraction of coefficients

Let `S` be an `R`-algebra with an `R`-linear map `ρ : S → R` sending `1` to `1`, for instance a
field extension. Applying `ρ` to the coefficients of polynomials is linear over `R[xᵢ : i ∈ σ]`, so
it takes a solution over `S[xᵢ : i ∈ σ]` of a linear system defined over `R[xᵢ : i ∈ σ]` to a
solution over `R[xᵢ : i ∈ σ]`. No new monomials occur, so bounds on the degrees are kept.

## Main results

* `MvPolynomial.exists_mulVec_eq_of_map_mulVec_eq`: the descent of solutions along `ρ`.
-/

public section

open Matrix

namespace MvPolynomial

/-- Let `ρ` be an `R`-linear map from an `R`-algebra `S` to `R` with `ρ 1 = 1`. A solution `y`
with coefficients in `S` of a linear system over `MvPolynomial σ R` gives a solution over
`MvPolynomial σ R` whose components involve only monomials of the components of `y`. -/
theorem exists_mulVec_eq_of_map_mulVec_eq {R S σ m n : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Fintype n] (ρ : S →ₗ[R] R) (hρ : ρ 1 = 1) {A : Matrix m n (MvPolynomial σ R)}
    {b : m → MvPolynomial σ R} {y : n → MvPolynomial σ S}
    (h : A.map (map (algebraMap R S)) *ᵥ y = fun i ↦ map (algebraMap R S) (b i)) :
    ∃ z : n → MvPolynomial σ R, A *ᵥ z = b ∧ ∀ j, (z j).support ⊆ (y j).support := by
  classical
  let z (j : n) : MvPolynomial σ R := AddMonoidAlgebra.map (ρ : S →+ R) (y j)
  have hz (j : n) (s : σ →₀ ℕ) : (z j).coeff s = ρ ((y j).coeff s) := by
    rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply, AddMonoidHom.coe_ofClass]
  refine ⟨z, funext fun i ↦ MvPolynomial.ext _ _ fun s ↦ ?_, fun j s hs ↦ ?_⟩
  · have hi := congrArg (fun p : MvPolynomial σ S ↦ ρ (p.coeff s)) (congrFun h i)
    simpa [mulVec, dotProduct, coeff_sum, coeff_mul, hz, coeff_map, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, hρ] using hi
  · rw [mem_support_iff, hz] at hs
    exact mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, map_zero])

end MvPolynomial
