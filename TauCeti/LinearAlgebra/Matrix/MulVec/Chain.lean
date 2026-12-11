/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Mapping a chain of matrix–vector products

Using `Matrix.mulVecNatLin` as the step map in `LinearMap.compUpTo` gives a chain of
rectangular matrix–vector products even over non-unital coefficients. Applying a coefficient
homomorphism commutes with the chain; in particular this lets bounds be proved over the target
ring when the source has no norm.
-/

public section

open scoped Matrix

/-- Multiplication by a fixed matrix, as an `ℕ`-linear map. Unlike `Matrix.mulVecLin`, this
works over a non-unital, non-associative semiring. -/
def Matrix.mulVecNatLin {R m k : Type*} [NonUnitalNonAssocSemiring R] [Fintype k]
    (A : Matrix m k R) : (k → R) →ₗ[ℕ] (m → R) :=
  ({ toFun := A.mulVec
     map_zero' := A.mulVec_zero
     map_add' := A.mulVec_add } : (k → R) →+ (m → R)).toNatLinearMap

/-- The underlying function of `Matrix.mulVecNatLin` is matrix–vector multiplication. -/
@[simp] theorem Matrix.coe_mulVecNatLin {R m k : Type*} [NonUnitalNonAssocSemiring R] [Fintype k]
    (A : Matrix m k R) : ⇑A.mulVecNatLin = A.mulVec := (rfl)

/-- The `ℕ`-linear map of a matrix acts by matrix–vector multiplication. -/
theorem Matrix.mulVecNatLin_apply {R m k : Type*} [NonUnitalNonAssocSemiring R] [Fintype k]
    (A : Matrix m k R) (v : k → R) : A.mulVecNatLin v = A *ᵥ v :=
  congrFun A.coe_mulVecNatLin v

/-- Over a commutative semiring, restricting the scalars of `Matrix.mulVecLin` to `ℕ` gives
`Matrix.mulVecNatLin`. -/
@[simp] theorem Matrix.restrictScalars_mulVecLin {R m k : Type*} [CommSemiring R] [Fintype k]
    (A : Matrix m k R) : A.mulVecLin.restrictScalars ℕ = A.mulVecNatLin :=
  LinearMap.ext fun v ↦ by
    rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVecNatLin_apply]

/-- Applying a non-unital ring homomorphism entrywise commutes with a chain of matrix–vector
products. -/
theorem NonUnitalRingHom.map_compUpTo_mulVecNatLin {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] {I : ℕ → Type*} [∀ j, Fintype (I j)]
    (f : R →ₙ+* S) (A : ∀ j, Matrix (I (j + 1)) (I j) R) (n : ℕ) (v : I 0 → R) :
    f ∘ LinearMap.compUpTo (fun j ↦ (A j).mulVecNatLin) n v =
      LinearMap.compUpTo (fun j ↦ ((A j).map f).mulVecNatLin) n (f ∘ v) := by
  induction n with
  | zero => simp only [LinearMap.compUpTo_zero_apply]
  | succ n ih =>
    simp only [LinearMap.compUpTo_succ_apply, Matrix.mulVecNatLin_apply, ← ih]
    funext i
    simp only [Function.comp_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul]
