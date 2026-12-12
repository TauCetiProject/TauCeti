/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Products of a matrix with a vector of natural numbers

For a matrix `A` with columns `A_j = fun i => A i j` and a finitely supported vector
`u : ι →₀ ℕ`, the product `A *ᵥ u` is the combination `∑ j, u j • A_j` of the columns of `A`.
This identifies the value `Finsupp.linearCombination ℕ (fun j i => A i j) u` of an exponent,
as it occurs in toric ideals, with the product `A *ᵥ u`. For `Fintype.linearCombination` over an
algebra, the analogous statement is `Matrix.linearCombination_col_eq_mulVec`.

## Main statements

* `Matrix.mulVec_natCast_eq_linearCombination`: `A *ᵥ u = ∑ j, u j • A_j`.
* `Matrix.linearCombination_toNat_eq_iff_mulVec_eq_zero`: for an integer vector `m` with positive
  part `m⁺` and negative part `m⁻`, the columns of `A` have the same `ℕ`-combination with `m⁺`
  and with `m⁻` exactly when `A *ᵥ m = 0`.
-/

public section

namespace Matrix

variable {κ ι R : Type*} [Fintype ι] [NonAssocSemiring R]

/-- For a vector `u : ι →₀ ℕ`, the product of `A` with `u` is the combination
`∑ j, u j • A_j` of the columns `A_j = fun i => A i j` of `A`. -/
theorem mulVec_natCast_eq_linearCombination (A : Matrix κ ι R) (u : ι →₀ ℕ) :
    A *ᵥ (fun j => (u j : R)) = Finsupp.linearCombination ℕ (fun j i => A i j) u := by
  rw [Matrix.mulVec_eq_sum, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun j _ => funext fun i => ?_
    rw [Pi.smul_apply, Pi.smul_apply, op_smul_eq_mul, transpose_apply, nsmul_eq_mul,
      Nat.cast_comm]
  · simp

/-- For an integer vector `m` with positive part `m⁺ j = (m j).toNat` and negative part
`m⁻ j = (-m j).toNat`, the columns of `A` have the same `ℕ`-combination with `m⁺` and with `m⁻`
exactly when `A *ᵥ m = 0`. -/
theorem linearCombination_toNat_eq_iff_mulVec_eq_zero {A : Matrix κ ι ℤ} {m : ι → ℤ} :
    Finsupp.linearCombination ℕ (fun j i => A i j)
        (Finsupp.equivFunOnFinite.symm fun j => (m j).toNat) =
      Finsupp.linearCombination ℕ (fun j i => A i j)
        (Finsupp.equivFunOnFinite.symm fun j => (-m j).toNat) ↔ A *ᵥ m = 0 := by
  rw [← mulVec_natCast_eq_linearCombination, ← mulVec_natCast_eq_linearCombination, ← sub_eq_zero,
    ← mulVec_sub]
  refine Iff.of_eq (congrArg (fun v => A *ᵥ v = 0) (funext fun j => ?_))
  simpa only [Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm] using Int.toNat_sub_toNat_neg (m j)

end Matrix
