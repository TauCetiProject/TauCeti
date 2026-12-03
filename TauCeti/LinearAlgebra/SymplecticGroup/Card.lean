/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Card

/-!
# The order of the finite symplectic group

For a finite field `K` with `q` elements and a finite type `l` with `n` elements, the symplectic
group `Sp_{2n}(K) = Matrix.symplecticGroup l K` has order

```text
|Sp_{2n}(𝔽_q)| = q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1)      (`Matrix.card_symplecticGroup`).
```

A matrix `M` is symplectic, `M J Mᵀ = J`, exactly when its rows `M a` have Gram matrix `J` for the
standard alternating form `(v, w) ↦ v ⬝ᵥ J *ᵥ w` on `K ^ (l ⊕ l)`
(`Matrix.mem_symplecticGroup_iff_forall_toBilin'_J`): the `(a, b)` entry of `M J Mᵀ` is the pairing
of the rows `M a` and `M b`. So the symplectic matrices are the symplectic families of the
standard form indexed by `l`, which `LinearMap.BilinForm.IsAlt.card_symplecticFamily` counts as
`∏_{i < n} (q ^ (2 n - 2 i) - 1) q ^ (2 n - 2 i - 1)`. Reversing the order of the factors and
collecting the powers of `q`, whose exponents `1, 3, …, 2 n - 1` sum to `n ^ 2`, gives the formula.

## Main results

* `Matrix.isAlt_toBilin'_J` and `Matrix.nondegenerate_toBilin'_J`: the standard form
  `(v, w) ↦ v ⬝ᵥ J *ᵥ w` is alternating and nondegenerate.
* `Matrix.mem_symplecticGroup_iff_forall_toBilin'_J`: a matrix is symplectic exactly when its rows
  have Gram matrix `J`.
* `Matrix.card_symplecticGroup`: the order of the symplectic group over a finite field.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, §6.
* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 8.
-/

public section

open Module

namespace Matrix

section CommRing

variable (l : Type*) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R]

/-- The standard symplectic form `(v, w) ↦ v ⬝ᵥ J *ᵥ w` on `R ^ (l ⊕ l)` is alternating. -/
theorem isAlt_toBilin'_J : (toBilin' (J l R)).IsAlt := by
  intro v
  simp [toBilin'_apply', J, fromBlocks_mulVec, dotProduct, mul_comm, neg_mulVec]

/-- The standard symplectic form `(v, w) ↦ v ⬝ᵥ J *ᵥ w` on `R ^ (l ⊕ l)` is nondegenerate. -/
theorem nondegenerate_toBilin'_J : (toBilin' (J l R)).Nondegenerate := by
  rw [nondegenerate_toBilin'_iff]
  exact Nondegenerate.of_det_mem_nonZeroDivisors (isUnit_det_J l R).mem_nonZeroDivisors

variable {l R}

/-- **A matrix is symplectic exactly when its rows have Gram matrix `J`** for the standard
symplectic form: the `(a, b)` entry of `M J Mᵀ` is the pairing of the rows `M a` and `M b`. -/
theorem mem_symplecticGroup_iff_forall_toBilin'_J {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    M ∈ symplecticGroup l R ↔ ∀ a b, toBilin' (J l R) (M a) (M b) = J l R a b := by
  have h (a b : l ⊕ l) : (M * J l R * Mᵀ) a b = toBilin' (J l R) (M a) (M b) := by
    rw [toBilin'_apply', mul_mul_apply, transpose_transpose]
  rw [SymplecticGroup.mem_iff, ← Matrix.ext_iff]
  simp only [h]

end CommRing

/-- The exponents `2 i + 1` for `i < n` sum to `n ^ 2`. -/
private theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The count of symplectic families of length `n` in dimension `2 n`, with the factors in
reverse order and the powers of `q` collected. -/
private theorem prod_range_sub_eq (q n : ℕ) :
    ∏ i ∈ Finset.range n, (q ^ (2 * n - 2 * i) - 1) * q ^ (2 * n - 2 * i - 1) =
      q ^ (n ^ 2) * ∏ i ∈ Finset.range n, (q ^ (2 * (i + 1)) - 1) := by
  rw [← Finset.prod_range_reflect, ← sum_range_two_mul_add_one, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi : i < n := Finset.mem_range.mp hi
  rw [show 2 * n - 2 * (n - 1 - i) = 2 * (i + 1) by omega,
    show 2 * (i + 1) - 1 = 2 * i + 1 by omega, mul_comm]

variable (l : Type*) [Fintype l] [DecidableEq l] (K : Type*) [Field K] [Finite K]

/-- **The order of the finite symplectic group**: for a finite field `K` with `q` elements and
`n = card l`, `|Sp_{2n}(K)| = q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1)`. -/
theorem card_symplecticGroup :
    Nat.card (symplecticGroup l K) =
      Nat.card K ^ (Fintype.card l ^ 2) *
        ∏ i ∈ Finset.range (Fintype.card l), (Nat.card K ^ (2 * (i + 1)) - 1) := by
  have e : symplecticGroup l K ≃
      {v : l ⊕ l → l ⊕ l → K // ∀ a b, toBilin' (J l K) (v a) (v b) = J l K a b} :=
    Equiv.subtypeEquiv of.symm fun _ => mem_symplecticGroup_iff_forall_toBilin'_J
  rw [Nat.card_congr e, (isAlt_toBilin'_J l K).card_symplecticFamily (nondegenerate_toBilin'_J l K),
    finrank_fintype_fun_eq_card, Fintype.card_sum, Nat.card_eq_fintype_card, ← two_mul,
    prod_range_sub_eq]

end Matrix
