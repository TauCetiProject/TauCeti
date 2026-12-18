/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Support

/-!
# Unique-product coefficient extraction and `NoZeroDivisors` for skew monoid algebras

If a product exponent `a * b` in `SkewMonoidAlgebra R G` can be reached in at most one way from
the supports of `P` and `Q`, then `(P * Q).coeff (a * b) = P.coeff a * a • Q.coeff b`
(`SkewMonoidAlgebra.coeff_mul_mul_of_uniqueMul`). Consequently, a skew monoid algebra over a
multiplication with `UniqueProds`, coefficients without zero divisors, and a left-cancellative
zero-preserving action has no zero divisors (`SkewMonoidAlgebra.instNoZeroDivisors`).

## References

* D. Testa, `Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`
  (`MonoidAlgebra.coeff_mul_mul_of_uniqueMul` and its companion `NoZeroDivisors` instance),
  adapted here to the twisted multiplication of `SkewMonoidAlgebra`.
-/

public section

namespace SkewMonoidAlgebra

/-- The coefficient of a monomial in a product `P * Q` that can be reached in at most one way
as a product of monomials in the supports of `P` and `Q` is `P.coeff a * a • Q.coeff b`. -/
theorem coeff_mul_mul_of_uniqueMul {G R : Type*} [Mul G] [Semiring R] [SMulZeroClass G R]
    {P Q : SkewMonoidAlgebra R G} {a b : G}
    (h : UniqueMul P.support Q.support a b) :
    (P * Q).coeff (a * b) = P.coeff a * a • Q.coeff b := by
  classical
  simp_rw [coeff_mul, Finsupp.sum, ← Finset.sum_product']
  refine (Finset.sum_eq_single (a, b) ?_ ?_).trans (ite_eq_left rfl) <;>
    simp_rw [Finset.mem_product]
  · refine fun ab hab hne ↦ ite_eq_right fun he ↦ hne <| Prod.ext ?_ ?_
    exacts [(h (support_coeff P ▸ hab.1) (support_coeff Q ▸ hab.2) he).1,
      (h (support_coeff P ▸ hab.1) (support_coeff Q ▸ hab.2) he).2]
  · refine fun hnotMem ↦ ite_eq_right_iff.mpr fun _ ↦ ?_
    rcases not_and_or.mp hnotMem with ha | hb
    · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    · rw [Finsupp.notMem_support_iff.mp hb, smul_zero, mul_zero]

/-- A skew monoid algebra over a multiplication with unique products, coefficients without
zero divisors, and a left-cancellative zero-preserving action has no zero divisors. -/
instance instNoZeroDivisors {G R : Type*} [Mul G] [Semiring R] [NoZeroDivisors R]
    [SMulZeroClass G R] [IsLeftCancelSMul G R] [UniqueProds G] :
    NoZeroDivisors (SkewMonoidAlgebra R G) where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} hPQ := by
    by_contra! h
    obtain ⟨a, ha, b, hb, huniq⟩ := UniqueProds.uniqueMul_of_nonempty
      (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp h.1))
      (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp h.2))
    have hcoeff := coeff_mul_mul_of_uniqueMul huniq
    rw [hPQ, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact mul_ne_zero (mem_support_iff.mp ha)
      (fun h0 ↦ mem_support_iff.mp hb
        (IsLeftCancelSMul.left_cancel a _ _ (h0.trans (smul_zero a).symm)))
      hcoeff.symm

end SkewMonoidAlgebra
