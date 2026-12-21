/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.Algebra.Ring.CayleyChart

/-!
# Homogeneous substitution and the Cayley transform

For `a` in an `R`-algebra `A` with `IsUnit (2 : A)` and `IsUnit (1 - a)`, the Cayley transform
`V = TauCeti.cayleyCoord 1 (-a)` satisfies `a = (V - 1) * Ring.inverse (1 + V)`. Clearing the
denominators, evaluating a polynomial `p` of degree at most `d` at `a` corresponds to evaluating
its homogeneous substitution `p.homogSubst d !![1, -1; 1, 1]` at `V`.

## Main statements

* `Polynomial.aeval_cayleyCoord_one_neg_homogSubst`:
  `aeval V (p.homogSubst d !![1, -1; 1, 1]) = (1 + V) ^ d * aeval a p`.
-/

public section

namespace Polynomial

open TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- For `a` in an `R`-algebra `A` with `IsUnit (2 : A)` and `IsUnit (1 - a)`, and `p : R[X]` with
`p.natDegree ≤ d`, evaluating `p.homogSubst d !![1, -1; 1, 1]` at the Cayley transform
`V = TauCeti.cayleyCoord 1 (-a)` gives `(1 + V) ^ d * aeval a p`. -/
theorem aeval_cayleyCoord_one_neg_homogSubst (h2 : IsUnit (2 : A)) {a : A} (ha : IsUnit (1 - a))
    {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) :
    aeval (TauCeti.cayleyCoord (1 : A) (-a)) (p.homogSubst d !![1, -1; 1, 1]) =
      (1 + TauCeti.cayleyCoord (1 : A) (-a)) ^ d * aeval a p := by
  -- Use the involution `cayleyCoord 1 V = -a`, i.e., `a = (V - 1) * Ring.inverse (1 + V)`.
  set V : A := cayleyCoord (1 : A) (-a)
  have hu1 : IsUnit ((1 : A) + (-a)) := by rwa [← sub_eq_add_neg]
  have hu : IsUnit ((1 : A) + V) :=
    isUnit_one_add_cayleyCoord_one h2 (-a)
  have haeq : a = (V - 1) * Ring.inverse (1 + V) := by
    have hinv := cayleyCoord_one_cayleyCoord_one h2 hu1
    have hneg : a = -TauCeti.cayleyCoord (1 : A) V := by rw [hinv, neg_neg]
    rw [hneg, cayleyCoord_def, ← neg_mul, neg_sub]
  have hcomm_V : Commute (1 + V) (V - 1) := by
    simp only [Commute, SemiconjBy, mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one]; abel
  have hcomm_inv : Commute (1 + V) (Ring.inverse (1 + V)) := by
    rw [Commute, SemiconjBy, Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu]
  have hcomm_inv_V : Commute (Ring.inverse (1 + V)) (V - 1) := by
    refine hu.mul_left_cancel (hu.mul_right_cancel ?_)
    simp only [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul, hcomm_V.eq]
  -- Induct on polynomials of degree `≤ d`.
  refine Polynomial.induction_with_natDegree_le
    (fun p => aeval (R := R) V (p.homogSubst d !![1, -1; 1, 1]) =
      ((1 : A) + V) ^ d * aeval (R := R) a p) d ?_ ?_ ?_ p hp
  · simp
  · intro k c _ hkd
    have hmon : (Polynomial.C c * Polynomial.X ^ k).homogSubst d !![1, -1; 1, 1] =
        Polynomial.C c * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (d - k) := by
      rw [Polynomial.homogSubst_eq_aeval, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.homogenize_monomial hkd, MvPolynomial.aeval_monomial]
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc, ← sub_eq_add_neg]
    rw [hmon]
    simp only [map_mul, map_pow, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
    rw [← mul_assoc ((1 + V) ^ d), (Algebra.commutes c ((1 + V) ^ d)).symm, mul_assoc, mul_assoc]
    congr 1
    rw [add_comm V 1, haeq, hcomm_inv_V.symm.mul_pow]
    have h1 : (1 + V) ^ k * (Ring.inverse (1 + V)) ^ k = 1 := by
      rw [← hcomm_inv.mul_pow, Ring.mul_inverse_cancel _ hu, one_pow]
    have hpow : (1 + V) ^ d = (1 + V) ^ (d - k) * (1 + V) ^ k := by
      rw [← pow_add, tsub_add_cancel_of_le hkd]
    calc (V - 1) ^ k * (1 + V) ^ (d - k)
        = (1 + V) ^ (d - k) * (V - 1) ^ k := ((hcomm_V.pow_left (d - k)).pow_right k).symm
      _ = (1 + V) ^ (d - k) * (((1 + V) ^ k * (Ring.inverse (1 + V)) ^ k) * (V - 1) ^ k) := by
            rw [h1, one_mul]
      _ = (1 + V) ^ d * ((V - 1) ^ k * (Ring.inverse (1 + V)) ^ k) := by
            rw [hpow, mul_assoc, mul_assoc, ((hcomm_inv_V.pow_left k).pow_right k).eq]
  · intro p₁ p₂ _ _ hp₁ hp₂
    simp only [Polynomial.add_homogSubst, map_add, mul_add] at hp₁ hp₂ ⊢
    rw [hp₁, hp₂]

end Polynomial
