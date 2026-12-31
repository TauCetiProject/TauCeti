/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card

/-!
# Counting Hermitian parameters

The equations `a ^ (q ^ 2) = a` and `b ^ q + b = a ^ (q + 1)` have at most `q ^ 3`
solutions over a domain. This counts the possible affine points in the orbit of infinity
and the parameters of Hermitian translations.
-/

public section

namespace TauCeti

section Parameters

open _root_.Polynomial

/-- Over a domain, the system `a ^ (q ^ 2) = a`, `b ^ q + b = a ^ (q + 1)` has at most `q ^ 3`
solutions: at most `q ^ 2` values of `a`, each with at most `q` values of `b`. Over an algebraic
closure of `𝔽_q` these are the `q ^ 3` affine `𝔽_{q ^ 2}`-rational points of the Hermitian
curve. -/
theorem encard_setOf_pow_eq_self_and_pow_add_self_eq_pow_le {R : Type*} [CommRing R] [IsDomain R]
    {q : ℕ} (hq : 1 < q) :
    {u : R × R | u.1 ^ q ^ 2 = u.1 ∧ u.2 ^ q + u.2 = u.1 ^ (q + 1)}.encard ≤ (q ^ 3 : ℕ) := by
  classical
  have hq2 : 1 < q ^ 2 := Nat.one_lt_pow two_ne_zero hq
  have hA : (X ^ q ^ 2 - X : R[X]).natDegree = q ^ 2 := natDegree_X_pow_sub_X hq2
  have hA0 : (X ^ q ^ 2 - X : R[X]) ≠ 0 := X_pow_sub_X_ne_zero hq2
  have hB (c : R) : (X ^ q + X - C c : R[X]).natDegree = q := by
    simpa [sub_eq_add_neg] using natDegree_X_pow_add_C_mul_X_add_C (1 : R) (-c) hq
  have hB0 (c : R) : (X ^ q + X - C c : R[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hB c]; omega)
  let A := (X ^ q ^ 2 - X : R[X]).roots.toFinset
  let B (a : R) := ((X ^ q + X - C (a ^ (q + 1)) : R[X]).roots.toFinset).image (Prod.mk a)
  calc {u : R × R | u.1 ^ q ^ 2 = u.1 ∧ u.2 ^ q + u.2 = u.1 ^ (q + 1)}.encard
      ≤ ((A.biUnion B : Finset (R × R)) : Set (R × R)).encard := by
        refine Set.encard_le_encard fun u ⟨ha, hb⟩ ↦ ?_
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, A, B,
          Multiset.mem_toFinset, mem_roots hA0, mem_roots (hB0 _), Finset.mem_image]
        exact ⟨u.1, by simp [ha], u.2, by simp [hb], rfl⟩
    _ ≤ (q ^ 3 : ℕ) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        calc (A.biUnion B).card ≤ A.card * q := Finset.card_biUnion_le_card_mul _ _ _ fun a _ ↦
              Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
                ((card_roots' _).trans (hB _).le))
          _ ≤ q ^ 2 * q := Nat.mul_le_mul_right _
              ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hA.le))
          _ = q ^ 3 := by ring

end Parameters

end TauCeti
