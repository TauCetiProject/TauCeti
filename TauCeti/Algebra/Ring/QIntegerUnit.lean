/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.Algebra.Ring.QInteger

import Mathlib.Data.Int.GCD
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Invertibility of q-integers

For coprime indices `k` and `p`, the q-integer `[k]_q` is invertible modulo `[p]_q`.
The conclusion lifts whenever `[p]_q` lies in the Jacobson radical, in particular
in the adically complete setting of Bhatt and Scholze, Lemma 12.6.
-/

public section

namespace TauCeti.QCrys

/-- If `[p]_q` lies in the Jacobson radical then `[k]_q` is a unit for `k` coprime to `p`.
Indeed, if `k m = p n + 1` then `[m]_(q^k)` is an inverse modulo `[p]_q`. -/
theorem isUnit_qInteger_of_mem_jacobson {A : Type*} [Ring A] {q : A} {p k : ℕ}
    (hj : qInteger q p ∈ Ring.jacobson A) (hk : k.Coprime p) : IsUnit (qInteger q k) := by
  match p with
  | 0 =>
    have hk' : k = 1 := by simpa using hk
    simp [qInteger_eq_sum, hk']
  | 1 =>
    have h := Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj (qInteger q k - 1)
    simpa [qInteger_eq_sum] using h
  | p + 2 =>
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk (by omega)
    have he := Nat.div_add_mod (k * m) (p + 2)
    rw [hm] at he
    have hc (n : ℕ) : Commute q (qInteger q n) := by
      rw [qInteger_eq_sum]
      exact Commute.sum_right _ _ _ fun i _ ↦ Commute.self_pow q i
    have hc' : Commute (qInteger q k) (qInteger (q ^ k) m) := by
      rw [qInteger_eq_sum (q ^ k)]
      exact Commute.sum_right _ _ _ fun i _ ↦ ((hc k).symm.pow_right k).pow_right i
    refine (hc'.isUnit_mul_iff.mp ?_).1
    rw [qInteger_eq_sum, qInteger_eq_sum, ← geom_sum_range_mul, ← he, geom_sum_succ,
      geom_sum_range_mul, ← mul_assoc, ← qInteger_eq_sum, (hc _).eq, mul_assoc, add_comm]
    exact Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj _

end TauCeti.QCrys
